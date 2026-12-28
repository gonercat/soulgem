import Soulgem.Image.Work

/-! The loader is called again and again: each call says how many bytes of the file it needs next, and cell `ASKED` where they begin. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Fn Mem Col rd)

/-- The cell in which the loader says from which byte on it needs the file. -/
def ASKED : Nat := 262

/-- The loader is called at most once more than this. -/
def READS : Nat := 2 ^ 30

/-- The cell with the place of the bytes that go to or come from the file in memory, as the number of a cell of `z8` or `tx`. -/
def CELL : Nat := 263

/-- The processes that help the loader. -/
def HELPERS : Nat := 3
/-- In `r15` while the first process waits for the helpers; no number of groups. -/
def GATHER : Nat := 65536
/-- What the loader hears when no helper can be asked for; else it hears how many there are, or 32 and the number of one. -/
def ALONE : Nat := 31

/-- Calls the loader until it asks for helpers (goes to `j + 55`) or has nothing to ask (`z`). In registers that calls keep: `r12` the count of its questions,
`r13` the helpers, or the number of one, `r14` the file in memory or 0, `r15` the stage: 0 no helper asked for yet, 1 in a helper, 2 helpers work, 3 the pipe is there and no helper works, 4 no pipe.
Above 32 bits an answer has 0 to read the input, 1 for helpers, 2 or 3 to read or write the file from `CELL` in `z8`, 4 or 5 from there in `tx`. -/
def loadItems (j z stop text cells asked cell lim load : Nat) : List Item :=
  [some (.mov 32 .rdi (.i 0)), some (.mov 32 .r12 (.i 0)), some (.mov 32 .r13 (.i 0)), some (.mov 32 .r14 (.i 0)), some (.mov 32 .r15 (.i 0)),
   some (.call load), some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .e z), some (.cmp 64 (.r .r12) (.i READS)), some (.jcc .ae stop), some (.bin .add .r12 (.i 1)),
   some (.mov 64 .r8 (.r .rax)), some (.shi false .r8 32), some (.big .rcx asked), some (.mov 64 .r10 (.m ⟨.rcx, none, 0⟩)), some (.cmp 64 (.r .r8) (.i 0)), some (.jcc .ne (j + 28)),
   some (.cmp 64 (.r .r15) (.i 2)), some (.jcc .e stop), some (.cmp 64 (.r .rax) (.i lim)), some (.jcc .ae stop), some (.mov 64 .rdx (.r .rax)), some (.big .rsi text), some (.mov 32 .rdi (.i 0)),
   some (.mov 32 .rax (.i 17)), none, some (.mov 64 .rdi (.r .rax)), some (.jmp (j + 5)),
   some (.cmp 64 (.r .r8) (.i 1)), some (.jcc .e (j + 53)), some (.cmp 64 (.r .r14) (.i 0)), some (.jcc .e stop), some (.big .rcx cell), some (.mov 64 .r9 (.m ⟨.rcx, none, 0⟩)),
   some (.cmp 64 (.r .r9) (.i (2 ^ 30))), some (.jcc .ae stop), some (.mov 32 .rdx (.r .rax)), some (.cmp 64 (.r .rdx) (.i lim)), some (.jcc .ae stop), some (.cmp 64 (.r .r8) (.i 4)), some (.jcc .ae (j + 44)),
   some (.big .rsi cells), some (.shi true .r9 3), some (.jmp (j + 45)), some (.big .rsi text), some (.bin .add .rsi (.r .r9)), some (.bin .and .r8 (.i 1)), some (.bin .add .r8 (.i 17)),
   some (.mov 64 .rax (.r .r8)), some (.mov 64 .rdi (.r .r14)), none, some (.mov 64 .rdi (.r .rax)), some (.jmp (j + 5)),
   some (.cmp 64 (.r .r15) (.i 0)), some (.jcc .ne stop)]

variable {M : Im} {E : Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {i j : Nat} {m : Mem} {s : Cpu.State} {A : Cpu.Mem → Prop} {I : Mem → Prop}

theorem V_low {s : Cpu.State} {d r : Gpr} {st : Cpu.Flags} : V (put s d (Bin.f .and (s.get d) (.ofNat 64 1)) st) r = if r = d then V s d % 2 else V s r := by
  rw [V_put]; congr 1
  show (s.get d &&& .ofNat 64 1).toNat = _
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1

theorem V_shl {s : Cpu.State} {d r : Gpr} {t : Nat} {st : Cpu.Flags} : V (put s d (s.get d <<< t) st) r = if r = d then V s d * 2 ^ t % 2 ^ 64 else V s r := by
  rw [V_put]; congr 1
  exact (BitVec.toNat_shiftLeft ..).trans (by rw [Nat.shiftLeft_eq]; rfl)

theorem V_shr {s : Cpu.State} {d r : Gpr} {t : Nat} {st : Cpu.Flags} : V (put s d (s.get d >>> t) st) r = if r = d then V s d / 2 ^ t else V s r := by
  rw [V_put]; congr 1
  exact (BitVec.toNat_ushiftRight ..).trans (Nat.shiftRight_eq_div_pow ..)

/-- The registers that the loader's calls keep: `h` helpers, or the number of one, the file `fd` or 0, and the stage. -/
def AskRegs (h fd st : Nat) (s : Cpu.State) : Prop := V s .r12 ≤ READS ∧ V s .r13 = h ∧ V s .r14 = fd ∧ V s .r15 = st

theorem peek_gl (hM : M.Ok) (hs : Stand M A m s) {n c : Nat} (hn : n < 2 ^ 32) {r : Gpr} (hc : M.Items i [some (.big .rcx (M.L.pl .gl n)), some (.mov 64 r (.m ⟨.rcx, none, c⟩))]) (h0 : c = 0) (hr : r ≠ .rsp)
    (k : ∀ s', Stand M A m s' → V s' r = rd m .gl n → (∀ x, x ≠ .rcx → x ≠ r → V s' x = V s x) → (M.X E gs rs out d).Sf (i + 2) s') : (M.X E gs rs out d).Sf i s := by
  subst h0
  have hb := hM.L.bound .gl n hn
  have hh := hM.high
  refine s_big (hc.to 0 rfl) fun _ => s_mov (.inr rfl) (hc.to 1 rfl) (v := rd m .gl n) ?_ (fun _ => ?_) (R.rd_lt m .gl _)
  · have h := hs.mem.rd (c := .gl) (i := n) hn
    simp only [Opd.val, Ad.at, get_put, ite_true]
    rw [show ∀ a : Cpu.Word, a + 0 + BitVec.ofNat 64 0 = a by simp]
    exact h
  · exact k _ ((hs.put (by decide)).put hr) (by rw [V_nat, ite_eq_left rfl]; exact Nat.mod_eq_of_lt (R.rd_lt m .gl _)) fun x h1 h2 => by rw [V_nat, ite_eq_right h2, V_nat, ite_eq_right h1]

section
variable {z cells stop text asked cell lim load : Nat}

/-- The loader asks to read or write the file in memory. -/
theorem asked_file_ok (hM : M.Ok) (hA : M.Clear A) (h1 : M.L.step .tx = 1) (h8 : M.L.step .z8 = 8) (hl : lim < 2 ^ 31) (hc : M.Items j (loadItems j z M.quit (M.L.pl .tx 0) (M.L.pl .z8 0) (M.L.pl .gl ASKED) (M.L.pl .gl CELL) lim load))
    (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩) {h fd st : Nat} (hf : fd ≠ 0 → fileOf gs = some (.ofNat 64 fd)) (hs : Stand M A m s) (hk : AskRegs h fd st s) {n : Nat} (hn : V s .r12 = n)
    (k : ∀ m' s', (∀ c, c ≠ .tx → c ≠ .z8 → m' c = m c) → Stand M A m' s' → AskRegs h fd st s' → V s' .r12 = n → (M.X E gs rs out d).Sf (j + 5) s') : (M.X E gs rs out d).Sf (j + 30) s := by
  obtain ⟨k2, k3, k4, k5⟩ := hk
  refine s_cmp (.inr rfl) (hc.to 30 rfl) (reg_val _ .r14) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ hz _ => ?_
  refine s_jcc (hc.to 31 rfl) (fun _ => quit_ok quit hM.quit _) fun hj => ?_
  have f0 : fd ≠ 0 := by
    have hj : Cpu.Flags.zf _ = false := hj
    rw [hz, k4] at hj; simpa using hj
  refine peek_gl (i := j + 32) hM hs.flags (n := CELL) (c := 0) (by decide) (r := .r9) (fun a it ha => ?_) rfl (by decide) fun s₁ hs₁ q9 q => ?_
  · match a, ha with
    | 0, ha => exact hc 32 it ha
    | 1, ha => exact hc 33 it ha
  generalize rd m .gl CELL = a at q9
  refine s_cmp (.inr rfl) (hc.to 34 rfl) (reg_val _ .r9) nofun (b := .i (2 ^ 30)) (v := 2 ^ 30) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ _ hcf => ?_
  refine s_jcc (hc.to 35 rfl) (fun _ => quit_ok quit hM.quit _) fun hj => ?_
  have ha : a < 2 ^ 30 := by
    have hj : (!Cpu.Flags.cf _) = false := hj
    rw [hcf, q9] at hj; simp only [Bool.not_eq_false'] at hj; exact of_decide_eq_true hj
  refine s_mov (.inl rfl) (hc.to 36 rfl) rfl (fun _ => ?_) (Nat.mod_lt _ (by decide))
  generalize hw' : V { s₁ with flags := _ } .rax % 2 ^ 32 = w
  refine s_cmp (.inr rfl) (hc.to 37 rfl) (reg_val _ .rdx) nofun (b := .i lim) (v := lim) ⟨by omega, by omega⟩ (BitVec.isLt _) (Nat.lt_trans hl (by decide)) fun _ _ hcf => ?_
  refine s_jcc (hc.to 38 rfl) (fun _ => quit_ok quit hM.quit _) fun hj => ?_
  have w32 : w < 2 ^ 32 := hw' ▸ Nat.mod_lt _ (by decide)
  have hw : w < lim := by
    have hj : (!Cpu.Flags.cf _) = false := hj
    rw [hcf, V_nat, ite_eq_left rfl, Nat.mod_eq_of_lt (by omega)] at hj; simp only [Bool.not_eq_false'] at hj; exact of_decide_eq_true hj
  refine s_cmp (.inr rfl) (hc.to 39 rfl) (reg_val _ .r8) nofun (b := .i 4) (v := 4) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ _ _ => ?_
  generalize hs2 : Cpu.State.mk _ _ _ _ = s₂
  have p : ∀ x, x ≠ .rcx → x ≠ .r9 → x ≠ .rdx → V s₂ x = V s x := fun x e1 e2 e3 => by rw [← hs2]; exact (V_nat.trans (ite_eq_right e3)).trans (q x e1 e2)
  have p9 : V s₂ .r9 = a := by rw [← hs2]; exact (V_nat.trans (ite_eq_right (by decide))).trans q9
  have pd : V s₂ .rdx = w := by rw [← hs2]; exact (V_nat.trans (ite_eq_left rfl)).trans (Nat.mod_eq_of_lt (by omega))
  have hs₂ : Stand M A m s₂ := by rw [← hs2]; exact (hs₁.flags.put (by decide)).flags.flags
  clear hs2 hs₁ hcf
  have call : ∀ c, c = .tx ∨ c = .z8 → ∀ s₃, Stand M A m s₃ → V s₃ .rsi + V s₃ .r9 = M.L.pl c a → V s₃ .rdx = w → V s₃ .r12 = V s .r12 → V s₃ .r13 = h → V s₃ .r14 = fd → V s₃ .r15 = st →
      (M.X E gs rs out d).Sf (j + 45) s₃ := fun c hc' s₃ hs₃ r5 r4 e2 e3 e4 e5 => by
    have hh := hM.high
    have step : M.L.step c = wd c / 8 := by rcases hc' with rfl | rfl; exact h1; exact h8
    have hb := hM.L.bound c a (Nat.lt_of_lt_of_le (by omega) (cells_ge c).1)
    refine s_bin (hc.to 45 rfl) (reg_val _ .r9) fun _ => ?_
    refine s_bin (hc.to 46 rfl) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
    refine s_bin (hc.to 47 rfl) (v := 17) ⟨by decide, rfl⟩ fun _ => ?_
    refine s_mov (.inr rfl) (hc.to 48 rfl) (reg_val _ .r8) (fun _ => ?_) (BitVec.isLt _)
    refine s_mov (.inr rfl) (hc.to 49 rfl) (reg_val _ .r14) (fun st' => ?_) (BitVec.isLt _)
    generalize hs4 : put _ Gpr.rdi _ st' = s₄
    have hs₄ : Stand M A m s₄ := by rw [← hs4]; exact (((((hs₃.put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide))
    have b1 : V s₄ .rax = 17 ∨ V s₄ .rax = 18 := by
      rw [← hs4]; simp only [V_nat, V_add, V_low, reduceCtorEq, ↓reduceIte]; omega
    have b2 : V s₄ .rdi = fd := by
      rw [← hs4]; simp only [V_nat, V_add, V_low, reduceCtorEq, ↓reduceIte, e4]; exact Nat.mod_eq_of_lt (e4 ▸ BitVec.isLt _)
    have b3 : V s₄ .rdx = w := by rw [← hs4]; simp only [V_nat, V_add, V_low, reduceCtorEq, ↓reduceIte, r4]
    have b4 : V s₄ .rsi = M.L.pl c a := by rw [← hs4]; simp only [V_nat, V_add, V_low, reduceCtorEq, ↓reduceIte, r5]; exact Nat.mod_eq_of_lt (by omega)
    have b0 : V s₄ .r12 = n := by rw [← hs4]; simp only [V_nat, V_add, V_low, reduceCtorEq, ↓reduceIte, e2, hn]
    have b5 : AskRegs h fd st s₄ := by rw [← hs4]; simp only [AskRegs, V_nat, V_add, V_low, reduceCtorEq, ↓reduceIte, e2, e3, e4, e5]; exact ⟨k2, trivial, trivial, trivial⟩
    clear hs4
    have fl : fd < 2 ^ 64 := b2 ▸ BitVec.isLt _
    have b6 : fileOf gs = some (s₄.get .rdi) := (hf f0).trans (congrArg some (by rw [← reg_nat, b2]))
    have next : ∀ m₅ s₅, (∀ c, c ≠ .tx → c ≠ .z8 → m₅ c = m c) → Stand M A m₅ s₅ → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s₅ r = V s₄ r) → (M.X E gs rs out d).Sf (j + 51) s₅ := fun m₅ s₅ hm hs₅ hr =>
      s_mov (.inr rfl) (hc.to 51 rfl) (reg_val _ .rax) (fun _ => s_jmp (hc.to 52 rfl) (k m₅ _ hm (hs₅.put (by decide)) (by
        obtain ⟨g2, g3, g4, g5⟩ := b5
        have e := fun r (h : r ≠ .rdi) (h1 : r ≠ .rax) (h2 : r ≠ .rcx) (h3 : r ≠ .r11) => (V_nat (s := s₅) (d := .rdi) (r := r) (v := V s₅ .rax) (st := ‹_›)).trans ((ite_eq_right h).trans (hr r h1 h2 h3))
        exact ⟨(e .r12 nofun nofun nofun nofun).symm ▸ g2, (e .r13 nofun nofun nofun nofun).trans g3, (e .r14 nofun nofun nofun nofun).trans g4, (e .r15 nofun nofun nofun nofun).trans g5⟩)
        ((V_nat.trans (ite_eq_right (by decide))).trans ((hr .r12 nofun nofun nofun).trans b0)))) (BitVec.isLt _)
    have at_ : Cpu.fetch M.img M.e (M.pc (j + 50)) = some .syscall := (hc.call 50 rfl 0 none rfl).1
    obtain ⟨wr, wh⟩ := cells_ok hM step hs₄.mem (p := a) (w := w) (by
      rcases hc' with rfl | rfl
      · show a * 1 + w ≤ 2 ^ 32 * 1; omega
      · show a * 8 + w ≤ 2 ^ 32 * 8; omega) b3 b4
    rcases b1 with b1 | b1
    · refine Safe.fread at_ d b1 (fun h => f0 (b2.symm.trans (congrArg BitVec.toNat h))) b6 wr fun bs v q' hl h => ?_
      obtain ⟨m', w1, w2, w3⟩ := wh bs (hl.trans b3)
      obtain ⟨s', rfl, c1, _, c3⟩ := res_ok (hc.call 50 rfl) h
      exact next m' s' (fun c'' n1 n2 => w2 c'' (by rcases hc' with rfl | rfl; exact n1; exact n2))
        (hs₄.beside hM hA (c1 ▸ w1) (fun x hx => (congrFun c1 x).trans (w3 x hx)) (c3 .rsp nofun nofun nofun)) c3
    · refine Safe.file at_ d (.inr b1) b6 fun v q' h => ?_
      obtain ⟨s', rfl, c1, _, c3⟩ := res_ok (hc.call 50 rfl) h
      exact next m s' (fun _ _ _ => rfl) (hs₄.beside hM hA (c1 ▸ hs₄.mem) (fun x _ => congrFun c1 x) (c3 .rsp nofun nofun nofun)) c3
  have hh := hM.high
  have w1 : wd .z8 / 8 = 8 := rfl
  refine s_jcc (hc.to 40 rfl) (fun _ => ?_) fun _ => ?_
  · have hb := hM.L.bound .tx 0 (by decide)
    refine s_big (hc.to 44 rfl) fun _ => call .tx (.inl rfl) _ (hs₂.put (by decide)) ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [V_nat, reduceCtorEq, ↓reduceIte, p9]; rw [Nat.mod_eq_of_lt (by omega)]; simp only [Lay.pl, h1]; omega
    all_goals simp only [V_nat, reduceCtorEq, ↓reduceIte]
    · exact pd
    · exact p .r12 nofun nofun nofun
    · exact (p .r13 nofun nofun nofun).trans k3
    · exact (p .r14 nofun nofun nofun).trans k4
    · exact (p .r15 nofun nofun nofun).trans k5
  · have hb := hM.L.bound .z8 0 (by decide)
    refine s_big (hc.to 41 rfl) fun _ => s_shi (hc.to 42 rfl) (by decide) fun _ => s_jmp (hc.to 43 rfl) (call .z8 (.inr rfl) _ ((hs₂.put (by decide)).put (by decide)) ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [V_shl, V_shr, Bool.false_eq_true, V_nat, reduceCtorEq, ↓reduceIte, p9]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp only [Lay.pl, h8]; omega
    all_goals simp only [V_shl, V_shr, Bool.false_eq_true, V_nat, reduceCtorEq, ↓reduceIte]
    · exact pd
    · exact p .r12 nofun nofun nofun
    · exact (p .r13 nofun nofun nofun).trans k3
    · exact (p .r14 nofun nofun nofun).trans k4
    · exact (p .r15 nofun nofun nofun).trans k5

/-- `rs₀`: all that the process has read before; at stage 2 it reads no more of the input. -/
theorem load_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (h8 : M.L.step .z8 = 8) (hA : M.Clear A) (hg : M.Guards gs) {f : Fn} {F : FnI} (hF : M.Conv f 1 F) (hl : lim < 2 ^ 31)
    (hc : M.Items j (loadItems j z M.quit (M.L.pl .tx 0) (M.L.pl .z8 0) (M.L.pl .gl ASKED) (M.L.pl .gl CELL) lim F.entry)) {h fd st : Nat} (hfd : fd ≠ 0 → fileOf gs = some (.ofNat 64 fd))
    {rs₀ : List ReadEv} (ends : ∀ rs, (st = 2 → rs = rs₀) → ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    {a : Nat} (stop : ∀ rs m' s' d, (st = 2 → rs = rs₀) → Stand M (M.With A a) m' s' → (M.X E gs rs out d).Sf (M.D.stop + 1) s')
    (hf : ∀ m m', I m → (∀ c, c ≠ .tx → c ≠ .z8 → m' c = m c) → I m') (hI : ∀ {m as m' l}, I m → Ev M.D.P (M.D.P f) m (R.args as) (.go m' l) → I m')
    (help : ∀ rs' m' s' d, st = 0 → I m' → Stand M (M.With A a) m' s' → AskRegs h fd st s' → (M.X E gs rs' out d).Sf (j + 55) s')
    (k : ∀ rs' m' s' d, (st = 2 → rs' = rs₀) → I m' → Stand M (M.With A a) m' s' → AskRegs h fd st s' → (M.X E gs rs' out d).Sf z s') :
    ∀ rs m s d, (st = 2 → rs = rs₀) → I m → Stand M (M.With A a) m s → AskRegs h fd st s → (M.X E gs rs out d).Sf (j + 5) s := by
  have eR : READS = 2 ^ 30 := rfl
  suffices go : ∀ v rs m s d, READS - V s .r12 = v → (st = 2 → rs = rs₀) → I m → Stand M (M.With A a) m s → AskRegs h fd st s → (M.X E gs rs out d).Sf (j + 5) s from fun rs m s d => go _ rs m s d rfl
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
  intro rs m s d hv h0 hi hs hk
  have quit := ends rs h0
  refine conv_try hM hA hg hs hF (hc.to 5 rfl) [V s .rdi] rfl (fun _ => rfl) (fun h => absurd h (by decide)) (fun m' s' _ hs' => stop rs m' s' d h0 hs') fun m₁ l₁ s₁ e₁ hs₁ _ k₁ => ?_
  have hi₁ := hI hi e₁
  have hk₁ : AskRegs h fd st s₁ := ⟨k₁.1 ▸ hk.1, k₁.2.1.trans hk.2.1, k₁.2.2.1.trans hk.2.2.1, k₁.2.2.2.trans hk.2.2.2⟩
  have k12 : V s₁ .r12 = V s .r12 := k₁.1
  clear hi hs hk k₁ e₁
  have hh := hM.high
  have ht := hM.L.bound .tx 0 (by decide)
  refine s_cmp (.inr rfl) (hc.to 6 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ _ _ => ?_
  refine s_jcc (hc.to 7 rfl) (fun _ => k rs m₁ _ d h0 hi₁ hs₁.flags hk₁) fun _ => ?_
  refine s_cmp (.inr rfl) (hc.to 8 rfl) (reg_val _ .r12) nofun (b := .i READS) (v := READS) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st' _ hcf => ?_
  refine s_jcc (hc.to 9 rfl) (fun _ => quit_ok quit hM.quit _) fun hj => ?_
  have hn : V s₁ .r12 < READS := by
    have hj : (!st'.cf) = false := hj
    rw [hcf] at hj; simp only [Bool.not_eq_false'] at hj; exact of_decide_eq_true hj
  refine s_bin (hc.to 10 rfl) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
  refine s_mov (.inr rfl) (hc.to 11 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_shi (hc.to 12 rfl) (by decide) fun st' => ?_
  generalize hs2 : put _ Gpr.r8 _ st' = s₂
  have hs₂ : Stand M (M.With A a) m₁ s₂ := by rw [← hs2]; exact ((hs₁.flags.flags.put (by decide)).put (by decide)).put (by decide)
  have x12 : V s₂ .r12 = V s₁ .r12 + 1 := by rw [← hs2]; simp only [V_shl, V_shr, Bool.false_eq_true, V_nat, V_add, V_flags, reduceCtorEq, ↓reduceIte]; omega
  have hk₂ : AskRegs h fd st s₂ := ⟨by omega, by rw [← hs2]; simp only [V_shl, V_shr, Bool.false_eq_true, V_nat, V_add, V_flags, reduceCtorEq, ↓reduceIte]; exact hk₁.2.1,
    by rw [← hs2]; simp only [V_shl, V_shr, Bool.false_eq_true, V_nat, V_add, V_flags, reduceCtorEq, ↓reduceIte]; exact hk₁.2.2.1, by rw [← hs2]; simp only [V_shl, V_shr, Bool.false_eq_true, V_nat, V_add, V_flags, reduceCtorEq, ↓reduceIte]; exact hk₁.2.2.2⟩
  clear hs2 hs₁ hk₁
  refine peek_gl (i := j + 13) hM hs₂ (n := ASKED) (c := 0) (by decide) (r := .r10) (fun a it ha => ?_) rfl (by decide) fun s₃ hs₃ q10 q => ?_
  · match a, ha with
    | 0, ha => exact hc 13 it ha
    | 1, ha => exact hc 14 it ha
  have hk₃ : AskRegs h fd st s₃ := ⟨(q .r12 nofun nofun).symm ▸ hk₂.1, (q .r13 nofun nofun).trans hk₂.2.1, (q .r14 nofun nofun).trans hk₂.2.2.1, (q .r15 nofun nofun).trans hk₂.2.2.2⟩
  have y12 : V s₃ .r12 = V s₁ .r12 + 1 := (q .r12 nofun nofun).trans x12
  clear q hk₂ hs₂ x12
  have again : ∀ rs' m₂ s₆ d, (st = 2 → rs' = rs₀) → I m₂ → Stand M (M.With A a) m₂ s₆ → AskRegs h fd st s₆ → V s₆ .r12 = V s₁ .r12 + 1 → (M.X E gs rs' out d).Sf (j + 5) s₆ := fun rs' m₂ s₆ d h0 hi₂ hs₆ hk₆ e =>
    ih _ (by omega) rs' m₂ s₆ d rfl h0 hi₂ hs₆ hk₆
  refine s_cmp (.inr rfl) (hc.to 15 rfl) (reg_val _ .r8) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ _ _ => ?_
  refine s_jcc (hc.to 16 rfl) (fun _ => ?_) fun _ => ?_
  · refine s_cmp (.inr rfl) (hc.to 28 rfl) (reg_val _ .r8) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ _ _ => ?_
    refine s_jcc (hc.to 29 rfl) (fun _ => ?_) fun _ => ?_
    · refine s_cmp (.inr rfl) (hc.to 53 rfl) (reg_val _ .r15) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st' hz _ => ?_
      refine s_jcc (hc.to 54 rfl) (fun _ => quit_ok quit hM.quit _) fun hj => help rs m₁ _ d ?_ hi₁ hs₃.flags.flags.flags hk₃
      have hj : (!st'.zf) = false := hj
      rw [hz] at hj
      exact hk₃.2.2.2.symm.trans (by simp at hj; exact hj)
    · exact asked_file_ok (n := V s₁ .r12 + 1) hM (hA.with hM a) h1 h8 hl hc quit hfd hs₃.flags.flags hk₃ y12 fun m' s' hm hs' hk' e => again rs m' s' d h0 (hf _ _ hi₁ hm) hs' hk' e
  refine s_cmp (.inr rfl) (hc.to 17 rfl) (reg_val _ .r15) nofun (b := .i 2) (v := 2) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st' hz _ => ?_
  refine s_jcc (hc.to 18 rfl) (fun _ => quit_ok quit hM.quit _) fun hj => ?_
  have s2 : st ≠ 2 := by
    have hj : st'.zf = false := hj
    rw [hz, V_flags, hk₃.2.2.2] at hj; simpa using hj
  have quit' := fun rs => ends rs fun h => absurd h s2
  refine s_cmp (.inr rfl) (hc.to 19 rfl) (reg_val _ .rax) nofun (b := .i lim) (v := lim) ⟨by omega, by omega⟩ (BitVec.isLt _) (Nat.lt_trans hl (by decide)) fun st' _ hcf => ?_
  refine s_jcc (hc.to 20 rfl) (fun _ => quit_ok quit hM.quit _) fun hj => ?_
  have hw : V s₃ .rax < lim := by
    have hj : (!st'.cf) = false := hj
    rw [hcf] at hj; simp only [Bool.not_eq_false'] at hj; exact of_decide_eq_true hj
  refine s_mov (.inr rfl) (hc.to 21 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_big (hc.to 22 rfl) fun _ => ?_
  refine s_mov (.inl rfl) (hc.to 23 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  refine s_mov (.inl rfl) (hc.to 24 rfl) (v := 17) ⟨by decide, rfl⟩ (fun st' => ?_) (by decide)
  generalize hs5 : put _ Gpr.rax _ st' = s₅
  have b1 : V s₅ .rax = 17 := by rw [← hs5]; simp only [V_nat, ↓reduceIte]
  have b2 : V s₅ .rdi = 0 := by rw [← hs5]; simp only [V_nat, reduceCtorEq, ↓reduceIte]
  have b3 : V s₅ .r10 = rd m₁ .gl ASKED := by rw [← hs5]; simp only [V_nat, V_flags, reduceCtorEq, ↓reduceIte]; exact q10
  have b4 : V s₅ .rdx = V s₃ .rax := by rw [← hs5]; simp only [V_nat, V_flags, reduceCtorEq, ↓reduceIte]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
  have b5 : V s₅ .rsi = M.L.pl .tx 0 := by rw [← hs5]; simp only [V_nat, reduceCtorEq, ↓reduceIte]; omega
  have hs₅ : Stand M (M.With A a) m₁ s₅ := by rw [← hs5]; exact ((((hs₃.flags.flags.flags.put (by decide)).put (by decide)).put (by decide)).put (by decide))
  have b6 : ∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → V s₅ r = V s₃ r := fun r hr => by
    rw [← hs5]; rcases hr with rfl | rfl | rfl | rfl <;> simp only [V_nat, V_flags, reduceCtorEq, ↓reduceIte]
  clear hs5
  have next : ∀ rs' m₂ s₆ d, (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s₆ r = V s₅ r) → I m₂ → Stand M (M.With A a) m₂ s₆ → (M.X E gs rs' out d).Sf (j + 26) s₆ := fun rs' m₂ s₆ d hr hi₂ hs₆ => by
    refine s_mov (.inr rfl) (hc.to 26 rfl) (reg_val _ .rax) (fun _ => s_jmp (hc.to 27 rfl) (again rs' m₂ _ d (fun h => absurd h s2) hi₂ (hs₆.put (by decide)) ?_ ?_)) (BitVec.isLt _)
    all_goals simp only [AskRegs, V_nat, reduceCtorEq, ↓reduceIte, hr .r12 nofun nofun nofun, hr .r13 nofun nofun nofun, hr .r14 nofun nofun nofun, hr .r15 nofun nofun nofun, b6 .r12 (.inl rfl),
      b6 .r13 (.inr (.inl rfl)), b6 .r14 (.inr (.inr (.inl rfl))), b6 .r15 (.inr (.inr (.inr rfl)))]
    · exact hk₃
    · exact y12
  exact read_ok (i := j + 25) (p := 0) (w := V s₃ .rax) (m := m₁) hM h1 hs₅.mem (hc.call 25 rfl) quit' (by omega) b1 b2 b3 b4 b5
    (fun got rest s₆ _ hm hb _ hr => next _ _ s₆ _ hr (hf _ _ hi₁ fun c hc _ => funext (fill_other hc)) (hs₅.beside hM (hA.with hM a) hm hb (hr .rsp nofun nofun nofun)))
    fun bs s₆ _ hm hb _ hr => next _ _ s₆ _ hr (hf _ _ hi₁ fun c hc _ => funext (fill_other hc)) (hs₅.beside hM (hA.with hM a) hm hb (hr .rsp nofun nofun nofun))

end

end Soulgem.C
