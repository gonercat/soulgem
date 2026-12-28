import Soulgem.Image.Pull
import Soulgem.Image.Glue

/-! A worker reads a run in parts, builds nodes, searches and tests that all records are marked. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem Loc Col rd)

structure Im.Conv (M : Im) (f : Fn) (k : Nat) (F : FnI) : Prop where
  fn : M.D.fn f = some F
  n : F.n = k
  par : F.par = [(Gpr.rdi, 0), (.rsi, 1)].take k
  res : F.res = .rax
  keep : ∀ r ∈ [Gpr.r12, .r13, .r14, .r15], r ∈ F.keep

variable {M : Im} {E : Ends} [M.Away E] {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {i j : Nat} {m : Mem} {s : Cpu.State} {A : Cpu.Mem → Prop}

def Kept4 (s s' : Cpu.State) : Prop := V s' .r12 = V s .r12 ∧ V s' .r13 = V s .r13 ∧ V s' .r14 = V s .r14 ∧ V s' .r15 = V s .r15

/-! The cell at the first `rsp`: while the search works, the number of the run plus one, and above 16 bits how often it was searched again; else 0. -/

structure Im.Cell (M : Im) (A : Cpu.Mem → Prop) : Prop where
  known : ∀ u, A u → ∀ a : Addr, M.sp ≤ a.toNat → a.toNat < M.sp + 8 → (u a).isSome
  write : ∀ u u', (∀ a : Addr, ¬ (M.sp ≤ a.toNat ∧ a.toNat < M.sp + 8) → u' a = u a) → (∀ a : Addr, M.sp ≤ a.toNat → a.toNat < M.sp + 8 → (u' a).isSome) → A u → A u'

def Im.With (M : Im) (A : Cpu.Mem → Prop) (a : Nat) : Cpu.Mem → Prop := fun u => A u ∧ Has u (.ofNat 64 M.sp) 8 a

theorem Im.Ok.sp_nat (hM : M.Ok) : (BitVec.ofNat 64 M.sp).toNat = M.sp ∧ M.sp + 16 ≤ M.L.lo ∧ M.L.lo < 2 ^ 46 := by
  have h1 := hM.room; have h2 := hM.high; have h3 := hM.L.bound .nd 0 (by decide)
  have h4 : 0 < wd .nd / 8 := by decide
  unfold Im.sp
  exact ⟨num (by omega), by omega, by omega⟩

theorem Im.Clear.with (hM : M.Ok) (hA : M.Clear A) (a : Nat) : M.Clear (M.With A a) := fun u u' e h =>
  ⟨hA u u' e h.1, h.2.congr fun k hk => by
    obtain ⟨h1, h2, h3⟩ := hM.sp_nat
    have : ((BitVec.ofNat 64 M.sp).plus k).toNat = M.sp + k := by rw [toNat_plus (by omega), h1]
    exact e _ (by rw [this]; unfold Im.sp; omega) (by rw [this]; omega)⟩

theorem Stand.zero (hs : Stand M A m s) : s.get .rsp + .ofNat 64 0 = BitVec.ofNat 64 M.sp := by
  rw [← reg_nat, show V s .rsp = M.sp from hs.sp]; exact BitVec.add_zero _

theorem Stand.saved {a : Nat} (hs : Stand M (M.With A a) m s) : Opd.val 64 s a (.sl 0) := by
  simp only [Opd.val]
  rw [hs.zero]; exact hs.far.2

theorem Stand.less {a : Nat} (hs : Stand M (M.With A a) m s) : Stand M A m s := ⟨hs.sp, hs.mem, hs.kn, hs.far.1⟩

theorem save_ok (hM : M.Ok) (hA : M.Cell A) (hs : Stand M A m s) {o : Opd} {a : Nat} (hc : At (M.X E gs rs out d) i (.st 64 (.sl 0) o)) (ho : o.val 64 s a) (ha : a < 2 ^ 64)
    (k : ∀ s', Stand M (M.With A a) m s' → (∀ r, V s' r = V s r) → (M.X E gs rs out d).Sf (i + 1) s') : (M.X E gs rs out d).Sf i s := by
  obtain ⟨h1, h2, h3⟩ := hM.sp_nat
  refine s_st (.inr (.inr rfl)) hc (congrArg some hs.zero) ho fun _ => ?_
  rw [Nat.mod_eq_of_lt ha]
  have off : ∀ b : Addr, ¬ (M.sp ≤ b.toNat ∧ b.toNat < M.sp + 8) → poke s.mem (.ofNat 64 M.sp) 8 a b = s.mem b := fun b hb => poke_other (by omega) (by omega)
  have kn : Cpu.Known s.mem (.ofNat 64 M.sp) 8 := fun i hi => hA.known _ hs.far _ (by rw [toNat_plus] <;> omega) (by rw [toNat_plus] <;> omega)
  refine k _ ⟨hs.sp, fun c j hj => ?_, fun b x y => isSome_poke.trans (hs.kn b x y), hA.write _ _ off (fun b x y => isSome_poke.trans (hA.known _ hs.far b x y)) hs.far, Has.poke kn (by decide) ha⟩ fun _ => rfl
  have hb := hM.L.bound c j hj
  have hh := hM.high
  have : (BitVec.ofNat 64 (M.L.pl c j)).toNat = M.L.pl c j := num (by omega)
  exact Has.other (hs.mem c j hj) (by omega) (by omega) (by omega)

/-- The rounds of all loops that the text does not show to end, together. -/
def TICKS : Nat := 2 ^ 44

def ticksItems (a : Nat) : List Item := [some (.big .rcx a), some (.big .rax TICKS), some (.st 64 (.m ⟨.rcx, none, 0⟩) (.r .rax))]

theorem wind_ok (hM : M.Ok) (hA : M.Clear A) (hs : Stand M A m s) (hc : M.Items i (ticksItems M.L.tick))
    (k : ∀ s', Stand M A m s' → (M.X E gs rs out d).Sf (i + 3) s') : (M.X E gs rs out d).Sf i s := by
  have ht := hM.tick
  have hK := hM.K.low
  simp only [lowEnd, guardLen] at hK
  have h1 := hM.size
  have h2 := hM.room
  have h3 := hM.high
  have h4 := hM.L.bound .nd 0 (by decide)
  have e : (BitVec.ofNat 64 M.L.tick).toNat = M.L.tick := num (by omega)
  refine s_big (hc.to 0 rfl) fun _ => s_big (hc.to 1 rfl) fun _ => ?_
  refine s_st (.inr (.inr rfl)) (hc.to 2 rfl) (a := .ofNat 64 M.L.tick) ?_ (reg_val _ .rax) fun _ => ?_
  · simp only [Opd.adr, Ad.at, get_put, reduceCtorEq, ite_true, ite_false]
    rw [show ∀ a : Cpu.Word, a + 0 + BitVec.ofNat 64 0 = a by simp]
  have hs := (hs.put (r := .rcx) (v := .ofNat 64 M.L.tick) (st := ‹_›) (by decide)).put (r := .rax) (v := .ofNat 64 TICKS) (st := ‹_›) (by decide)
  refine k _ ⟨hs.sp, fun c j hj => ?_, fun b x y => isSome_poke.trans (hs.kn b x y), hA _ _ (fun b x _ => poke_other (by omega) (by omega)) hs.far⟩
  have hb := hM.L.bound c j hj
  have : (BitVec.ofNat 64 (M.L.pl c j)).toNat = M.L.pl c j := num (by omega)
  exact Has.other (hs.mem c j hj) (by omega) (by omega) (by omega)

theorem halt_ok (hM : M.Ok) (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩) (hs : Stand M (M.With A 0) m s) : (M.X E gs rs out d).Sf (M.D.stop + 1) s := by
  have hb := hM.L.bound .gl FLAWED (by decide)
  have hh := hM.high
  refine s_mov (.inr rfl) (hM.stop.to 1 rfl) hs.saved (fun _ => ?_) (by decide)
  refine s_cmp (.inr rfl) (hM.stop.to 2 rfl) (reg_val _ .rdi) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
  refine s_jcc (hM.stop.to 3 rfl) (fun hj => ?_) fun _ => ?_
  · have hj : (!st.zf) = true := hj
    rw [hz, V_nat, ite_eq_left rfl] at hj
    exact absurd hj (by decide)
  refine s_big (hM.stop.to 4 rfl) fun _ => ?_
  refine s_mov (.inr rfl) (hM.stop.to 5 rfl) (v := rd m .gl FLAWED) ?_ (fun _ => ?_) (R.rd_lt m .gl _)
  · have h := hs.mem.rd (c := .gl) (i := FLAWED) (by decide)
    simp only [Opd.val, Ad.at, get_put, ite_true]
    rw [show ∀ a : Cpu.Word, a + 0 + BitVec.ofNat 64 0 = a by simp]
    exact h
  refine s_cmp (.inr rfl) (hM.stop.to 6 rfl) (reg_val _ .rax) nofun (b := .i 1) (v := 1) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ _ _ => ?_
  exact s_jcc (hM.stop.to 7 rfl) (fun _ => exit_ok hM.bad (by decide) nofun (quit _ nofun) _) fun _ => s_jmp (hM.stop.to 8 rfl) (quit_ok quit hM.quit _)

theorem conv_try (hM : M.Ok) (hA : M.Clear A) (hg : M.Guards gs) {a : Nat} (hs : Stand M (M.With A a) m s) {f : Fn} {c : Nat} {F : FnI} (hF : M.Conv f c F)
    (hc : At (M.X E gs rs out d) i (.call F.entry)) (as : List Nat) (hl : as.length = c) (h0 : 0 < c → V s .rdi = as.getD 0 0) (h1 : 1 < c → V s .rsi = as.getD 1 0)
    (stop : ∀ m' s', Ev M.D.P (M.D.P f) m (R.args as) (.stop m') → Stand M (M.With A a) m' s' → (M.X E gs rs out d).Sf (M.D.stop + 1) s')
    (k : ∀ m' l' s', Ev M.D.P (M.D.P f) m (R.args as) (.go m' l') → Stand M (M.With A a) m' s' → V s' .rax = l' 0 → Kept4 s s' →
      (M.X E gs rs out d).Sf (i + 1) s') : (M.X E gs rs out d).Sf i s := by
  refine call_fn hM (hA.with hM a) hg hs hF.fn hc as (hl.trans hF.n.symm) (fun p hp => ?_)
    (fun m' s' hv hm far kn => leave_ok hM (hM.stop.to 0 rfl) hm far kn fun s'' h => stop m' s'' hv h) fun m' l' s' he hst hr hk =>
    k m' l' s' he hst (hF.res ▸ hr) ⟨hk _ (hF.keep _ (by simp)) (by decide), hk _ (hF.keep _ (by simp)) (by decide), hk _ (hF.keep _ (by simp)) (by decide), hk _ (hF.keep _ (by simp)) (by decide)⟩
  rw [hF.par] at hp
  match c, hp with
  | 0, hp => cases hp
  | 1, hp => obtain rfl := List.mem_singleton.mp hp; exact ⟨nofun, h0 (by decide)⟩
  | c + 2, hp =>
    simp only [List.take_succ_cons, List.take_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨nofun, h0 (by omega)⟩
    · exact ⟨nofun, h1 (by omega)⟩

theorem conv_ok (hM : M.Ok) (hA : M.Clear A) (hg : M.Guards gs) (hs : Stand M (M.With A 0) m s) {f : Fn} {c : Nat} {F : FnI} (hF : M.Conv f c F)
    (hc : At (M.X E gs rs out d) i (.call F.entry)) (as : List Nat) (hl : as.length = c) (h0 : 0 < c → V s .rdi = as.getD 0 0) (h1 : 1 < c → V s .rsi = as.getD 1 0)
    (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    (k : ∀ m' l' s', Ev M.D.P (M.D.P f) m (R.args as) (.go m' l') → Stand M (M.With A 0) m' s' → V s' .rax = l' 0 → Kept4 s s' →
      (M.X E gs rs out d).Sf (i + 1) s') : (M.X E gs rs out d).Sf i s :=
  conv_try hM hA hg hs hF hc as hl h0 h1 (fun _ _ _ h => halt_ok hM quit h) k

structure WorkAt where
  b : Nat
  search : FnI
  cut : FnI
  size : FnI
  last : FnI
  read : FnI
  more : FnI
  fin : FnI
  owed : FnI
  no : Nat
  again : FnI
  top : Nat
  say : Nat
  take : Nat

def WorkAt.head (W : WorkAt) : List Item :=
  [some (.mov 64 .r14 (.r .rax)), some (.mov 64 .rdi (.r .r14)), some (.call W.cut.entry), some (.mov 64 .r12 (.r .rax)),
   some (.mov 64 .rdi (.r .r14)), some (.mov 64 .rsi (.r .r12)), some (.call W.size.entry), some (.mov 64 .r13 (.r .rax))]

def WorkAt.first (W : WorkAt) : List Item :=
  [some (.mov 64 .rdi (.r .r14)), some (.mov 64 .rsi (.r .r13)), some (.call W.read.entry),
   some (.bin .add .r12 (.r .r13)), some (.mov 64 .rdi (.r .r14)), some (.mov 64 .rsi (.r .r12)), some (.call W.size.entry), some (.mov 64 .r13 (.r .rax)),
   some (.cmp 64 (.r .r13) (.i 0)), some (.jcc .e (W.b + 58))]

def WorkAt.next (W : WorkAt) : List Item :=
  [some (.mov 64 .rdi (.r .r14)), some (.mov 64 .rsi (.r .r13)), some (.call W.more.entry), some (.jmp (W.b + 29))]

def WorkAt.mid (W : WorkAt) (stop text : Nat) : List Item :=
  [some (.mov 64 .rdi (.r .r14)), some (.call W.last.entry), some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .e (W.b + 72)),
   some (.big .rsi text), some (.bin .add .rsi (.r .r13)), some (.mov 32 .rdx (.i 1)), some (.mov 64 .r10 (.r .r12)),
   some (.bin .add .r10 (.r .r13)), some (.mov 32 .rdi (.i 0)), some (.mov 32 .rax (.i 17)), none,
   some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .ne stop)]

def WorkAt.tail (W : WorkAt) : List Item :=
  [some (.mov 64 .rdi (.r .r14)), some (.call W.fin.entry), some (.bin .add .r14 (.i 1)), some (.st 64 (.sl 0) (.r .r14)),
   some (.mov 64 .rdi (.sl 0)), some (.bin .and .rdi (.i 65535)), some (.call W.search.entry), some (.cmp 64 (.r .rax) (.i 0)), some (.jcc .ne W.no),
   some (.mov 64 .rdi (.sl 0)), some (.bin .and .rdi (.i 65535)), some (.bin .sub .rdi (.i 1)), some (.st 64 (.sl 0) (.i 0)), some (.call W.owed.entry), some (.jmp W.take)]

/-- In the cell at the first `rsp` while a helper works. -/
def HELPING : Nat := 16385

/-- The cell at the first `rsp` while the start calls `.top`. No run has this number. -/
def MARK : Nat := 16384

def retryHead (again top say : Nat) : List Item :=
  [some (.mov 64 .r12 (.r .rdi)), some (.st 64 (.sl 0) (.i 0)), some (.call again), some (.cmp 64 (.r .r12) (.i MARK)), some (.jcc .e top), some (.cmp 64 (.r .r12) (.i HELPING)), some (.jcc .e say)]

/-- A run is searched again at most this often, times 65536: the cell counts above its low 16 bits. -/
def TRIES : Nat := 2 ^ 62

def WorkAt.retry (W : WorkAt) (stop : Nat) : List Item := retryHead W.again.entry W.top W.say ++
  [some (.big .rcx TRIES), some (.cmp 64 (.r .r12) (.r .rcx)), some (.jcc .ae stop), some (.bin .add .r12 (.i 65536)), some (.st 64 (.sl 0) (.r .r12)), some (.jmp (W.b + 76))]

structure Im.Works (M : Im) (W : WorkAt) (ops : List Fn) : Prop where
  head : M.Items W.b W.head
  pull : M.Items (W.b + 8) (pullItems M.quit (M.L.pl .tx 0) (W.b + 8) (W.b + 26))
  first : M.Items (W.b + 26) W.first
  pull' : M.Items (W.b + 36) (pullItems M.quit (M.L.pl .tx 0) (W.b + 36) (W.b + 54))
  next : M.Items (W.b + 54) W.next
  mid : M.Items (W.b + 58) (W.mid M.quit (M.L.pl .tx 0))
  tail : M.Items (W.b + 72) W.tail
  cut : M.Conv .cut 1 W.cut
  size : M.Conv .size 2 W.size
  last : M.Conv .last 1 W.last
  read : M.Conv .read 2 W.read
  more : M.Conv .put 2 W.more
  fin : M.Conv .fin 1 W.fin
  owed : M.Conv .owed 1 W.owed
  retry : M.Items (M.D.stop + 9) (W.retry M.quit)
  again : M.Conv .again 0 W.again
  search : ∃ f, M.Conv f 1 W.search ∧ ∀ m as, (∀ m' l, Ev M.D.P (M.D.P f) m (R.args as) (.go m' l) → Reach M.D.P ops m m') ∧
    ∀ m', Ev M.D.P (M.D.P f) m (R.args as) (.stop m') → Halts M.D.P ops m m'
  pcut : M.D.P .cut = Glue.cut
  psize : M.D.P .size = Glue.size
  plast : M.D.P .last = Glue.last
  cu : ∀ f, f = .read ∨ f = .put → ∀ m as m' l, Ev M.D.P (M.D.P f) m as (.go m' l) → ∀ i, rd m' .cu i = rd m .cu i

inductive Fed (P : Fn → Stmt) (a : Nat) (m : Mem) : Bytes → Mem → Prop
  | first {t m₁ m' l} : Text m t m₁ → Ev P (P .read) m₁ (R.args [a, t.length]) (.go m' l) → Fed P a m t m'
  | more {t t' m₁ m₂ m' l} : Fed P a m t m₁ → Text m₁ t' m₂ → Ev P (P .put) m₂ (R.args [a, t'.length]) (.go m' l) → Fed P a m (t ++ t') m'

def Took (P : Fn → Stmt) (a : Nat) (m : Mem) (t : Bytes) (m' : Mem) : Prop :=
  ∃ m₁ m₂ l, Fed P a m t m₁ ∧ (∀ c, c ≠ .tx → m₂ c = m₁ c) ∧ Ev P (P .fin) m₂ (R.args [a]) (.go m' l)

structure Ran (P : Fn → Stmt) (ops : List Fn) (a : Nat) (t : Bytes) (l : List ReadEv) (m m' : Mem) : Prop where
  lt : a < rd m .cu 0
  size : rd m .cu ((a + 2) % 2 ^ 64) = rd m .cu ((a + 1) % 2 ^ 64) + t.length
  reads : ((a + 1) % 2 ^ 64 ≠ rd m .cu 0 ∧ Part (rd m .cu ((a + 1) % 2 ^ 64)) t l) ∨
    ((a + 1) % 2 ^ 64 = rd m .cu 0 ∧ ∃ l₀, Part (rd m .cu ((a + 1) % 2 ^ 64)) t l₀ ∧ l = l₀ ++ [⟨rd m .cu ((a + 1) % 2 ^ 64) + t.length, 1, []⟩])
  mem : ∃ m₁ m₂ l₂, Took P a m t m₁ ∧ Reach P ops m₁ m₂ ∧ Ev P (P .owed) m₂ (R.args [a]) (.go m' l₂)

variable {W : WorkAt} {ops : List Fn}

theorem retry_ok (hM : M.Ok) (hA : M.Clear A) (hA' : M.Cell A) (hg : M.Guards gs) {F : FnI} (hF : M.Conv .again 0 F) {top say : Nat} (hr : M.Items (M.D.stop + 9) (retryHead F.entry top say))
    {a : Nat} (ha : a < 2 ^ 64) (h0 : a ≠ 0) (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩) (hs : Stand M (M.With A a) m s)
    (yes : ∀ m' l s', a = MARK → Ev M.D.P (M.D.P .again) m (R.args []) (.go m' l) → Stand M (M.With A 0) m' s' → (M.X E gs rs out d).Sf top s')
    (help : ∀ m' s', a = HELPING → Stand M (M.With A 0) m' s' → (M.X E gs rs out d).Sf say s')
    (no : ∀ m' l s', a ≠ MARK → a ≠ HELPING → Ev M.D.P (M.D.P .again) m (R.args []) (.go m' l) → Stand M (M.With A 0) m' s' → V s' .r12 = a → (M.X E gs rs out d).Sf (M.D.stop + 9 + 7) s') :
    (M.X E gs rs out d).Sf (M.D.stop + 1) s := by
  refine s_mov (.inr rfl) (hM.stop.to 1 rfl) hs.saved (fun _ => ?_) ha
  refine s_cmp (.inr rfl) (hM.stop.to 2 rfl) (reg_val _ .rdi) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
  rw [V_nat, ite_eq_left rfl, Nat.mod_eq_of_lt ha] at hz
  refine s_jcc (hM.stop.to 3 rfl) (fun _ => ?_) fun hj => absurd (show (!st.zf) = false from hj) (by rw [hz]; simpa using h0)
  refine s_mov (.inr rfl) (hr.to 0 rfl) (reg_val _ .rdi) (fun _ => ?_) (BitVec.isLt _)
  refine save_ok hM hA' ((hs.less.put (by decide)).flags.put (by decide)) (hr.to 1 rfl) (o := .i 0) (a := 0) ⟨by decide, rfl⟩ (by decide) fun s₅ hs₅ q₅ => ?_
  refine conv_ok hM hA hg hs₅ hF (hr.to 2 rfl) [] rfl (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) quit fun m₆ l₆ s₆ e₆ hs₆ _ k₆ => ?_
  have r12 : V s₆ .r12 = a := k₆.1.trans ((q₅ .r12).trans (by simp only [V_nat, V_flags, reduceCtorEq, ↓reduceIte]; rw [Nat.mod_mod, Nat.mod_eq_of_lt ha]))
  refine s_cmp (.inr rfl) (hr.to 3 rfl) (reg_val _ .r12) nofun (b := .i MARK) (v := MARK) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
  rw [r12] at hz
  refine s_jcc (hr.to 4 rfl) (fun hj => ?_) fun hj => ?_
  · have hj : st.zf = true := hj
    rw [hz] at hj; exact yes m₆ l₆ _ (by simpa using hj) e₆ hs₆.flags
  · have hj : st.zf = false := hj
    rw [hz] at hj
    have n1 : a ≠ MARK := by simpa using hj
    refine s_cmp (.inr rfl) (hr.to 5 rfl) (reg_val _ .r12) nofun (b := .i HELPING) (v := HELPING) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
    rw [V_flags, r12] at hz
    refine s_jcc (hr.to 6 rfl) (fun hj => ?_) fun hj => ?_
    · have hj : st.zf = true := hj
      rw [hz] at hj; exact help m₆ _ (by simpa using hj) hs₆.flags.flags
    · have hj : st.zf = false := hj
      rw [hz] at hj; exact no m₆ l₆ _ n1 (by simpa using hj) e₆ hs₆.flags.flags r12

theorem V_and {s : Cpu.State} {d r : Gpr} {st : Cpu.Flags} :
    V (put s d (Bin.f .and (s.get d) (.ofNat 64 65535)) st) r = if r = d then V s d % 65536 else V s r := by
  rw [V_put]; congr 1
  show (s.get d &&& .ofNat 64 65535).toNat = _
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem search_loop (hM : M.Ok) (hA : M.Clear A) (hA' : M.Cell A) (hg : M.Guards gs) (hW : M.Works W ops) {a : Nat} (hR : a ≤ Glue.ROW) (h0 : a ≠ 0)
    (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    (over : ∀ m' s', Stand M A m' s' → (M.X E gs rs out d).Sf (W.no) s')
    (k : ∀ v m' s', v % 65536 = a → v < 2 ^ 64 → Reach M.D.P ops m m' → Stand M (M.With A v) m' s' → (M.X E gs rs out d).Sf (W.b + 81) s') :
    ∀ (t v : Nat) (m' : Mem) (s : Cpu.State), TRIES + 65536 - v = t → v % 65536 = a → v < TRIES + 65536 → Reach M.D.P ops m m' → Stand M (M.With A v) m' s →
      (M.X E gs rs out d).Sf (W.b + 76) s := by
  have hc := hW.tail
  have e512 : Glue.ROW = 16382 := rfl
  have eT : TRIES = 2 ^ 62 := rfl
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
  intro v m' s ht hv hl hr hs
  have ha : v < 2 ^ 64 := by omega
  obtain ⟨f, hF, acts⟩ := hW.search
  refine s_mov (.inr rfl) (hc.to 4 rfl) hs.saved (fun _ => ?_) ha
  refine s_bin (hc.to 5 rfl) (v := 65535) ⟨by decide, rfl⟩ fun _ => ?_
  refine conv_try hM hA hg ((hs.put (by decide)).put (by decide)) hF (hc.to 6 rfl) [a] rfl (fun _ => ?_) (fun h => absurd h (by decide)) (fun m₃ s₄ e₃ hs₄ => ?_) fun m₃ l₃ s₄ e₃ hs₄ _ _ => ?_
  · simp only [V_and, V_nat, ↓reduceIte]; rw [Nat.mod_eq_of_lt ha]; exact hv
  rotate_left
  · refine s_cmp (.inr rfl) (hc.to 7 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun _ _ _ => ?_
    exact s_jcc (hc.to 8 rfl) (fun _ => over m₃ _ hs₄.less.flags) fun _ => k v m₃ _ hv ha (hr.trans ((acts _ _).1 _ _ e₃)) hs₄.flags
  obtain ⟨m₁, f, hf, as, h1, h2⟩ := (acts _ _).2 _ e₃
  refine retry_ok hM hA hA' hg hW.again hW.retry.app.1 ha (by omega) quit hs₄ (fun _ _ _ e => absurd e (by unfold MARK; omega)) (fun _ _ e => absurd e (by unfold HELPING; omega)) fun m₆ l₆ s₆ _ _ e₆ hs₆ r12 => ?_
  have hr' := hW.retry.app.2
  refine s_big (hr'.to 0 rfl) fun _ => ?_
  refine s_cmp (.inr rfl) (hr'.to 1 rfl) (reg_val _ .r12) nofun (reg_val _ .rcx) (BitVec.isLt _) (BitVec.isLt _) fun st _ hcf => ?_
  refine s_jcc (hr'.to 2 rfl) (fun _ => quit_ok quit hM.quit _) fun hj => ?_
  have hj : (!st.cf) = false := hj
  rw [hcf] at hj
  simp only [V_nat, reduceCtorEq, ↓reduceIte, r12, Bool.not_eq_false', decide_eq_true_eq] at hj
  refine s_bin (hr'.to 3 rfl) (v := 65536) ⟨by decide, rfl⟩ fun _ => ?_
  have hv' : v < TRIES := by rw [eT] at hj ⊢; omega
  refine save_ok hM hA' (((hs₆.less.put (by decide)).flags).put (by decide)) (hr'.to 4 rfl) (o := .r .r12) (a := v + 65536) ?_ (by omega) fun s₇ hs₇ _ => ?_
  · refine (congrArg (Opd.val 64 _ · (.r .r12)) ?_).mp (reg_val _ .r12)
    simp only [V_add, V_flags, V_nat, reduceCtorEq, ↓reduceIte, r12]; omega
  exact s_jmp (hr'.to 5 rfl) (ih _ (by omega) (v + 65536) m₆ s₇ rfl (by omega) (by omega) (.again f as (hr.trans h1) hf h2 e₆) hs₇)

theorem finish_ok (hM : M.Ok) (hA : M.Clear A) (hA' : M.Cell A) (hg : M.Guards gs) (hW : M.Works W ops) (hs : Stand M (M.With A 0) m s) {a : Nat} (hR : a + 1 ≤ Glue.ROW)
    (r14 : V s .r14 = a) (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    (over : ∀ m' s', Stand M A m' s' → (M.X E gs rs out d).Sf (W.no) s')
    (k : ∀ m₂ m₃ m' l₂ l₃ s', Ev M.D.P (M.D.P .fin) m (R.args [a]) (.go m₂ l₂) → Reach M.D.P ops m₂ m₃ → Ev M.D.P (M.D.P .owed) m₃ (R.args [a]) (.go m' l₃) →
      Stand M (M.With A 0) m' s' → (M.X E gs rs out d).Sf W.take s') : (M.X E gs rs out d).Sf (W.b + 72) s := by
  have hc := hW.tail
  have e512 : Glue.ROW = 16382 := rfl
  have ha : a + 1 < 2 ^ 64 := by omega
  refine s_mov (.inr rfl) (hc.to 0 rfl) (reg_val _ .r14) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM hA hg (hs.put (by decide)) hW.fin (hc.to 1 rfl) [a] rfl (fun _ => ?_) (fun h => absurd h (by decide)) quit fun m₂ l₂ s₂ e₂ hs₂ _ k₂ => ?_
  · simp only [V_nat, ↓reduceIte]; rw [r14]; exact Nat.mod_eq_of_lt (by omega)
  have x14 : V s₂ .r14 = a := k₂.2.2.1.trans (by simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact r14)
  refine s_bin (hc.to 2 rfl) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
  refine save_ok hM hA' (hs₂.less.put (by decide)) (hc.to 3 rfl) (o := .r .r14) (a := a + 1) ?_ ha fun s₃ hs₃ _ => ?_
  · refine (congrArg (Opd.val 64 _ · (.r .r14)) ?_).mp (reg_val _ .r14)
    rw [V_add, ite_eq_left rfl, x14, Nat.mod_eq_of_lt ha]
  refine search_loop hM hA hA' hg hW hR (Nat.succ_ne_zero a) quit over (fun v m₃ s₄ hv lv e₃ hs₄ => ?_) _ (a + 1) m₂ s₃ rfl (by omega) (by unfold TRIES; omega) .refl hs₃
  refine s_mov (.inr rfl) (hc.to 9 rfl) hs₄.saved (fun _ => ?_) lv
  refine s_bin (hc.to 10 rfl) (v := 65535) ⟨by decide, rfl⟩ fun _ => ?_
  refine s_bin (hc.to 11 rfl) (v := 1) ⟨by decide, rfl⟩ fun _ => ?_
  refine save_ok hM hA' (((hs₄.less.put (by decide)).put (by decide)).put (by decide)) (hc.to 12 rfl) (o := .i 0) (a := 0) ⟨by decide, rfl⟩ (by decide) fun s₅ hs₅ q₅ => ?_
  refine conv_ok hM hA hg hs₅ hW.owed (hc.to 13 rfl) [a] rfl (fun _ => ?_) (fun h => absurd h (by decide)) quit fun m' l₃ s₆ e₄ hs₆ _ _ => ?_
  · simp only [q₅, V_sub, V_and, V_nat, ↓reduceIte, Nat.mod_eq_of_lt lv, hv]
    show (2 ^ 64 - 1 % 2 ^ 64 + (a + 1)) % 2 ^ 64 = a; omega
  exact s_jmp (hc.to 14 rfl) (k m₂ m₃ m' l₂ l₃ s₆ e₂ e₃ e₄ hs₆)

theorem feed_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hA : M.Clear A) (hg : M.Guards gs) (hW : M.Works W ops) {a o e : Nat} (ha : a < 2 ^ 64)
    (he : rd m .cu ((a + 2) % 2 ^ 64) = e) (quit : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    (k : ∀ rs' l t m' s', rs' = rs ++ l → Fed M.D.P a m t m' → Part o t l → e = o + t.length → Stand M (M.With A 0) m' s' → V s' .r12 = e → V s' .r13 = 0 → V s' .r14 = a →
      (M.X E gs rs' out (quit _ _ nofun)).Sf (W.b + 58) s') :
    ∀ v rs' l t m' s', e - (o + t.length) = v → rs' = rs ++ l → Fed M.D.P a m t m' → Part o t l → Stand M (M.With A 0) m' s' → V s' .r12 + V s' .r13 = o + t.length → o + t.length ≤ e → V s' .r14 = a →
      (M.X E gs rs' out (quit _ _ nofun)).Sf (W.b + 29) s' := by
  have hlong : Glue.LONG = 2 ^ 27 := rfl
  have e64 : e < 2 ^ 64 := he ▸ R.rd_lt m .cu _
  have hc := hW.first
  have hn := hW.next
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
  intro rs' l t m' s' hv hl hf hp hs r12 le r14
  have cu : rd m' .cu ((a + 2) % 2 ^ 64) = e := by
    rw [← he]
    clear hs hp r12 le hv
    induction hf with
    | first g1 g2 => rw [hW.cu .read (.inl rfl) _ _ _ _ g2]; unfold rd; rw [g1.other .cu (by decide)]
    | more _ g1 g2 ih => rw [hW.cu .put (.inr rfl) _ _ _ _ g2, ← ih]; unfold rd; rw [g1.other .cu (by decide)]
  refine s_bin (hc.to 3 rfl) (reg_val _ .r13) fun _ => ?_
  refine s_mov (.inr rfl) (hc.to 4 rfl) (reg_val _ .r14) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inr rfl) (hc.to 5 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM hA hg (((hs.put (by decide)).put (by decide)).put (by decide)) hW.size (hc.to 6 rfl) [a, o + t.length] rfl (fun _ => ?_) (fun _ => ?_) (quit _)
    fun m₂ l₂ s₂ e₂ hs₂ x₂ k₂ => ?_
  · simp only [V_nat, V_add, reduceCtorEq, ↓reduceIte, r14, Nat.mod_eq_of_lt ha]; rfl
  · simp only [V_nat, V_add, reduceCtorEq, ↓reduceIte, r12]; rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]; rfl
  rw [hW.psize] at e₂
  obtain ⟨rfl, d1, d2, d3⟩ := Glue.size_ok e₂
  rw [cu] at d1 d2
  have p14 : V s₂ .r14 = a := k₂.2.2.1.trans (by simp only [V_nat, V_add, reduceCtorEq, ↓reduceIte, r14])
  have p12 : V s₂ .r12 = o + t.length := k₂.1.trans (by simp only [V_nat, V_add, reduceCtorEq, ↓reduceIte, r12]; exact Nat.mod_eq_of_lt (by omega))
  generalize l₂ 0 = w at d1 d2 d3 x₂
  refine s_mov (.inr rfl) (hc.to 7 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_cmp (.inr rfl) (hc.to 8 rfl) (reg_val _ .r13) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
  have q13 : ∀ st, V (put s₂ .r13 (.ofNat 64 (V s₂ .rax)) st) .r13 = w := fun _ => by simp only [V_nat, ↓reduceIte, x₂]; exact Nat.mod_eq_of_lt (by omega)
  have q12 : ∀ st, V (put s₂ .r13 (.ofNat 64 (V s₂ .rax)) st) .r12 = o + t.length := fun _ => by simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact p12
  have q14 : ∀ st, V (put s₂ .r13 (.ofNat 64 (V s₂ .rax)) st) .r14 = a := fun _ => by simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact p14
  rw [q13] at hz
  refine s_jcc (hc.to 9 rfl) (fun hj => ?_) fun hj => ?_
  · have hj : st.zf = true := hj
    rw [hz] at hj
    obtain rfl : w = 0 := by simpa using hj
    have q := d2 rfl
    exact k rs' l t _ _ hl hf hp q.symm (hs₂.put (by decide)).flags ((q12 _).trans q) (q13 _) (q14 _)
  refine pull_ok (o := o + t.length) (w := w) hM h1 (hA.with hM 0) (hs₂.put (by decide)).flags hW.pull' (by omega) (by omega) (q12 _) (q13 _) quit
    fun rs₃ l₃ t₃ m₃ s₃ hl₃ ht₃ hp₃ hx₃ hs₃ g12 g13 hk => ?_
  subst ht₃
  have w0 : t₃.length ≠ 0 := by
    have hj : st.zf = false := hj
    rw [hz] at hj; simpa using hj
  have r14' : V s₃ .r14 = a := (hk .r14 (by unfold Calm; decide)).trans (q14 _)
  refine s_mov (.inr rfl) (hn.to 0 rfl) (reg_val _ .r14) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inr rfl) (hn.to 1 rfl) (reg_val _ .r13) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM hA hg ((hs₃.put (by decide)).put (by decide)) hW.more (hn.to 2 rfl) [a, t₃.length] rfl (fun _ => ?_) (fun _ => ?_) (quit _) fun m₄ l₄ s₄ e₄ hs₄ _ k₄ => ?_
  · simp only [V_nat, reduceCtorEq, ↓reduceIte, r14']; exact Nat.mod_eq_of_lt ha
  · simp only [V_nat, reduceCtorEq, ↓reduceIte, g13]; exact Nat.mod_eq_of_lt (by omega)
  refine s_jmp (hn.to 3 rfl) (ih (e - (o + (t ++ t₃).length)) (by rw [List.length_append]; omega) rs₃ (l ++ l₃) (t ++ t₃) m₄ s₄ rfl (by rw [hl₃, hl, List.append_assoc]) (.more hf hx₃ e₄) (hp.join hp₃) hs₄ ?_ ?_ ?_)
  · rw [k₄.1, k₄.2.1, List.length_append]; simp only [V_nat, reduceCtorEq, ↓reduceIte, g12, g13]; omega
  · rw [List.length_append]; omega
  · rw [k₄.2.2.1]; simp only [V_nat, reduceCtorEq, ↓reduceIte, r14']

theorem work_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hA : M.Clear A) (hA' : M.Cell A) (hg : M.Guards gs) (hW : M.Works W ops) (hs : Stand M (M.With A 0) m s) {a : Nat} (hR : a + 1 ≤ Glue.ROW)
    (ra : V s .rax = a) (quit : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    (over : ∀ rs' m' s', Stand M A m' s' → (M.X E gs rs' out (quit _ _ nofun)).Sf (W.no) s')
    (k : ∀ rs' l t m' s', rs' = rs ++ l → Ran M.D.P ops a t l m m' → Stand M (M.With A 0) m' s' → (M.X E gs rs' out (quit _ _ nofun)).Sf W.take s') :
    (M.X E gs rs out d).Sf W.b s := by
  have hc := hW.head
  have ha : a < 2 ^ 64 := ra ▸ (s.get .rax).isLt
  have hlong : Glue.LONG = 2 ^ 27 := rfl
  refine s_mov (.inr rfl) (hc.to 0 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inr rfl) (hc.to 1 rfl) (reg_val _ .r14) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM hA hg ((hs.put (by decide)).put (by decide)) hW.cut (hc.to 2 rfl) [a] rfl (fun _ => ?_) (fun h => absurd h (by decide)) (quit _) fun m₁ l₁ s₁ e₁ hs₁ x₁ k₁ => ?_
  · simp only [V_nat, reduceCtorEq, ↓reduceIte, ra, Nat.mod_eq_of_lt ha]; rfl
  rw [hW.pcut] at e₁
  obtain ⟨rfl, c1, c2⟩ := Glue.cut_ok e₁
  have h64 : a + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt c1 (R.rd_lt m₁ .cu 0)
  have q14 : V s₁ .r14 = a := k₁.2.2.1.trans (by simp only [V_nat, reduceCtorEq, ↓reduceIte, ra, Nat.mod_eq_of_lt ha])
  generalize ho : rd m₁ .cu ((a + 1) % 2 ^ 64) = o at *
  have o64 : o < 2 ^ 64 := ho ▸ R.rd_lt m₁ .cu _
  refine s_mov (.inr rfl) (hc.to 3 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inr rfl) (hc.to 4 rfl) (reg_val _ .r14) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inr rfl) (hc.to 5 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM hA hg (((hs₁.put (by decide)).put (by decide)).put (by decide)) hW.size (hc.to 6 rfl) [a, o] rfl (fun _ => ?_) (fun _ => ?_) (quit _) fun m₂ l₂ s₂ e₂ hs₂ x₂ k₂ => ?_
  · simp only [V_nat, reduceCtorEq, ↓reduceIte, q14, Nat.mod_eq_of_lt ha]; rfl
  · simp only [V_nat, reduceCtorEq, ↓reduceIte, x₁, c2, Nat.mod_eq_of_lt o64]; rfl
  rw [hW.psize] at e₂
  obtain ⟨rfl, d1, d2, d3⟩ := Glue.size_ok e₂
  have p14 : V s₂ .r14 = a := k₂.2.2.1.trans (by simp only [V_nat, reduceCtorEq, ↓reduceIte, q14])
  have p12 : V s₂ .r12 = o := k₂.1.trans (by simp only [V_nat, reduceCtorEq, ↓reduceIte, x₁, c2]; exact Nat.mod_eq_of_lt o64)
  refine s_mov (.inr rfl) (hc.to 7 rfl) (reg_val _ .rax) (fun _ => ?_) (BitVec.isLt _)
  generalize l₂ 0 = w at d1 d2 d3 x₂
  generalize he : rd m₂ .cu ((a + 2) % 2 ^ 64) = e at *
  have e64 : e < 2 ^ 64 := he ▸ R.rd_lt m₂ .cu _
  refine pull_ok (o := o) (w := w) hM h1 (hA.with hM 0) (hs₂.put (by decide)) hW.pull (by omega) (by omega) ?_ ?_ quit fun rs' l t m₃ s₃ hl ht hp hx hs₃ q12 q13 hk => ?_
  · simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact p12
  · simp only [V_nat, ↓reduceIte, x₂]; exact Nat.mod_eq_of_lt (by omega)
  have r14 : V s₃ .r14 = a := (hk .r14 (by unfold Calm; decide)).trans (by simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact p14)
  subst ht
  have hf := hW.first
  refine s_mov (.inr rfl) (hf.to 0 rfl) (reg_val _ .r14) (fun _ => ?_) (BitVec.isLt _)
  refine s_mov (.inr rfl) (hf.to 1 rfl) (reg_val _ .r13) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM hA hg ((hs₃.put (by decide)).put (by decide)) hW.read (hf.to 2 rfl) [a, t.length] rfl (fun _ => ?_) (fun _ => ?_) (quit _) fun m₄ l₄ s₄ e₄ hs₄ _ k₄ => ?_
  · simp only [V_nat, reduceCtorEq, ↓reduceIte, r14]; exact Nat.mod_eq_of_lt ha
  · simp only [V_nat, reduceCtorEq, ↓reduceIte, q13]; exact Nat.mod_eq_of_lt (by omega)
  refine feed_ok (rs := rs) (m := m₂) (o := o) (e := e) hM h1 hA hg hW ha he quit (fun rs₁ l t m₁ s₅ hl hfed hp hsz hs₅ g12 g13 g14 => ?_) _ rs' l t m₄ s₄ rfl hl (.first hx e₄) hp hs₄
    ?_ d1 ?_
  rotate_left
  · rw [k₄.1, k₄.2.1]; simp only [V_nat, reduceCtorEq, ↓reduceIte, q12, q13]
  · rw [k₄.2.2.1]; simp only [V_nat, reduceCtorEq, ↓reduceIte, r14]
  clear hs₂ hs₃ hs₄ hx e₄ k₄ hk e₂ x₂ k₂ q12 q13 r14
  have hcu : rd m₁ .cu 0 = rd m₂ .cu 0 := by
    clear hs₅ hp hsz
    induction hfed with
    | first g1 g2 => rw [hW.cu .read (.inl rfl) _ _ _ _ g2]; unfold rd; rw [g1.other .cu (by decide)]
    | more _ g1 g2 ih => rw [hW.cu .put (.inr rfl) _ _ _ _ g2, ← ih]; unfold rd; rw [g1.other .cu (by decide)]
  have hm := hW.mid
  refine s_mov (.inr rfl) (hm.to 0 rfl) (reg_val _ .r14) (fun _ => ?_) (BitVec.isLt _)
  refine conv_ok hM hA hg (hs₅.put (by decide)) hW.last (hm.to 1 rfl) [a] rfl (fun _ => ?_) (fun h => absurd h (by decide)) (quit _) fun m₄ l₄ s₄ e₄ hs₄ x₄ k₄ => ?_
  · simp only [V_nat, ↓reduceIte, g14]; exact Nat.mod_eq_of_lt ha
  rw [hW.plast] at e₄
  obtain ⟨rfl, f1⟩ := Glue.last_ok e₄
  rw [hcu] at f1
  have g12 : V s₄ .r12 = e := k₄.1.trans (by simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact g12)
  have g13 : V s₄ .r13 = 0 := k₄.2.1.trans (by simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact g13)
  have g14 : V s₄ .r14 = a := k₄.2.2.1.trans (by simp only [V_nat, reduceCtorEq, ↓reduceIte]; exact g14)
  refine s_cmp (.inr rfl) (hm.to 2 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st hz _ => ?_
  refine s_jcc (hm.to 3 rfl) (fun hj => ?_) fun hj => ?_
  · have hj : st.zf = true := hj
    rw [hz, x₄] at hj
    refine finish_ok hM hA hA' hg hW hs₄.flags hR g14 (quit _) (fun m' s' hs' => over _ m' s' hs') fun m₅ m₆ m' l₅ l₆ s' e₅ e₆ e₇ hs' => ?_
    exact k rs₁ l t m' s' hl ⟨c1, by rw [ho, he]; exact hsz, .inl ⟨f1.mp (by simpa using hj), by rw [ho]; exact hp⟩, m₅, m₆, l₆, ⟨_, _, l₅, hfed, fun _ _ => rfl, e₅⟩, e₆, e₇⟩ hs'
  · have hj : st.zf = false := hj
    rw [hz, x₄] at hj
    have hlast : (a + 1) % 2 ^ 64 = rd m₂ .cu 0 := Classical.not_not.mp fun h => by simp [f1.mpr h] at hj
    have hh := hM.high
    have htx := hM.L.bound .tx 0 (by decide)
    refine s_big (hm.to 4 rfl) fun _ => ?_
    refine s_bin (hm.to 5 rfl) (reg_val _ .r13) fun _ => ?_
    refine s_mov (.inl rfl) (hm.to 6 rfl) (v := 1) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_mov (.inr rfl) (hm.to 7 rfl) (reg_val _ .r12) (fun _ => ?_) (BitVec.isLt _)
    refine s_bin (hm.to 8 rfl) (reg_val _ .r13) fun _ => ?_
    refine s_mov (.inl rfl) (hm.to 9 rfl) (v := 0) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
    refine s_mov (.inl rfl) (hm.to 10 rfl) (v := 17) ⟨by decide, rfl⟩ (fun st10 => ?_) (by decide)
    generalize hs5 : put _ Gpr.rax _ st10 = s₅
    have b1 : V s₅ .rax = 17 := by rw [← hs5]; simp only [V_nat, ↓reduceIte] <;> omega
    have b2 : V s₅ .rdi = 0 := by rw [← hs5]; simp only [V_nat, reduceCtorEq, ↓reduceIte] <;> omega
    have b3 : V s₅ .r10 = e := by rw [← hs5]; simp only [V_nat, V_add, V_flags, reduceCtorEq, ↓reduceIte, g12, g13]; omega
    have b4 : V s₅ .rdx = 1 := by rw [← hs5]; simp only [V_nat, V_add, V_flags, reduceCtorEq, ↓reduceIte] <;> omega
    have b5 : V s₅ .rsi = M.L.pl .tx 0 := by rw [← hs5]; simp only [V_nat, V_add, V_flags, reduceCtorEq, ↓reduceIte, g13]; omega
    have b14 : V s₅ .r14 = a := by rw [← hs5]; simp only [V_nat, V_add, V_flags, reduceCtorEq, ↓reduceIte, g14]
    have bsp : V s₅ .rsp = V s₄ .rsp := by rw [← hs5]; simp only [V_nat, V_add, V_flags, reduceCtorEq, ↓reduceIte]
    have bm : s₅.mem = s₄.mem := by rw [← hs5]; rfl
    clear hs5
    have hs₅ : Stand M (M.With A 0) m₄ s₅ := ⟨bsp.trans hs₄.sp, bm ▸ hs₄.mem, bm ▸ hs₄.kn, bm ▸ hs₄.far⟩
    refine read_ok (i := W.b + 58 + 11) (p := 0) (w := 1) (o := e) (m := m₄) hM h1 hs₅.mem (fun k it hk => ?_) quit (by omega) b1 b2 b3 b4 b5
      (fun got rest s₆ hlen hm6 hb6 r6 hreg => ?_) (fun bs s₆ hlen hm6 hb6 r6 hreg => ?_)
    · cases k with
      | zero => exact hm 11 it hk
      | succ k => cases hk
    · refine s_cmp (.inr rfl) (hm.to 12 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st12 hz _ => ?_
      refine s_jcc (hm.to 13 rfl) (fun _ => quit_ok (quit _) hM.quit _) fun hj => ?_
      have hj : (!st12.zf) = false := hj
      rw [hz, r6] at hj
      obtain rfl : got = [] := List.length_eq_zero_iff.mp (by simpa using hj)
      have hs₆ := hs₅.beside hM (hA.with hM 0) hm6 hb6 (hreg .rsp nofun nofun nofun)
      refine finish_ok hM hA hA' hg hW hs₆.flags hR ((hreg .r14 nofun nofun nofun).trans b14) (quit _) (fun m' s' hs' => over _ m' s' hs') fun m₅ m₆ m' l₅ l₆ s' e₅ e₆ e₇ hs' => ?_
      exact k (rs₁ ++ [⟨e, 1, []⟩]) (l ++ [⟨e, 1, []⟩]) t m' s' (by rw [hl, List.append_assoc])
        ⟨c1, by rw [ho, he]; exact hsz, .inr ⟨hlast, l, by rw [ho]; exact hp, by rw [ho, ← hsz]⟩, m₅, m₆, l₆, ⟨_, _, l₅, hfed, fun c hc => funext fun j => fill_other hc j, e₅⟩, e₆, e₇⟩ hs'
    · refine s_cmp (.inr rfl) (hm.to 12 rfl) (reg_val _ .rax) nofun (b := .i 0) (v := 0) ⟨by decide, rfl⟩ (BitVec.isLt _) (by decide) fun st12 hz _ => ?_
      refine s_jcc (hm.to 13 rfl) (fun _ => quit_ok (quit _) hM.quit _) fun hj => ?_
      exfalso
      have hj : (!st12.zf) = false := hj
      have hz : st12.zf = decide (V s₆ .rax = 0) := hz
      rw [hz] at hj
      simp at hj
      omega

end Soulgem.C
