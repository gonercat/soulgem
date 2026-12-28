import Soulgem.Compiler.Whole
import Soulgem.Machine.CrewMem

/-! Steps of the start code: one instruction, a call of a checked function, a read of the input. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem Loc Col rd)

abbrev Item := Option I

structure Im where
  img : Bytes
  e : Elf
  off : Nat → Nat
  K : Stack
  D : Prg

def Im.quit (M : Im) : Nat := M.D.quit
def Im.L (M : Im) : Lay := M.D.L

def Im.sp (M : Im) : Nat := M.K.top + 8

def Im.pc (M : Im) (i : Nat) : Cpu.Word := M.e.addr (M.off i)

def Im.guard (M : Im) : Range := ⟨.ofNat 64 (M.K.bot - guardLen), guardLen⟩

structure Im.Guards (M : Im) (gs : List Range) : Prop where
  mem : M.guard ∈ gs
  whole : torn ∉ gs

abbrev Im.X (M : Im) (R : Ends) (gs : List Range) (rs : List ReadEv) (out : Bytes) (d : R.run ⟨rs, out, .killed⟩) : Ctx :=
  ⟨M.img, M.e, R, M.off, gs, rs, out, d⟩

def Im.Items (M : Im) (j : Nat) (l : List Item) : Prop := ∀ k it, l[k]? = some it →
  match it with
  | none => Cpu.fetch M.img M.e (M.pc (j + k)) = some Cpu.Fetched.syscall ∧ M.pc (j + k) + 2 = M.pc (j + k + 1)
  | some c => ∀ R gs rs out d, At (M.X R gs rs out d) (j + k) c

/-- Ends the program with `c`; if the call fails, `ud2` kills it. -/
def exits (c : Nat) : List Item := [some (.mov 32 .rdi (.i c)), some (.mov 32 .rax (.i 231)), none, some .trap]

/-- The cell in which the loader says that the file has a fault. -/
def FLAWED : Nat := 261

/-- A refusal in a checked function lands here. The cell at the first `rsp` is 0 if none is left; then the program ends, with 1 if the file has a fault. -/
def Im.halt (M : Im) : List Item := [some (.big .rsp M.sp), some (.mov 64 .rdi (.sl 0)), some (.cmp 64 (.r .rdi) (.i 0)),
  some (.jcc .ne (M.D.stop + 9)), some (.big .rbx (M.L.pl .gl FLAWED)), some (.mov 64 .rax (.m ⟨.rbx, none, 0⟩)), some (.cmp 64 (.r .rax) (.i 1)),
  some (.jcc .e (M.quit + 4)), some (.jmp M.quit)]

/-- Bytes that the glue leaves known: the stack and the count of rounds that are left. -/
def Im.Own (M : Im) (a : Addr) : Prop := M.K.bot ≤ a.toNat ∨ M.L.tick ≤ a.toNat ∧ a.toNat < M.L.tick + 8

structure Im.Ok (M : Im) : Prop where
  elf : elf? M.img = some M.e
  text : M.e.base.toNat + M.img.length ≤ M.K.bot
  L : M.L.Ok
  K : M.K.Ok
  size : M.K.bot ≤ M.K.top
  room : M.K.top + 24 ≤ M.L.lo
  high : M.L.hi ≤ 2 ^ 46
  tick : M.L.tick < 2 ^ 31
  code : ∀ X : Ctx, X.img = M.img → X.e = M.e → X.off = M.off → ∀ i c, M.D.code i = some c → At X i c
  checked : Checked M.D
  stop : M.Items M.D.stop M.halt
  quit : M.Items M.quit (exits 2)
  bad : M.Items (M.quit + 4) (exits 1)
  ret : M.D.code M.D.back = some .ret

variable {M : Im} {E : Ends} {gs : List Range} {rs : List ReadEv} {out : Bytes} {d : E.run ⟨rs, out, .killed⟩}
variable {i j : Nat} {m : Mem} {s : Cpu.State}

theorem Im.Items.app {a b : List Item} (h : M.Items j (a ++ b)) : M.Items j a ∧ M.Items (j + a.length) b := by
  refine ⟨fun k it hk => h k it ?_, fun k it hk => ?_⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk
  · have := h (a.length + k) it (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hk)
    rwa [← Nat.add_assoc] at this

theorem Im.Items.to {l : List Item} (h : M.Items j l) (k : Nat) {c : I} (hk : l[k]? = some (some c)) : At (M.X E gs rs out d) (j + k) c :=
  h k _ hk _ _ _ _ _

def Im.G (M : Im) (X : Ctx) : Glob := ⟨X, M.L, M.K⟩

theorem Im.Ok.G (h : M.Ok) {X : Ctx} (hg : M.Guards X.gs) : (M.G X).Ok :=
  ⟨h.L, h.K, by have := h.room; show M.K.top + 8 ≤ M.L.lo; omega, h.tick, hg.mem⟩

/-- Where the program may be killed, it may end with 2. -/
class May (R : Run → Prop) : Prop where
  two : ∀ rs out, R ⟨rs, out, .killed⟩ → R ⟨rs, out, .code 2⟩

class Im.Away (M : Im) (E : Ends) : Prop where
  out : ∀ p, E.hand p → p.pc ≠ M.pc M.D.back
  may : May E.run

instance {R : Run → Prop} [r : May R] : M.Away ⟨R, fun _ => False⟩ := ⟨fun _ h => h.elim, r⟩

theorem res_ok (hM : M.Items j [none]) {u : Cpu.Mem} {q' : Proc} {a : Cpu.Word} (h : Resumes ⟨{ s with pc := M.pc j }, gs, rs, out⟩ q' a u) :
    ∃ s', q' = ⟨{ s' with pc := M.pc (j + 1) }, gs, rs, out⟩ ∧ s'.mem = u ∧ V s' .rax = a.toNat ∧ ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r := by
  obtain ⟨_, ⟨rcx, r11, st, rfl⟩, rfl⟩ := h
  refine ⟨⟨fun r => if r = 0 then a else if r = 1 then rcx else if r = 11 then r11 else s.reg r, st, u, 0⟩, ?_, rfl, rfl, fun r h1 h2 h3 => by cases r <;> first | rfl | contradiction⟩
  rw [← show _ = M.pc (j + 1) from (hM 0 none rfl).2]; rfl

theorem Im.Items.call {l : List Item} (h : M.Items j l) (k : Nat) (hk : l[k]? = some none) : M.Items (j + k) [none] := fun i it hi => by
  cases i with
  | zero => exact h k it (hk.trans hi)
  | succ i => cases hi

theorem exit_ok {j c : Nat} (hc : M.Items j (exits c)) (h8 : c < 256) (hg : c = 0 → torn ∉ gs) (h : E.run ⟨rs, out, .code c⟩) (s : Cpu.State) : (M.X E gs rs out d).Sf j s := by
  refine s_mov (.inl rfl) (hc.to 0 rfl) (v := c) ⟨by omega, by omega⟩ (fun _ => ?_) (by show c < 2 ^ 32; omega)
  refine s_mov (.inl rfl) (hc.to 1 rfl) (v := 231) ⟨by decide, rfl⟩ (fun _ => ?_) (by decide)
  have e : c = (BitVec.ofNat 64 c).toNat % 256 := by rw [BitVec.toNat_ofNat]; omega
  refine Safe.exit (hc 2 none rfl).1 d rfl (cast (congrArg (fun k => E.run ⟨rs, out, .code k⟩) e) h) (fun h => hg (e.trans h)) fun v p' _ ha => ?_
  obtain ⟨_, rfl, -⟩ := res_ok (hc.call 2 rfl) ha
  exact s_trap (hc.to 3 rfl)

theorem Im.Ok.D (h : M.Ok) (E gs rs out d) [w : M.Away E] : M.D.Ok (M.G (M.X E gs rs out d)) :=
  ⟨rfl, h.code _ rfl rfl rfl, fun _ hh => w.out _ hh rfl, exit_ok h.quit (by decide) nofun (w.may.two _ _ d)⟩

variable [M.Away E]

theorem ofNat_nat {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := num h

structure Stand (M : Im) (A : Cpu.Mem → Prop) (m : Mem) (s : Cpu.State) : Prop where
  sp : V s .rsp = M.sp
  mem : Holds M.L m s.mem
  kn : ∀ a : Addr, M.Own a → a.toNat < M.K.top + 8 → (s.mem a).isSome
  far : A s.mem

def Im.Clear (M : Im) (A : Cpu.Mem → Prop) : Prop :=
  ∀ d d', (∀ a : Addr, M.K.top + 8 ≤ a.toNat → ¬ (M.L.lo ≤ a.toNat ∧ a.toNat < M.L.hi) → d' a = d a) → A d → A d'

variable {A : Cpu.Mem → Prop}

theorem Stand.put (h : Stand M A m s) {r : Gpr} {v : BitVec 64} {st : Cpu.Flags} (hr : r ≠ .rsp) : Stand M A m (put s r v st) := by
  refine ⟨?_, h.mem, h.kn, h.far⟩
  unfold V; rw [get_put, if_neg (Ne.symm hr)]; exact h.sp

theorem Stand.flags (h : Stand M A m s) {st : Cpu.Flags} : Stand M A m { s with flags := st } := ⟨h.sp, h.mem, h.kn, h.far⟩

theorem V_put {r r' : Gpr} {v : BitVec 64} {st : Cpu.Flags} : V (Ops.put s r v st) r' = if r' = r then v.toNat else V s r' := by
  unfold V; rw [get_put]; split <;> rfl

theorem reg_val (s : Cpu.State) (r : Gpr) : Opd.val 64 s (V s r) (.r r) := Nat.mod_eq_of_lt (s.get r).isLt

theorem reg_nat (s : Cpu.State) (r : Gpr) : BitVec.ofNat 64 (V s r) = s.get r := by rw [V, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem push_ok (hM : M.Ok) {ra : Cpu.Word} (hs : V s .rsp = M.sp) (hm : Holds M.L m s.mem)
    (hk : ∀ a : Addr, M.Own a → a.toNat < M.K.top + 8 → (s.mem a).isSome) :
    let s' := poke s.mem (s.get .rsp - 8) 8 ra.toNat
    (s.get .rsp - 8).toNat = M.K.top ∧
      Holds M.L m s' ∧ (∀ a : Addr, M.Own a → a.toNat < M.K.top + 8 → (s' a).isSome) ∧
      (∀ a : Addr, M.K.top + 8 ≤ a.toNat → s' a = s.mem a) ∧ Has s' (.ofNat 64 M.K.top) 8 ra.toNat := by
  have hs : (s.get .rsp).toNat = M.K.top + 8 := hs
  have h1 := hM.room; have h2 := hM.high; have h4 := hM.size
  have h3 := (hM.L.bound .nd 0 (by decide))
  have hq : (s.get .rsp - 8).toNat = M.K.top := by
    rw [BitVec.toNat_sub, hs]; show (2 ^ 64 - 8 + (M.K.top + 8)) % 2 ^ 64 = _; omega
  have hq' : s.get .rsp - 8 = BitVec.ofNat 64 M.K.top := by rw [← hq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨hq, fun c i hi => ?_, fun a x y => isSome_poke.trans (hk a x y), fun a x => poke_other (by omega) (by omega), ?_⟩
  · obtain ⟨b1, b2⟩ := hM.L.bound c i hi
    have : (BitVec.ofNat 64 (M.L.pl c i)).toNat = M.L.pl c i := num (by omega)
    exact Has.other (hm c i hi) (by omega) (by omega) (by omega)
  · rw [← hq']
    exact .poke (fun i hi => hk _ (.inl (by rw [toNat_plus] <;> omega)) (by rw [toNat_plus] <;> omega)) (by decide) ra.isLt

theorem quit_ok (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩) {j : Nat} (hc : M.Items j (exits 2)) (s : Cpu.State) :
    (M.X E gs rs out d).Sf j s := exit_ok hc (by decide) nofun (quit _ nofun) s

def Im.Over (M : Im) (A : Cpu.Mem → Prop) : Cpu.Mem → Prop := fun u => A u ∧ ∀ a : Addr, M.K.top ≤ a.toNat → a.toNat < M.K.top + 8 → (u a).isSome

theorem call_fn (hM : M.Ok) (hA : M.Clear A) (hg : M.Guards gs) (hs : Stand M A m s) {f : Fn} {F : FnI} (hF : M.D.fn f = some F)
    (hc : At (M.X E gs rs out d) i (.call F.entry)) (as : List Nat) (hl : as.length = F.n) (ha : ∀ p ∈ F.par, p.1 ≠ .rsp ∧ V s p.1 = as.getD p.2 0)
    (stop : ∀ m' s, Ev M.D.P (M.D.P f) m (R.args as) (.stop m') → Holds M.L m' s.mem → M.Over A s.mem → Kn (M.G (M.X E gs rs out d)) s.mem → (M.X E gs rs out d).Sf M.D.stop s)
    (k : ∀ m' l' s', Ev M.D.P (M.D.P f) m (R.args as) (.go m' l') → Stand M A m' s' → V s' F.res = l' 0 →
      (∀ r ∈ F.keep, r ≠ .rsp → V s' r = V s r) → (M.X E gs rs out d).Sf (i + 1) s') : (M.X E gs rs out d).Sf i s := by
  let X := M.X E gs rs out d
  obtain ⟨p2, p3, p4, p5, p6⟩ := push_ok hM (ra := X.pc (i + 1)) hs.sp hs.mem hs.kn
  refine s_call hc fun _ st => ?_
  have hsp : V (put { s with mem := poke s.mem (s.get .rsp - 8) 8 (X.pc (i + 1)).toNat } .rsp (s.get .rsp - 8) st) .rsp = M.K.top := by
    rw [V_put, ite_eq_left rfl]; exact p2
  refine contract_ok (hM.G hg) (hM.D ..) hM.checked ⟨M.K.top, _, _, X.pc (i + 1), 2 ^ 64⟩ f F hF m as _ ⟨hM.size, Nat.le_refl _, p6⟩ hsp rfl rfl p3
    (fun a x y => p4 a x (show _ < M.K.top + 8 by have : a.toNat < M.K.top := y; omega)) (fun v hv => Nat.le_of_lt hv.1) hl (fun q hq => ?_) (fun m' l' s' hev he hres hsp' hkeep _ => ?_) fun m' s' hv he => stop m' s' hv he.mem ⟨hA _ _ (fun a x y => (he.out a (by show M.K.top ≤ a.toNat; omega) y).trans (p5 a x)) hs.far, fun a x y => by have := hM.room; rw [he.out a x (by show ¬ (M.L.lo ≤ _ ∧ _); omega)]; exact p4 a (.inl (Nat.le_trans hM.size x)) y⟩ he.kn
  · rw [V_put, ite_eq_right (ha q hq).1]; exact (ha q hq).2
  · refine k m' l' s' hev ⟨hsp', he.mem, fun a x y => ?_, ?_⟩ hres fun r hr hr' => ?_
    · by_cases h : a.toNat < M.K.top
      · exact he.kn a x h
      · have := hM.room
        rw [he.out a (Nat.not_lt.mp h) (by show ¬ (M.L.lo ≤ _ ∧ _); omega)]; exact p4 a x y
    · exact hA _ _ (fun a x y => (he.out a (by show M.K.top ≤ a.toNat; omega) y).trans (p5 a x)) hs.far
    · unfold V; rw [hkeep r hr]
      show V (put _ _ _ _) r = _
      rw [V_put, ite_eq_right hr']; rfl

/-- Memories that calls of `ops` lead to. After a call that refused, `again` puts the tables in order. -/
inductive Reach (P : Fn → Stmt) (ops : List Fn) (m : Mem) : Mem → Prop
  | refl : Reach P ops m m
  | call {m₁ m₂ l} (f : Fn) (as : List Nat) (n : Nat) : Reach P ops m m₁ → f ∈ ops →
      (P f).exec P n m₁ (R.args as) = .go m₂ l → Reach P ops m m₂
  | again {m₁ m₂ m₃ l} (f : Fn) (as : List Nat) : Reach P ops m m₁ → f ∈ ops → Ev P (P f) m₁ (R.args as) (.stop m₂) →
      Ev P (P .again) m₂ (R.args []) (.go m₃ l) → Reach P ops m m₃
  | own {m₁ m₂} : Reach P ops m m₁ → (∀ c, c ∉ R.scratch → m₂ c = m₁ c) → Reach P ops m m₂

def Halts (P : Fn → Stmt) (ops : List Fn) (m m₂ : Mem) : Prop := ∃ m₁, ∃ f ∈ ops, ∃ as, Reach P ops m m₁ ∧ Ev P (P f) m₁ (R.args as) (.stop m₂)

theorem Reach.trans {P : Fn → Stmt} {ops : List Fn} {m₁ m₂ m₃ : Mem} (h1 : Reach P ops m₁ m₂) (h2 : Reach P ops m₂ m₃) : Reach P ops m₁ m₃ := by
  induction h2 with
  | refl => exact h1
  | call f as n _ hf he ih => exact .call f as n ih hf he
  | again f as _ hf hv he ih => exact .again f as ih hf hv he
  | own _ e ih => exact .own ih e

/-- A text that writes to scratch cells and calls `ops` only: it goes on from what these lead to, or one of them refused. -/
theorem acts_ok {P : Fn → Stmt} {own : Fn → Bool} {ops : List Fn} (h : ∀ f, own f = true → (P f).acts own ops.contains R.scratch false = true)
    {f : Fn} (hf : own f = true) {m : Mem} {as : List Nat} :
    (∀ {m' l}, Ev P (P f) m (R.args as) (.go m' l) → Reach P ops m m') ∧ ∀ {m'}, Ev P (P f) m (R.args as) (.stop m') → Halts P ops m m' := by
  have go (n : Nat) : R.wp P (Halts P ops m) n (P f) (fun m' _ => Reach P ops m m') m (R.args as) := by
    refine R.wp_acts (J := Reach P ops m) h (fun i v hc j => .own j fun c hn => ?_) (fun g hg n m₁ as j => ?_) nofun (h f hf) .refl
    · funext k
      have ne : c ≠ _ := fun e => hn (e ▸ hc)
      simp only [R.wr, ne, false_and, if_false]
    · have hg : g ∈ ops := by simpa using hg
      unfold R.wp
      split
      · next e => exact .call g as n j hg e
      · next e => exact ⟨m₁, g, hg, as, j, nofun, n, e⟩
      · trivial
  exact ⟨fun ⟨_, n, e⟩ => by have := go n; unfold R.wp at this; rwa [e] at this, fun ⟨_, n, e⟩ => by have := go n; unfold R.wp at this; rwa [e] at this⟩

theorem safe_then {img : Bytes} {e : Elf} {R : Run → Prop} {H H' : Proc → Prop} {p : Proc} (h : Safe img e ⟨R, H⟩ p)
    (k : ∀ q, R q.killed → H q → Safe img e ⟨R, H'⟩ q) : Safe img e ⟨R, H'⟩ p :=
  h _ fun q hk h => h.elim (k q hk) fun h => .mk hk (.inr h)

theorem leave_ok (hM : M.Ok) (hc : At (M.X E gs rs out d) i (.big .rsp M.sp)) {m' : Mem} (hm : Holds M.L m' s.mem)
    (far : M.Over A s.mem) (kn : ∀ a : Addr, M.Own a → a.toNat < M.K.top → (s.mem a).isSome)
    (k : ∀ s', Stand M A m' s' → (M.X E gs rs out d).Sf (i + 1) s') : (M.X E gs rs out d).Sf i s := by
  refine s_big hc fun st => ?_
  refine k _ ⟨?_, hm, fun a x y => ?_, far.1⟩
  · rw [V_put, ite_eq_left rfl]
    have := hM.high; have := hM.room
    have := hM.L.bound .nd 0 (by decide)
    exact ofNat_nat (by show M.K.top + 8 < _; omega)
  · by_cases h : a.toNat < M.K.top
    · exact kn a x h
    · exact far.2 a (Nat.not_lt.mp h) y

def fill (m : Mem) (p : Nat) (bs : Bytes) : Mem := fun c j => if c = .tx ∧ p ≤ j ∧ j < p + bs.length then (bs[j - p]?.getD 0).toNat else m c j

theorem fill_other {c : Col} {p : Nat} {bs : Bytes} (h : c ≠ .tx) (i : Nat) : fill m p bs c i = m c i := by simp [fill, h]

theorem cells_tx : cells .tx = 2 ^ 32 + 8 := rfl

theorem Holds.rd {L : Lay} {u : Cpu.Mem} (h : Holds L m u) {c : Col} {i : Nat} (hi : i < 2 ^ 32) : Has u (.ofNat 64 (L.pl c i)) (wd c / 8) (R.rd m c i) := by
  have := h c i (Nat.lt_of_lt_of_le hi (cells_ge c).1)
  rwa [R.rd, Nat.mod_eq_of_lt hi]

theorem has_byte {u : Cpu.Mem} {a : Addr} {b : UInt8} : Has u a 1 b.toNat ↔ u a = some b := by
  have e : byteOf b.toNat 0 = b := UInt8.toNat_inj.mp (by simp [byteOf])
  refine ⟨fun h => ?_, fun h => ⟨b.toNat_lt, fun i hi => ?_⟩⟩
  · have := h.2 0 (by decide); rwa [plus_zero, e] at this
  · obtain rfl : i = 0 := by omega
    rw [plus_zero, h, e]

theorem fill_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) {u : Cpu.Mem} (h : Holds M.L m u) {p : Nat} {bs : Bytes} (hp : p + bs.length ≤ 2 ^ 32) :
    Holds M.L (fill m p bs) (Cpu.fill u (.ofNat 64 (M.L.pl .tx p)) bs) := by
  have hh := hM.high
  have ct := cells_tx
  intro c i hi
  have hb := hM.L.bound c i hi
  have na : (BitVec.ofNat 64 (M.L.pl c i)).toNat = M.L.pl c i := num (by omega)
  have pt : ∀ q, M.L.pl .tx q = M.L.base .tx + q := fun q => by rw [Lay.pl, h1, Nat.one_mul]
  by_cases h0 : bs = []
  · subst h0
    have : fill m p [] = m := by funext c j; simp only [fill, List.length_nil]; rw [ite_eq_right (by omega)]
    rw [this]
    exact (h c i hi).congr fun k hk => if_neg (Nat.not_lt_zero _)
  have hpos := List.length_pos_iff.mpr h0
  have hbp := hM.L.bound .tx p (by omega)
  have np : (BitVec.ofNat 64 (M.L.pl .tx p)).toNat = M.L.pl .tx p := num (by omega)
  by_cases hin : c = .tx ∧ p ≤ i ∧ i < p + bs.length
  · obtain ⟨rfl, h2, h3⟩ := hin
    have e : fill m p bs .tx i % Col.size .tx = (bs[i - p]?.getD 0).toNat := by
      simp only [fill]
      rw [ite_eq_left ⟨trivial, h2, h3⟩]
      exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)
    rw [e]
    refine has_byte.mpr ?_
    have : (BitVec.ofNat 64 (M.L.pl .tx i) - BitVec.ofNat 64 (M.L.pl .tx p)).toNat = i - p := by
      rw [BitVec.toNat_sub, na, np]; rw [pt, pt] at *; omega
    unfold Cpu.fill; rw [this, if_pos (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  · have e : fill m p bs c i % c.size = m c i % c.size := by
      simp only [fill]; rw [ite_eq_right hin]
    rw [e]
    refine (h c i hi).congr fun k hk => ?_
    have nk := toNat_plus (a := BitVec.ofNat 64 (M.L.pl c i)) (i := k) (by omega)
    refine if_neg fun hl => ?_
    rw [BitVec.toNat_sub, nk, na, np] at hl
    have hq : M.L.pl .tx p ≤ M.L.pl c i + k ∧ M.L.pl c i + k < M.L.pl .tx p + bs.length := by omega
    have hw : wd .tx / 8 = 1 := rfl
    obtain ⟨q, hq1, hq2⟩ : ∃ q, q < bs.length ∧ M.L.pl c i + k = M.L.pl .tx (p + q) :=
      ⟨M.L.pl c i + k - M.L.pl .tx p, by omega, by rw [pt (p + _), ← Nat.add_assoc, ← pt p]; omega⟩
    obtain ⟨rfl, e2⟩ := hM.L.apart c i .tx _ hi (show p + q < cells .tx by omega) (by omega) (by omega)
    exact hin ⟨rfl, by omega, by omega⟩

def Beside (L : Lay) (s s' : Cpu.State) : Prop := ∀ a : Addr, ¬ (L.lo ≤ a.toNat ∧ a.toNat < L.hi) → s'.mem a = s.mem a

theorem Stand.beside (hM : M.Ok) (hA : M.Clear A) (h : Stand M A m s) {m' : Mem} {s' : Cpu.State} (hm : Holds M.L m' s'.mem)
    (hb : Beside M.L s s') (hs : V s' .rsp = V s .rsp) : Stand M A m' s' :=
  ⟨hs.trans h.sp, hm, fun a x y => by rw [hb a (by have := hM.room; have := hM.size; have := hM.L.bound .nd 0 (by decide); omega)]; exact h.kn a x y, hA _ _ (fun a _ y => hb a y) h.far⟩

/-- The bytes that a call may write behind `rsi` are cells of `tx`. -/
theorem text_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hs : Holds M.L m s.mem) {p w : Nat} (hp : p + w ≤ 2 ^ 32) (r4 : V s .rdx = w) (r5 : V s .rsi = M.L.pl .tx p) :
    Cpu.Writable M.e s.mem (s.get .rsi) (s.get .rdx).toNat ∧ ∀ bs : Bytes, bs.length ≤ w →
      Holds M.L (fill m p bs) (Cpu.fill s.mem (s.get .rsi) bs) ∧ Beside M.L s { s with mem := Cpu.fill s.mem (s.get .rsi) bs } := by
  have ct := cells_tx
  have hh := hM.high; have hro := hM.room; have hsz := hM.size; have htx := hM.text
  have hb : ∀ q < w, M.L.lo ≤ M.L.pl .tx p + q ∧ M.L.pl .tx p + q + 1 ≤ M.L.hi := fun q hq => by
    have := hM.L.bound .tx (p + q) (by omega)
    rwa [show M.L.pl .tx (p + q) = M.L.pl .tx p + q by simp only [Lay.pl, h1, Nat.one_mul, Nat.add_assoc]] at this
  have ea : s.get .rsi = .ofNat 64 (M.L.pl .tx p) := by rw [← r5, reg_nat]
  have byt : ∀ q < w, ((s.get .rsi).plus q).toNat = M.L.pl .tx p + q := fun q hq => by
    have := hb q hq
    have r5 : (s.get .rsi).toNat = _ := r5
    rw [toNat_plus (by omega), r5]
  rw [show (s.get .rdx).toNat = w from r4]
  refine ⟨⟨fun q hq => ?_, fun q hq ⟨j, hj, h⟩ => ?_⟩, fun bs hl => ⟨by rw [ea]; exact fill_ok hM h1 hs (by omega), fun a ha => if_neg fun h => ?_⟩⟩
  · have h := (hs.rd (c := .tx) (i := p + q) (by omega)).known 0 (by decide)
    rwa [plus_zero, show M.L.pl .tx (p + q) = M.L.pl .tx p + q by simp only [Lay.pl, h1, Nat.one_mul, Nat.add_assoc], BitVec.ofNat_add, ← ea] at h
  · have h := congrArg BitVec.toNat h
    obtain ⟨l1, l2⟩ := X86.Elf.length hM.elf
    have hj : j < M.e.size := hj
    have h3 := hb q hq
    have h2 : (M.e.text.start.plus j).toNat = M.e.base.toNat + j := toNat_plus (a := M.e.base) (by omega)
    rw [byt q hq, h2] at h
    omega
  · have h2 := byt _ (Nat.lt_of_lt_of_le h hl)
    have h3 := hb _ (Nat.lt_of_lt_of_le h hl)
    rw [plus_sub] at h2
    omega

/-- The bytes that a call may write behind `rsi` are cells of the column `c`; which numbers they are then is not said. -/
theorem cells_ok (hM : M.Ok) {c : Col} (h1 : M.L.step c = wd c / 8) (hs : Holds M.L m s.mem) {p w : Nat} (hp : p * (wd c / 8) + w ≤ 2 ^ 32 * (wd c / 8)) (r4 : V s .rdx = w) (r5 : V s .rsi = M.L.pl c p) :
    Cpu.Writable M.e s.mem (s.get .rsi) (s.get .rdx).toNat ∧ ∀ bs : Bytes, bs.length = w →
      ∃ m', Holds M.L m' (Cpu.fill s.mem (s.get .rsi) bs) ∧ (∀ c', c' ≠ c → m' c' = m c') ∧ Beside M.L s { s with mem := Cpu.fill s.mem (s.get .rsi) bs } := by
  have n0 : 0 < wd c / 8 := by cases c <;> decide
  have hh := hM.high; have hro := hM.room; have hsz := hM.size; have htx := hM.text
  have ge := (cells_ge c).1
  generalize hn : wd c / 8 = n at *
  have pt : ∀ q, M.L.pl c q = M.L.base c + n * q := fun q => by rw [Lay.pl, h1]
  have at_ : ∀ q < w, ∃ i k, i < 2 ^ 32 ∧ k < n ∧ M.L.pl c p + q = M.L.pl c i + k ∧ M.L.lo ≤ M.L.pl c i ∧ M.L.pl c i + n ≤ M.L.hi := fun q hq => by
    have hk := Nat.mod_lt q n0
    have e := Nat.div_add_mod q n
    have hi : p + q / n < 2 ^ 32 := by
      refine Nat.lt_of_mul_lt_mul_right (a := n) ?_
      rw [Nat.add_mul, Nat.mul_comm (q / n)]; omega
    have b := hM.L.bound c (p + q / n) (Nat.lt_of_lt_of_le hi ge)
    rw [hn] at b
    exact ⟨p + q / n, q % n, hi, hk, by rw [pt, pt, Nat.mul_add]; omega, b⟩
  have byt : ∀ q < w, ((s.get .rsi).plus q).toNat = M.L.pl c p + q := fun q hq => by
    obtain ⟨i, k, _, _, _, _, _⟩ := at_ q hq
    have r5 : (s.get .rsi).toNat = _ := r5
    rw [toNat_plus (by omega), r5]
  rw [show (s.get .rdx).toNat = w from r4]
  have ins : ∀ {b : Addr} {bs : Bytes}, bs.length = w → (b - s.get .rsi).toNat < bs.length → ∃ q < w, b.toNat = M.L.pl c p + q := fun {b bs} hl h => by
    refine ⟨_, hl ▸ h, ?_⟩
    rw [← byt _ (hl ▸ h)]; exact congrArg BitVec.toNat (by unfold BitVec.plus; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel])
  refine ⟨⟨fun q hq => ?_, fun q hq ⟨j, hj, h⟩ => ?_⟩, fun bs hl => ?_⟩
  · obtain ⟨i, k, hi, hk, e, l, h⟩ := at_ q hq
    have := (hs.rd (c := c) (i := i) hi).known k (by rw [hn]; exact hk)
    have na : (BitVec.ofNat 64 (M.L.pl c i)).toNat = M.L.pl c i := num (by omega)
    rwa [show (BitVec.ofNat 64 (M.L.pl c i)).plus k = (s.get .rsi).plus q from BitVec.eq_of_toNat_eq (by rw [byt q hq, toNat_plus (by omega), na, e])] at this
  · have h := congrArg BitVec.toNat h
    obtain ⟨l1, l2⟩ := X86.Elf.length hM.elf
    have hj : j < M.e.size := hj
    obtain ⟨i, k, _, _, _, _, _⟩ := at_ q hq
    have h2 : (M.e.text.start.plus j).toNat = M.e.base.toNat + j := toNat_plus (a := M.e.base) (by omega)
    rw [byt q hq, h2] at h
    omega
  · have some_ : ∀ b, (s.mem b).isSome → (Cpu.fill s.mem (s.get .rsi) bs b).isSome := fun b h => by
      unfold Cpu.fill; split
      · next h => rw [List.getElem?_eq_getElem h]; rfl
      · exact h
    have val : ∀ i, i < cells c → ∃ v, Has (Cpu.fill s.mem (s.get .rsi) bs) (.ofNat 64 (M.L.pl c i)) n v := fun i hi =>
      Known.has fun k hk => some_ _ ((hs c i hi).known k (by rw [hn]; exact hk))
    refine ⟨fun c' i => if h : c' = c ∧ i < cells c then (val i h.2).choose else m c' i, fun c' i hi => ?_, fun c' h => funext fun i => dif_neg fun h' => h h'.1, fun a ha => if_neg fun h => ?_⟩
    · show Has _ _ _ ((if h : c' = c ∧ i < cells c then (val i h.2).choose else m c' i) % _)
      by_cases e : c' = c
      · subst e
        have := (val i hi).choose_spec
        rw [dif_pos ⟨rfl, hi⟩, h256, hn, Nat.mod_eq_of_lt this.1]; exact this
      · rw [dif_neg fun h => e h.1]
        refine (hs c' i hi).congr fun k hk => if_neg fun h => ?_
        obtain ⟨q, hq, h⟩ := ins hl h
        obtain ⟨i', k', hi', hk', e', l, h'⟩ := at_ q hq
        have b := hM.L.bound c' i hi
        have na : (BitVec.ofNat 64 (M.L.pl c' i)).toNat = M.L.pl c' i := num (by omega)
        rw [toNat_plus (by omega), na] at h
        exact e (hM.L.apart c' i c i' hi (Nat.lt_of_lt_of_le hi' ge) (by omega) (by omega)).1
    · obtain ⟨q, hq, h⟩ := ins hl h
      obtain ⟨i, k, _, _, _, _, _⟩ := at_ q hq
      omega

theorem read_ok (hM : M.Ok) (h1 : M.L.step .tx = 1) (hs : Holds M.L m s.mem) (hc : M.Items i [none])
    (quit : ∀ rs x, x ≠ .code 0 → E.run ⟨rs, out, x⟩) {o p w : Nat} (hp : p + w ≤ 2 ^ 32)
    (r1 : V s .rax = 17) (r2 : V s .rdi = 0) (r3 : V s .r10 = o) (r4 : V s .rdx = w) (r5 : V s .rsi = M.L.pl .tx p)
    (good : ∀ got rest s', got.length + rest.length ≤ w → Holds M.L (fill m p (got ++ rest)) s'.mem → Beside M.L s s' → V s' .rax = got.length →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) →
      (M.X E gs (rs ++ [⟨o, w, got⟩]) out (quit _ _ nofun)).Sf (i + 1) s')
    (bad : ∀ bs s', bs.length ≤ w → Holds M.L (fill m p bs) s'.mem → Beside M.L s s' → 2 ^ 64 - 4095 ≤ V s' .rax → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) →
      (M.X E gs rs out d).Sf (i + 1) s') : (M.X E gs rs out d).Sf i s := by
  obtain ⟨wr, wh⟩ := text_ok hM h1 hs hp r4 r5
  have e4 : (s.get .rdx).toNat = w := r4
  refine Safe.pread (hc 0 none rfl).1 d r1 (BitVec.eq_of_toNat_eq r2) wr
    (fun h => nomatch (h _ _ (quit [] .killed nofun) (quit [⟨0, 0, []⟩] .killed nofun)).1) (fun got rest _ hl h => ?_) fun bs a _ hl he h => ?_
  · have hl : got.length + rest.length ≤ w := hl.trans (Nat.le_of_eq r4)
    obtain ⟨w1, w2⟩ := wh (got ++ rest) (by rw [List.length_append]; exact hl)
    obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok hc h
    have e : ReadEv.mk (s.get .r10).toNat (s.get .rdx).toNat got = ⟨o, w, got⟩ := by rw [show (s.get .r10).toNat = o from r3, e4]
    show Safe _ _ _ ⟨_, _, rs ++ [ReadEv.mk (s.get .r10).toNat (s.get .rdx).toNat got], _⟩
    rw [e]
    exact good got rest _ hl (b1 ▸ w1) (fun a ha => (congrFun b1 a).trans (w2 a ha)) (b2.trans (ofNat_nat (by omega))) b3
  · have hl : bs.length ≤ w := hl.trans (Nat.le_of_eq r4)
    obtain ⟨w1, w2⟩ := wh bs hl
    obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok hc h
    exact bad bs _ hl (b1 ▸ w1) (fun a ha => (congrFun b1 a).trans (w2 a ha)) (b2 ▸ he) b3

def mapCall (stop : Nat) : List Item := [none, some (.cmp 64 (.r .rax) (.r .rdi)), some (.jcc .ne stop)]

def mapped (gs : List Range) (u : Cpu.Mem) (a w : Nat) : (guard : Bool) → List Range × Cpu.Mem
  | true => (⟨.ofNat 64 a, w⟩ :: gs, u)
  | false => (gs, Cpu.fill u (.ofNat 64 a) (List.replicate w 0))

theorem map_ok (hM : M.Ok) (hc : M.Items i (mapCall M.quit)) (quit : ∀ x, x ≠ .code 0 → E.run ⟨rs, out, x⟩)
    {a w : Nat} {guard : Bool} (hw : 0 < w) (hw' : w % 4096 = 0) (ha : a + w ≤ 2 ^ 47)
    (r1 : V s .rax = 9) (r2 : V s .rdi = a) (r3 : V s .rsi = w) (r4 : V s .rdx = if guard then 0 else 3)
    (r5 : V s .r10 = 0x124022) (r6 : V s .r8 = 0xffffffffffffffff) (r7 : V s .r9 = 0)
    (k : ∀ s', (∀ j < w, s.mem ((BitVec.ofNat 64 a).plus j) = none) →
      s'.mem = (mapped gs s.mem a w guard).2 → (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → V s' r = V s r) →
      (M.X E (mapped gs s.mem a w guard).1 rs out d).Sf (i + 3) s') : (M.X E gs rs out d).Sf i s := by
  have test : ∀ (gs' : List Range) (v : BitVec 64) (s' : Cpu.State), V s' .rax = v.toNat → V s' .rdi = a →
      (v.toNat = a → ∀ st, (M.X E gs' rs out d).Sf (i + 3) { s' with flags := st }) → (M.X E gs' rs out d).Sf (i + 1) s' := by
    intro gs' v s' h1 h2 h3
    refine s_cmp (.inr rfl) (hc.to 1 rfl) (a := .r .rax) (u := V s' .rax) (Nat.mod_eq_of_lt (s'.get .rax).isLt) nofun
      (b := .r .rdi) (v := V s' .rdi) (Nat.mod_eq_of_lt (s'.get .rdi).isLt) (s'.get .rax).isLt (s'.get .rdi).isLt fun st hz _ => ?_
    refine s_jcc (hc.to 2 rfl) (fun _ => quit_ok quit hM.quit _) fun h => h3 ?_ st
    have h : (!st.zf) = false := h
    rw [hz, h1, h2] at h
    simpa using h
  have e3 : (s.get .rsi).toNat = w := r3
  have e4 : (s.get .rdx).toNat = if guard then 0 else 3 := r4
  have len : (Cpu.State.rsi { s with pc := (M.X E gs rs out d).pc i }).toNat = w := r3
  refine Safe.mmap (hc 0 none rfl).1 d r1 ⟨BitVec.eq_of_toNat_eq r5, BitVec.eq_of_toNat_eq r6, BitVec.eq_of_toNat_eq r7, e3.symm ▸ hw, e3.symm ▸ hw', by
      show (s.get .rdi).toNat + (s.get .rsi).toNat ≤ _; rw [show (s.get .rdi).toNat = a from r2, e3]; exact ha, by
    cases guard
    · exact .inr (BitVec.eq_of_toNat_eq e4)
    · exact .inl (BitVec.eq_of_toNat_eq e4)⟩ (fun v _ he h => ?_) fun v _ free h => ?_
  · obtain ⟨s', rfl, -, b2, b3⟩ := res_ok (hc.call 0 rfl) h
    refine test _ v _ b2 ((b3 .rdi nofun nofun nofun).trans r2) fun hv => ?_
    unfold isError at he; omega
  · dsimp only at h free
    rw [len] at h free
    cases guard with
    | true =>
      rw [if_pos (BitVec.eq_of_toNat_eq e4)] at h
      obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok (hc.call 0 rfl) h
      refine (?_ : (M.X E (⟨v, w⟩ :: gs) rs out d).Sf (i + 1) s')
      refine test _ v _ b2 ((b3 .rdi nofun nofun nofun).trans r2) fun hv st' => ?_
      obtain rfl : v = .ofNat 64 a := by rw [← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact k _ free b1 b3
    | false =>
      rw [if_neg (show ¬ Cpu.State.rdx { s with pc := (M.X E gs rs out d).pc i } = 0 from fun h => by rw [show s.get .rdx = 0 from h] at e4; exact absurd e4 (by decide))] at h
      obtain ⟨s', rfl, b1, b2, b3⟩ := res_ok (hc.call 0 rfl) h
      refine test _ v _ b2 ((b3 .rdi nofun nofun nofun).trans r2) fun hv st' => ?_
      obtain rfl : v = .ofNat 64 a := by rw [← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact k _ free b1 b3

end Soulgem.C
