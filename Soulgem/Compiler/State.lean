import Soulgem.Compiler.Ins
import Soulgem.Compiler.Ev
import Soulgem.Compiler.Quick

namespace Soulgem.C

open X86 X86.Ops
open R (Exp Col Mem Loc rd wr)

deriving instance DecidableEq for R.Cnd

/-- Cell `i` of column `c` is at `base c + step c * i`, all in `[lo, hi)`. -/
structure Lay where
  base : Col → Nat
  step : Col → Nat
  lo : Nat
  hi : Nat

/-- Cells in memory. The text is followed by 8 more bytes, which no store changes. -/
def cells (c : Col) : Nat := if c = .tx then 2 ^ 32 + 8 else 2 ^ 32

theorem cells_ge (c : Col) : 2 ^ 32 ≤ cells c ∧ cells c ≤ 2 ^ 32 + 8 := by unfold cells; split <;> decide

def wd (c : Col) : Width := if c.size = 2 ^ 64 then .W64 else if c.size = 2 ^ 8 then .W8 else .W32
def Lay.pl (L : Lay) (c : Col) (i : Nat) : Nat := L.base c + L.step c * i

theorem size_wd (c : Col) : c.size = 2 ^ (wd c).bits ∧ (wd c ≠ .W8 → Big (wd c)) := by
  cases c <;> first | exact ⟨rfl, fun _ => .inl rfl⟩ | exact ⟨rfl, fun _ => .inr rfl⟩ | exact ⟨rfl, fun h => absurd rfl h⟩

theorem fit_wd (c : Col) : Fit (wd c) := by cases c <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

structure Lay.Ok (L : Lay) : Prop where
  bound : ∀ c i, i < cells c → L.lo ≤ L.pl c i ∧ L.pl c i + (wd c).bytes ≤ L.hi
  apart : ∀ c i c' i', i < cells c → i' < cells c' → L.pl c i < L.pl c' i' + (wd c').bytes →
    L.pl c' i' < L.pl c i + (wd c).bytes → c = c' ∧ i = i'
  hi : L.hi ≤ 2 ^ 47

def Holds (L : Lay) (m : Mem) (d : DataMem) : Prop :=
  ∀ c i, i < cells c → Has d (.ofNat 64 (L.pl c i)) (wd c).bytes (m c i % c.size)

theorem Has.congr {d d' : DataMem} {a : Addr} {w v : Nat} (h : Has d a w v) (e : ∀ k < w, d'[a.plus k]? = d[a.plus k]?) :
    Has d' a w v := by
  refine (Mem.loadInt_congr fun k hk => ?_).trans h
  simp only [Std.ExtHashMap.get?_eq_getElem?]; exact e k hk

theorem Has.stored {w : Width} (d : DataMem) (a : Addr) (v : BitVec w.bits) : Has (d.storeInt a w.bytes v.toInt) a w.bytes v.toNat := by
  unfold Has
  rw [Mem.loadInt_storeInt _ _ _ _ (by cases w <;> decide), ofBytes_toBytes]
  congr 1
  have := BitVec.toInt_eq_toNat_cond v
  have := v.isLt
  unfold Int.take
  cases w <;> simp only [Width.bits, Width.bytes] at * <;> split at * <;> omega

theorem stored_other {d : DataMem} {a b : Addr} {w : Nat} {x : Int} (ha : a.toNat + w < 2 ^ 64)
    (h : b.toNat < a.toNat ∨ a.toNat + w ≤ b.toNat) : (d.storeInt a w x)[b]? = d[b]? := by
  have := Mem.get?_storeInt_of_ne d a b w x (by
    rintro j hj rfl
    have := toNat_plus (a := a) (i := j) (by omega)
    simp only [BitVec.plus] at this; omega)
  simpa [Std.ExtHashMap.get?_eq_getElem?] using this

theorem Has.other {d : DataMem} {a b : Addr} {w w' v : Nat} {x : Int} (h : Has d b w' v) (ha : a.toNat + w < 2 ^ 64)
    (hb : b.toNat + w' < 2 ^ 64) (hd : b.toNat + w' ≤ a.toNat ∨ a.toNat + w ≤ b.toNat) : Has (d.storeInt a w x) b w' v :=
  h.congr fun k hk => stored_other ha (by rw [toNat_plus (by omega)]; omega)

theorem num {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem len_some {α : Type} : ∀ {l : List (Option α)} {r : List α}, l.mapM id = some r → r.length = l.length := by
  intro l
  induction l with
  | nil => intro r h; cases h; rfl
  | cons a l ih =>
    intro r h
    rw [List.mapM_cons] at h
    simp only [id, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, hy, h⟩ := h
    cases h
    rw [List.length_cons, List.length_cons, ih hy]

theorem Has.join {d : DataMem} {a : Addr} {k x y : Nat} (h : Has d a k x) (h' : Has d (a + .ofNat 64 k) 1 y) :
    Has d a (k + 1) (x + y * 256 ^ k) := by
  unfold Has at *
  rw [Mem.loadInt_one] at h'
  obtain ⟨b, hb, h'⟩ := Option.map_eq_some_iff.mp h'
  obtain ⟨bs, h1, h⟩ := Option.map_eq_some_iff.mp h
  have hl : bs.length = k := by
    have := len_some h1; simpa using this
  have : Mem.loadBytes d a (k + 1) = some (bs ++ [b]) := by
    unfold Mem.loadBytes List.everySome at *
    rw [List.range_succ, List.map_append, List.mapM_append, h1]
    simp only [List.map_cons, List.map_nil, hb]
    rfl
  unfold Mem.loadInt
  rw [this, Option.map_some, Int.ofBytes_append, h, hl]
  simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, h']
  rw [show (0 : Int) * 256 + (y : Int) = y by omega, Int.mul_comm]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; rfl

theorem Has.split {d : DataMem} {a : Addr} {k j v : Nat} (h : Has d a (k + j) v) :
    Has d a k (v % 256 ^ k) ∧ Has d (a + .ofNat 64 k) j (v / 256 ^ k) := by
  unfold Has at *
  obtain ⟨bs, h1, h⟩ := Option.map_eq_some_iff.mp h
  unfold Mem.loadBytes List.everySome at h1
  rw [List.range_add, List.map_append, List.mapM_append] at h1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
  obtain ⟨x, hx, y, hy, rfl⟩ := h1
  have hl : x.length = k := by have := len_some hx; simpa using this
  rw [Int.ofBytes_append, hl] at h
  have a1 := Int.ofBytes_ge_zero x
  have a2 := Int.ofBytes_lt x
  have b1 := Int.ofBytes_ge_zero y
  rw [hl] at a2
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le a1
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le b1
  rw [hp] at h a2; rw [hq] at h
  have h : p + 256 ^ k * q = v := Int.ofNat.inj (by simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; exact h)
  have a2 : p < 256 ^ k := Int.ofNat_lt.mp (by rw [Int.natCast_pow]; exact a2)
  subst h
  unfold Mem.loadInt Mem.loadBytes List.everySome
  refine ⟨?_, ?_⟩
  · rw [hx, Option.map_some, hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a2]
  · rw [show ((List.range j).map fun i => d.get? (a + .ofNat 64 k + .ofNat _ i)) = ((List.range j).map (k + ·)).map fun i => d.get? (a + .ofNat _ i) by
      rw [List.map_map]; refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc]]
    rw [hy, Option.map_some, hq, Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le p) a2), Nat.div_eq_of_lt a2, Nat.zero_add]

theorem Holds.word {L : Lay} {m : Mem} {d : DataMem} (h : Holds L m d) (h1 : L.step .tx = 1) (p : Nat) :
    ∀ k, k ≤ 8 → Has d (.ofNat 64 (L.pl .tx (p % 2 ^ 32))) k (R.word m p k)
  | 0, _ => rfl
  | k + 1, hk => by
    refine (Holds.word h h1 p k (by omega)).join ?_
    have := h .tx (p % 2 ^ 32 + k) (by show _ < 2 ^ 32 + 8; omega)
    rw [← BitVec.ofNat_add, show L.pl .tx (p % 2 ^ 32) + k = L.pl .tx (p % 2 ^ 32 + k) by unfold Lay.pl; rw [h1]; omega]
    exact this

inductive Pl
  | r (a : Reg64)
  | s (k : Nat)
  | n (n : Nat)

inductive Val
  | e (v : Nat) (e : Exp)
  | sc (j v : Nat) (e : Exp)
  | old (r : Reg64)

inductive Fact
  | at (p : Pl) (x : Val)
  | lt (j v : Nat) (e : Exp)
  | nz (v : Nat) (e : Exp)

def eqP (a b : Pl) : Bool :=
  Pl.casesOn a (fun x => Pl.casesOn b (fun y => Nat.beq x.ctorIdx y.ctorIdx) (fun _ => false) (fun _ => false))
    (fun x => Pl.casesOn b (fun _ => false) (Nat.beq x) (fun _ => false)) (fun x => Pl.casesOn b (fun _ => false) (fun _ => false) (Nat.beq x))
def eqV (a b : Val) : Bool :=
  Val.casesOn a (fun v e => Val.casesOn b (fun v' e' => Nat.beq v v' && eqE e e') (fun _ _ _ => false) (fun _ => false))
    (fun j v e => Val.casesOn b (fun _ _ => false) (fun j' v' e' => Nat.beq j j' && (Nat.beq v v' && eqE e e')) (fun _ => false))
    (fun x => Val.casesOn b (fun _ _ => false) (fun _ _ _ => false) (fun y => Nat.beq x.ctorIdx y.ctorIdx))
def eqF (a b : Fact) : Bool :=
  Fact.casesOn a (fun p x => Fact.casesOn b (fun q y => eqP p q && eqV x y) (fun _ _ _ => false) (fun _ _ => false))
    (fun j v e => Fact.casesOn b (fun _ _ => false) (fun j' v' e' => Nat.beq j j' && (Nat.beq v v' && eqE e e')) (fun _ _ => false))
    (fun v e => Fact.casesOn b (fun _ _ => false) (fun _ _ _ => false) (fun v' e' => Nat.beq v v' && eqE e e'))

theorem idx_reg (a b : Reg64) : a.ctorIdx = b.ctorIdx ↔ a = b := by cases a <;> cases b <;> simp [Reg64.ctorIdx]
theorem eqP_eq (a b : Pl) : eqP a b = true ↔ a = b := by cases a <;> cases b <;> simp [eqP, idx_reg]
theorem eqV_eq (a b : Val) : eqV a b = true ↔ a = b := by cases a <;> cases b <;> simp [eqV, idx_reg, eqE_eq]
theorem eqF_eq (a b : Fact) : eqF a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [eqF, eqP_eq, eqV_eq, eqE_eq]

theorem anyF {f : Fact} {fs : List Fact} : fs.anyK (eqF f) = true ↔ f ∈ fs := by
  rw [List.anyK_eq_true]; exact ⟨fun ⟨x, h, e⟩ => (eqF_eq f x).mp e ▸ h, fun h => ⟨f, h, (eqF_eq f f).mpr rfl⟩⟩

instance : DecidableEq Pl := decBy eqP eqP_eq
instance : DecidableEq Fact := decBy eqF eqF_eq

structure Act where
  r0 : Nat
  old : Reg64 → BitVec 64
  d0 : DataMem
  ra : Int64

section
variable (A : Act) (m : Mem) (ls : Nat → Loc) (s : MachineData)

def Pl.Is : Pl → Nat → Prop
  | .r a, x => V s a = x
  | .s k, x => (0 < k ∧ 8 * k ≤ 65536) ∧ Has s.dmem (.ofNat 64 (A.r0 - 8 * k)) 8 x
  | .n k, x => k = x

def Val.num : Val → Nat
  | .e v x => x.eval m (ls v)
  | .sc j v x => 2 ^ j * (x.eval m (ls v) % 2 ^ 32)
  | .old r => (A.old r).toNat

def Fact.Ok : Fact → Prop
  | .at p x => p.Is A s (x.num A m ls)
  | .lt j v e => e.eval m (ls v) < 2 ^ j
  | .nz v e => e.eval m (ls v) ≠ 0
end

/-- Instruction, whether one was executed since the head of the innermost loop, bytes on the stack, facts. -/
structure St where
  i : Nat
  mv : Bool
  dep : Nat
  fs : List Fact

structure Glob where
  X : Ctx
  L : Lay
  K : Stack

structure Glob.Ok (G : Glob) : Prop where
  L : G.L.Ok
  K : G.K.Ok
  top : G.K.top + 8 ≤ G.L.lo
  guard : ⟨.ofNat 64 (G.K.bot - guardLen), guardLen⟩ ∈ G.X.gs

structure Act.Ok (A : Act) (G : Glob) : Prop where
  bot : G.K.bot ≤ A.r0
  top : A.r0 ≤ G.K.top
  ra : Has A.d0 (.ofNat 64 A.r0) 8 A.ra.toBitVec.toNat

def Out (G : Glob) (A : Act) (d : DataMem) : Prop :=
  ∀ a : Addr, A.r0 ≤ a.toNat → ¬ (G.L.lo ≤ a.toNat ∧ a.toNat < G.L.hi) → d[a]? = A.d0[a]?

def Kn (G : Glob) (d : DataMem) : Prop := ∀ a : Addr, G.K.bot ≤ a.toNat → a.toNat < G.K.top → d[a]?.isSome

structure Rel (G : Glob) (A : Act) (dep : Nat) (fs : List Fact) (m : Mem) (ls : Nat → Loc) (s : MachineData) : Prop where
  sp : V s .rsp + dep = A.r0
  fs : ∀ f ∈ fs, f.Ok A m ls s
  mem : Holds G.L m s.dmem
  out : Out G A s.dmem
  kn : Kn G s.dmem

section
variable {G : Glob} {A : Act} {dep : Nat} {fs fs' : List Fact} {m : Mem} {ls : Nat → Loc} {s : MachineData}

def Fact.on (p : Pl) (f : Fact) : Bool := Fact.casesOn f (fun q _ => eqP q p) (fun _ _ _ => false) (fun _ _ => false)

def kill (p : Pl) (fs : List Fact) : List Fact := fs.filterK fun f => !f.on p

def copy (p q : Pl) (fs : List Fact) : List Fact := fs.filterMapK fun f =>
  Fact.casesOn f (fun p' x => onlyIf (eqP p' p) (.at q x)) (fun _ _ _ => none) (fun _ _ => none)

theorem mem_copy {p q : Pl} {f : Fact} (hm : f ∈ copy p q fs) : ∃ x, f = .at q x ∧ .at p x ∈ fs := by
  obtain ⟨g, hg, h⟩ := List.mem_filterMapK.mp hm
  cases g with
  | «at» => have ⟨a, b⟩ := of_onlyIf h; cases (eqP_eq _ _).mp a; exact ⟨_, b.symm, hg⟩
  | lt | nz => cases h

theorem Rel.more (h : Rel G A dep fs m ls s) (hf : ∀ f ∈ fs', f.Ok A m ls s) : Rel G A dep (fs'.appK fs) m ls s :=
  { h with fs := fun f hf' => (List.mem_appK.mp hf').elim (hf f) (h.fs f) }

theorem Rel.put (h : Rel G A dep fs m ls s) {d : Reg64} {v : BitVec 64} {st : StatusFlags} (hd : d ≠ .rsp)
    (hn : ∀ f ∈ fs', ∃ x, f = .at (.r d) x ∧ x.num A m ls = v.toNat) :
    Rel G A dep (fs'.appK <| kill (.r d) fs) m ls (Ops.put s d v st) := by
  have ne {r} (hr : r ≠ d) : V (Ops.put s d v st) r = V s r := by simp only [V, Ops.put, get_set, ite_eq_right hr]
  refine ⟨by rw [ne (Ne.symm hd)]; exact h.sp, fun f hf => ?_, h.mem, h.out, h.kn⟩
  rcases List.mem_appK.mp hf with hf | hf
  · obtain ⟨x, rfl, hx⟩ := hn f hf
    simp [Fact.Ok, Pl.Is, V, Ops.put, get_set, hx]
  · obtain ⟨hf, hp⟩ := List.mem_filterK.mp hf
    have := h.fs f hf
    cases f with
    | «at» p x =>
      cases p with
      | r a =>
        have : a ≠ d := by rintro rfl; simp [Fact.on, eqP] at hp
        simp only [Fact.Ok, Pl.Is, ne this]; assumption
      | s k => exact this
      | n n => exact this
    | lt | nz => exact this

theorem Rel.flags (h : Rel G A dep fs m ls s) {st : StatusFlags} : Rel G A dep fs m ls { s with status := st } := ⟨h.sp, fun f hf => by
  have := h.fs f hf
  cases f with
  | «at» p x => cases p <;> exact this
  | lt | nz => exact this, h.mem, h.out, h.kn⟩

theorem Rel.move (h : Rel G A dep fs m ls s) {v : BitVec 64} {st : StatusFlags} {dep' : Nat} (hv : v.toNat + dep' = A.r0) :
    Rel G A dep' (kill (.r .rsp) fs) m ls (Ops.put s .rsp v st) := by
  refine ⟨by simp only [V, Ops.put, get_set, ite_true]; exact hv, fun f hf => ?_, h.mem, h.out, h.kn⟩
  obtain ⟨hf, hp⟩ := List.mem_filterK.mp hf
  have := h.fs f hf
  cases f with
  | «at» p x =>
    cases p with
    | r a =>
      have : a ≠ .rsp := by rintro rfl; simp [Fact.on, eqP] at hp
      simp only [Fact.Ok, Pl.Is, V, Ops.put, get_set, ite_eq_right this]; assumption
    | s k => exact this
    | n n => exact this
  | lt | nz => exact this

variable (hG : G.Ok) (hA : A.Ok G)
include hG hA

theorem r0_bound : A.r0 + 8 ≤ G.L.lo ∧ G.L.hi ≤ 2 ^ 47 ∧ 2 ^ 32 + 8 + 65536 ≤ A.r0 := by
  have := hG.top; have := hG.L.hi; have := hG.K.low; have := hA.bot; have := hA.top
  simp only [lowEnd, guardLen] at *; omega

theorem Rel.slot (h : Rel G A dep fs m ls s) {k : Nat} {v : BitVec 64} (hk : 0 < k ∧ 8 * k ≤ 65536)
    (hn : ∀ f ∈ fs', ∃ x, f = .at (.s k) x ∧ x.num A m ls = v.toNat) :
    Rel G A dep (fs'.appK <| kill (.s k) fs) m ls
      { s with dmem := s.dmem.storeInt (.ofNat 64 (A.r0 - 8 * k)) 8 v.toInt } := by
  obtain ⟨b1, b2, b3⟩ := r0_bound hG hA
  have hlo := (hG.L.bound .nd 0 (by decide))
  have ha : (BitVec.ofNat 64 (A.r0 - 8 * k)).toNat = A.r0 - 8 * k := num (by omega)
  refine ⟨h.sp, fun f hf => ?_, fun c i hi => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩
  · rcases List.mem_appK.mp hf with hf | hf
    · obtain ⟨x, rfl, hx⟩ := hn f hf
      refine ⟨hk, ?_⟩
      rw [hx]; exact Has.stored (w := .W64) _ _ _
    · obtain ⟨hf, hp⟩ := List.mem_filterK.mp hf
      have := h.fs f hf
      cases f with
      | «at» p x =>
        cases p with
        | s j =>
          have hj : j ≠ k := by rintro rfl; simp [Fact.on, eqP] at hp
          obtain ⟨hq, this⟩ := this
          have hb : (BitVec.ofNat 64 (A.r0 - 8 * j)).toNat = A.r0 - 8 * j := num (by omega)
          exact ⟨hq, Has.other this (by omega) (by omega) (by omega)⟩
        | r | n => exact this
      | lt | nz => exact this
  · obtain ⟨c1, c2⟩ := hG.L.bound c i hi
    have hb : (BitVec.ofNat 64 (G.L.pl c i)).toNat = G.L.pl c i := num (by omega)
    exact Has.other (h.mem c i hi) (by omega) (by omega) (by omega)
  · rw [stored_other (by omega) (by omega)]; exact h.out a h1 h2
  · exact isSome_storeBytes _ _ (h.kn a h1 h2)

theorem stack_ok {d : DataMem} (h : Kn G d) {a : Nat} (h1 : G.K.bot ≤ a + 65536) (h2 : a + 8 ≤ A.r0) :
    (¬ (Mem.loadInt d (.ofNat 64 a) 8).isSome → Faults G.X.e G.X.gs true (.ofNat 64 a) 8) ∧
      (¬ Faults G.X.e G.X.gs true (.ofNat 64 a) 8 → G.K.bot ≤ a) := by
  obtain ⟨b1, b2, b3⟩ := r0_bound hG hA
  have hlo := (hG.L.bound .nd 0 (by decide))
  have hK := hG.K.low; have ht := hA.top
  simp only [lowEnd, guardLen] at hK
  have ha : (BitVec.ofNat 64 a).toNat = a := num (by omega)
  by_cases hb : G.K.bot ≤ a
  · refine ⟨fun hn => absurd (loadInt_isSome fun i hi => ?_) hn, fun _ => hb⟩
    have := toNat_plus (a := BitVec.ofNat 64 a) (i := i) (by omega)
    exact h _ (by omega) (by omega)
  · have hl : guardLen = 65536 := rfl
    have hg : (BitVec.ofNat 64 (G.K.bot - guardLen)).toNat = G.K.bot - guardLen := num (by omega)
    refine (fun hf : Faults _ _ _ _ _ => ⟨fun _ => hf, absurd hf⟩)
      ⟨0, by decide, .inl ⟨_, hG.guard, a - (G.K.bot - guardLen), ?_, ?_⟩⟩
    · show _ < guardLen; omega
    · apply BitVec.eq_of_toNat_eq
      rw [toNat_plus (by omega), ha, toNat_plus (by rw [hg]; omega), hg]; omega

theorem Rel.cell (h : Rel G A dep fs m ls s) {c : Col} {i v : Nat} (hf : ∀ f ∈ fs', f.Ok A (wr m c i v) ls s) :
    Rel G A dep fs' (wr m c i v) ls { s with
      dmem := (s.dmem.storeInt (.ofNat 64 (G.L.pl c (i % 2 ^ 32))) (wd c).bytes (BitVec.ofNat (wd c).bits (v % c.size)).toInt) } := by
  obtain ⟨b1, b2, b3⟩ := r0_bound hG hA
  have hi : i % 2 ^ 32 < cells c := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (cells_ge c).1
  obtain ⟨c1, c2⟩ := hG.L.bound c _ hi
  have hw : (wd c).bytes ≤ 8 := by cases c <;> decide
  have ha : (BitVec.ofNat 64 (G.L.pl c (i % 2 ^ 32))).toNat = G.L.pl c (i % 2 ^ 32) := num (by omega)
  refine ⟨h.sp, fun f hf' => ?_, fun c' i' hi' => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩
  · have := hf f hf'
    cases f with
    | «at» p x =>
      cases p with
      | s j =>
        obtain ⟨hj, this⟩ := this
        have hb : (BitVec.ofNat 64 (A.r0 - 8 * j)).toNat = A.r0 - 8 * j := num (by omega)
        exact ⟨hj, Has.other this (by omega) (by omega) (by omega)⟩
      | r | n => exact this
    | lt | nz => exact this
  · by_cases e : c = c' ∧ i % 2 ^ 32 = i'
    · obtain ⟨rfl, rfl⟩ := e
      have := Has.stored (w := wd c) s.dmem (.ofNat 64 (G.L.pl c (i % 2 ^ 32))) (BitVec.ofNat (wd c).bits (v % c.size))
      have e2 : v % c.size = wr m c i v c (i % 2 ^ 32) % c.size := by simp [wr]
      have e3 : (BitVec.ofNat (wd c).bits (v % c.size)).toNat = wr m c i v c (i % 2 ^ 32) % c.size := by
        rw [BitVec.toNat_ofNat, ← (size_wd c).1, Nat.mod_mod, e2]
      rw [e3] at this; exact this
    · obtain ⟨d1, d2⟩ := hG.L.bound c' i' hi'
      have hw' : (wd c').bytes ≤ 8 := by cases c' <;> decide
      have hb : (BitVec.ofNat 64 (G.L.pl c' i')).toNat = G.L.pl c' i' := num (by omega)
      have : wr m c i v c' i' = m c' i' := by
        simp only [wr]; rw [ite_eq_right]; rintro ⟨rfl, rfl⟩; exact e ⟨rfl, rfl⟩
      rw [this]
      refine Has.other (h.mem c' i' hi') (by omega) (by omega) ?_
      rw [ha, hb]
      rcases Nat.lt_or_ge (G.L.pl c (i % 2 ^ 32)) (G.L.pl c' i' + (wd c').bytes) with x | x
      · rcases Nat.lt_or_ge (G.L.pl c' i') (G.L.pl c (i % 2 ^ 32) + (wd c).bytes) with y | y
        · exact absurd (hG.L.apart _ _ _ _ hi hi' x y) e
        · exact .inr y
      · exact .inl x
  · rw [stored_other (by omega) (by omega)]; exact h.out a h1 h2
  · exact isSome_storeBytes _ _ (h.kn a h1 h2)
end

end Soulgem.C
