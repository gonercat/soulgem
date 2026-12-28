import Soulgem.Compiler.Ins
import Soulgem.Compiler.Ev
import Soulgem.Compiler.Quick
import Soulgem.Machine.Stack

namespace Soulgem.C

open X86 X86.Ops
open R (Exp Col Mem Loc rd wr)

deriving instance DecidableEq for R.Cnd

/-- Cell `i` of column `c` is at `base c + step c * i`, all in `[lo, hi)`. `tick`: place of the count of rounds that are left. -/
structure Lay where
  base : Col → Nat
  step : Col → Nat
  lo : Nat
  hi : Nat
  tick : Nat

/-- Cells in memory. The text is followed by 8 more bytes, which no store changes. -/
def cells (c : Col) : Nat := if c = .tx then 2 ^ 32 + 8 else 2 ^ 32

theorem cells_ge (c : Col) : 2 ^ 32 ≤ cells c ∧ cells c ≤ 2 ^ 32 + 8 := by unfold cells; split <;> decide

def wd (c : Col) : Nat := if c.size = 2 ^ 64 then 64 else if c.size = 2 ^ 8 then 8 else 32
def Lay.pl (L : Lay) (c : Col) (i : Nat) : Nat := L.base c + L.step c * i

theorem size_wd (c : Col) : c.size = 2 ^ (wd c) ∧ (wd c ≠ 8 → Big (wd c)) := by
  cases c <;> first | exact ⟨rfl, fun _ => .inl rfl⟩ | exact ⟨rfl, fun _ => .inr rfl⟩ | exact ⟨rfl, fun h => absurd rfl h⟩

theorem h256 (c : Col) : c.size = 256 ^ (wd c / 8) := by cases c <;> rfl

theorem fit_wd (c : Col) : Fit (wd c) := by cases c <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

structure Lay.Ok (L : Lay) : Prop where
  bound : ∀ c i, i < cells c → L.lo ≤ L.pl c i ∧ L.pl c i + (wd c / 8) ≤ L.hi
  apart : ∀ c i c' i', i < cells c → i' < cells c' → L.pl c i < L.pl c' i' + (wd c' / 8) →
    L.pl c' i' < L.pl c i + (wd c / 8) → c = c' ∧ i = i'
  hi : L.hi ≤ 2 ^ 47

def Holds (L : Lay) (m : Mem) (d : Cpu.Mem) : Prop :=
  ∀ c i, i < cells c → Has d (.ofNat 64 (L.pl c i)) (wd c / 8) (m c i % c.size)

theorem Holds.word {L : Lay} {m : Mem} {d : Cpu.Mem} (h : Holds L m d) (h1 : L.step .tx = 1) (p : Nat) :
    ∀ k, k ≤ 8 → Has d (.ofNat 64 (L.pl .tx (p % 2 ^ 32))) k (R.word m p k)
  | 0, _ => ⟨Nat.one_pos, nofun⟩
  | k + 1, hk => by
    refine (Holds.word h h1 p k (by omega)).join ?_
    have := h .tx (p % 2 ^ 32 + k) (by show _ < 2 ^ 32 + 8; omega)
    unfold BitVec.plus
    rw [← BitVec.ofNat_add, show L.pl .tx (p % 2 ^ 32) + k = L.pl .tx (p % 2 ^ 32 + k) by unfold Lay.pl; rw [h1]; omega]
    exact this

inductive Pl
  | r (a : Gpr)
  | s (k : Nat)
  | n (n : Nat)

inductive Val
  | e (v : Nat) (e : Exp)
  | sc (j v : Nat) (e : Exp)
  | old (r : Gpr)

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

theorem idx_reg (a b : Gpr) : a.ctorIdx = b.ctorIdx ↔ a = b := by cases a <;> cases b <;> simp [Gpr.ctorIdx]
theorem eqP_eq (a b : Pl) : eqP a b = true ↔ a = b := by cases a <;> cases b <;> simp [eqP, idx_reg]
theorem eqV_eq (a b : Val) : eqV a b = true ↔ a = b := by cases a <;> cases b <;> simp [eqV, idx_reg, eqE_eq]
theorem eqF_eq (a b : Fact) : eqF a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [eqF, eqP_eq, eqV_eq, eqE_eq]

theorem anyF {f : Fact} {fs : List Fact} : fs.anyK (eqF f) = true ↔ f ∈ fs := by
  rw [List.anyK_eq_true]; exact ⟨fun ⟨x, h, e⟩ => (eqF_eq f x).mp e ▸ h, fun h => ⟨f, h, (eqF_eq f f).mpr rfl⟩⟩

instance : DecidableEq Pl := decBy eqP eqP_eq
instance : DecidableEq Fact := decBy eqF eqF_eq

/-- A frame. `fuel`: at least the count of rounds that are left. -/
structure Act where
  r0 : Nat
  old : Gpr → BitVec 64
  d0 : Cpu.Mem
  ra : Cpu.Word
  fuel : Nat

section
variable (A : Act) (m : Mem) (ls : Nat → Loc) (s : Cpu.State)

def Pl.Is : Pl → Nat → Prop
  | .r a, x => V s a = x
  | .s k, x => (0 < k ∧ 8 * k ≤ 65536) ∧ Has s.mem (.ofNat 64 (A.r0 - 8 * k)) 8 x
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

/-- Instruction, bytes on the stack, facts. -/
structure St where
  i : Nat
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
  tick : G.L.tick < 2 ^ 31
  guard : ⟨.ofNat 64 (G.K.bot - guardLen), guardLen⟩ ∈ G.X.gs

structure Act.Ok (A : Act) (G : Glob) : Prop where
  bot : G.K.bot ≤ A.r0
  top : A.r0 ≤ G.K.top
  ra : Has A.d0 (.ofNat 64 A.r0) 8 A.ra.toNat

def Out (G : Glob) (A : Act) (d : Cpu.Mem) : Prop :=
  ∀ a : Addr, A.r0 ≤ a.toNat → ¬ (G.L.lo ≤ a.toNat ∧ a.toNat < G.L.hi) → d a = A.d0 a

def Kn (G : Glob) (d : Cpu.Mem) : Prop :=
  ∀ a : Addr, G.K.bot ≤ a.toNat ∨ G.L.tick ≤ a.toNat ∧ a.toNat < G.L.tick + 8 → a.toNat < G.K.top → (d a).isSome

def Left (G : Glob) (n : Nat) (d : Cpu.Mem) : Prop := ∀ v, Has d (.ofNat 64 G.L.tick) 8 v → v ≤ n

structure Rel (G : Glob) (A : Act) (dep : Nat) (fs : List Fact) (m : Mem) (ls : Nat → Loc) (s : Cpu.State) : Prop where
  sp : V s .rsp + dep = A.r0
  fs : ∀ f ∈ fs, f.Ok A m ls s
  mem : Holds G.L m s.mem
  out : Out G A s.mem
  kn : Kn G s.mem
  left : Left G A.fuel s.mem

section
variable {G : Glob} {A : Act} {dep : Nat} {fs fs' : List Fact} {m : Mem} {ls : Nat → Loc} {s : Cpu.State}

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

theorem Rel.put (h : Rel G A dep fs m ls s) {d : Gpr} {v : BitVec 64} {st : Cpu.Flags} (hd : d ≠ .rsp)
    (hn : ∀ f ∈ fs', ∃ x, f = .at (.r d) x ∧ x.num A m ls = v.toNat) :
    Rel G A dep (fs'.appK <| kill (.r d) fs) m ls (Ops.put s d v st) := by
  have ne {r} (hr : r ≠ d) : V (Ops.put s d v st) r = V s r := by simp only [V, get_put, ite_eq_right hr]
  refine ⟨by rw [ne (Ne.symm hd)]; exact h.sp, fun f hf => ?_, h.mem, h.out, h.kn, h.left⟩
  rcases List.mem_appK.mp hf with hf | hf
  · obtain ⟨x, rfl, hx⟩ := hn f hf
    simp [Fact.Ok, Pl.Is, V, get_put, hx]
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

theorem Rel.flags (h : Rel G A dep fs m ls s) {st : Cpu.Flags} : Rel G A dep fs m ls { s with flags := st } := ⟨h.sp, fun f hf => by
  have := h.fs f hf
  cases f with
  | «at» p x => cases p <;> exact this
  | lt | nz => exact this, h.mem, h.out, h.kn, h.left⟩

theorem Rel.move (h : Rel G A dep fs m ls s) {v : BitVec 64} {st : Cpu.Flags} {dep' : Nat} (hv : v.toNat + dep' = A.r0) :
    Rel G A dep' (kill (.r .rsp) fs) m ls (Ops.put s .rsp v st) := by
  refine ⟨by simp only [V, get_put, ite_true]; exact hv, fun f hf => ?_, h.mem, h.out, h.kn, h.left⟩
  obtain ⟨hf, hp⟩ := List.mem_filterK.mp hf
  have := h.fs f hf
  cases f with
  | «at» p x =>
    cases p with
    | r a =>
      have : a ≠ .rsp := by rintro rfl; simp [Fact.on, eqP] at hp
      simp only [Fact.Ok, Pl.Is, V, get_put, ite_eq_right this]; assumption
    | s k => exact this
    | n n => exact this
  | lt | nz => exact this

variable (hG : G.Ok) (hA : A.Ok G)
include hG hA

theorem r0_bound : A.r0 + 8 ≤ G.L.lo ∧ G.L.hi ≤ 2 ^ 47 ∧ 2 ^ 32 + 8 + 65536 ≤ A.r0 := by
  have := hG.top; have := hG.L.hi; have := hG.K.low; have := hA.bot; have := hA.top
  simp only [lowEnd, guardLen] at *; omega

theorem Left.other (h : Left G A.fuel s.mem) {a w v : Nat} (h1 : G.K.bot ≤ a) (h2 : a + w < 2 ^ 63) :
    Left G A.fuel (poke s.mem (.ofNat 64 a) w v) := fun u hu => h u <| by
  have := r0_bound hG hA; have := hG.tick; have hK := hG.K.low
  have ha : (BitVec.ofNat 64 a).toNat = a := num (by omega)
  have ht : (BitVec.ofNat 64 G.L.tick).toNat = G.L.tick := num (by omega)
  simp only [lowEnd, guardLen] at hK
  exact hu.congr fun i hi => by
    have := toNat_plus (a := BitVec.ofNat 64 G.L.tick) (i := i) (by omega)
    exact (poke_other (by omega) (by omega)).symm

theorem slot_num {k : Nat} : (BitVec.ofNat 64 (A.r0 - 8 * k)).toNat = A.r0 - 8 * k := num (by have := r0_bound hG hA; have := hG.L.bound .nd 0 (by decide); omega)

theorem Rel.slot (h : Rel G A dep fs m ls s) {k v : Nat} (hk : 0 < k ∧ 8 * k ≤ 65536) (hb : G.K.bot ≤ A.r0 - 8 * k) (hv : v < 2 ^ 64)
    (hn : ∀ f ∈ fs', ∃ x, f = .at (.s k) x ∧ x.num A m ls = v) :
    Rel G A dep (fs'.appK <| kill (.s k) fs) m ls { s with mem := poke s.mem (.ofNat 64 (A.r0 - 8 * k)) 8 v } := by
  obtain ⟨b1, b2, b3⟩ := r0_bound hG hA
  have hlo := hG.L.bound .nd 0 (by decide)
  have ht := hA.top
  have ha := slot_num hG hA (k := k)
  refine ⟨h.sp, fun f hf => ?_, fun c i hi => ?_, fun a h1 h2 => ?_, fun a h1 h2 => isSome_poke.trans (h.kn a h1 h2), h.left.other hG hA hb (by omega)⟩
  · rcases List.mem_appK.mp hf with hf | hf
    · obtain ⟨x, rfl, hx⟩ := hn f hf
      refine ⟨hk, ?_⟩
      rw [hx]
      exact .poke (fun i hi => h.kn _ (.inl (by rw [toNat_plus (by omega)]; omega)) (by rw [toNat_plus (by omega)]; omega)) (by decide) hv
    · obtain ⟨hf, hp⟩ := List.mem_filterK.mp hf
      have := h.fs f hf
      cases f with
      | «at» p x =>
        cases p with
        | s j =>
          have hj : j ≠ k := by rintro rfl; simp [Fact.on, eqP] at hp
          have hb := slot_num hG hA (k := j)
          exact ⟨this.1, this.2.other (by omega) (by omega) (by have := this.1; omega)⟩
        | r | n => exact this
      | lt | nz => exact this
  · obtain ⟨c1, c2⟩ := hG.L.bound c i hi
    have hb : (BitVec.ofNat 64 (G.L.pl c i)).toNat = G.L.pl c i := num (by omega)
    exact (h.mem c i hi).other (by omega) (by omega) (by omega)
  · exact (poke_other (by omega) (by omega)).trans (h.out a h1 h2)

/-- Below the stack nothing can be written. -/
theorem stack_ok {a : Nat} (h1 : G.K.bot ≤ a + 65536) (h2 : a + 8 ≤ A.r0) (hn : ¬ Faults G.X.e G.X.gs true (.ofNat 64 a) 8) : G.K.bot ≤ a := by
  obtain ⟨b1, b2, b3⟩ := r0_bound hG hA
  have hlo := hG.L.bound .nd 0 (by decide)
  have hK := hG.K.low
  simp only [lowEnd, guardLen] at hK
  refine Classical.byContradiction fun hb => not_faults_guard hG.guard hn 0 (by decide) ⟨a - (G.K.bot - guardLen), by show _ < guardLen; simp only [guardLen]; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_plus, toNat_plus] <;> simp only [guardLen, BitVec.toNat_ofNat] <;> omega

theorem Rel.cell (h : Rel G A dep fs m ls s) {c : Col} {i v : Nat} (hf : ∀ f ∈ fs', f.Ok A (wr m c i v) ls s) :
    Rel G A dep fs' (wr m c i v) ls { s with mem := poke s.mem (.ofNat 64 (G.L.pl c (i % 2 ^ 32))) (wd c / 8) (v % c.size) } := by
  obtain ⟨b1, b2, b3⟩ := r0_bound hG hA
  have hi : i % 2 ^ 32 < cells c := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (cells_ge c).1
  obtain ⟨c1, c2⟩ := hG.L.bound c _ hi
  have hw : wd c / 8 ≤ 8 := by cases c <;> decide
  have ha : (BitVec.ofNat 64 (G.L.pl c (i % 2 ^ 32))).toNat = G.L.pl c (i % 2 ^ 32) := num (by omega)
  refine ⟨h.sp, fun f hf' => ?_, fun c' i' hi' => ?_, fun a h1 h2 => ?_, fun a h1 h2 => isSome_poke.trans (h.kn a h1 h2), h.left.other hG hA (by have := hA.bot; omega) (by omega)⟩
  · have := hf f hf'
    cases f with
    | «at» p x =>
      cases p with
      | s j =>
        have hb := slot_num hG hA (k := j)
        exact ⟨this.1, this.2.other (by omega) (by omega) (by have := this.1; omega)⟩
      | r | n => exact this
    | lt | nz => exact this
  · by_cases e : c = c' ∧ i % 2 ^ 32 = i'
    · obtain ⟨rfl, rfl⟩ := e
      rw [show wr m c i v c (i % 2 ^ 32) = v by simp [wr]]
      exact .poke (h.mem c _ hi).known (by omega) (h256 c ▸ Nat.mod_lt _ (by cases c <;> decide))
    · obtain ⟨d1, d2⟩ := hG.L.bound c' i' hi'
      have hw' : wd c' / 8 ≤ 8 := by cases c' <;> decide
      have hb : (BitVec.ofNat 64 (G.L.pl c' i')).toNat = G.L.pl c' i' := num (by omega)
      have : wr m c i v c' i' = m c' i' := by
        simp only [wr]; rw [ite_eq_right]; rintro ⟨rfl, rfl⟩; exact e ⟨rfl, rfl⟩
      rw [this]
      refine (h.mem c' i' hi').other (by omega) (by omega) ?_
      rw [ha, hb]
      have := hG.L.apart _ _ _ _ hi hi'
      refine Classical.byContradiction fun x => e (this (by omega) (by omega))
  · exact (poke_other (by omega) (by omega)).trans (h.out a h1 h2)

omit hG hA in
theorem Rel.fuel {f : Nat} (hf : f ≤ A.fuel) (h : Rel G { A with fuel := f } dep fs m ls s) : Rel G A dep fs m ls s :=
  ⟨h.sp, fun g hg => by have := h.fs g hg; cases g with | «at» p x => cases p <;> cases x <;> exact this | lt | nz => exact this,
    h.mem, h.out, h.kn, fun v hv => Nat.le_trans (h.left v hv) hf⟩

end

end Soulgem.C
