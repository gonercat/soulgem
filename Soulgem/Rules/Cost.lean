module

public import Soulgem.Rules.LeanRules

/-! Derivations within a budget of universes. A constant has a height, and its use costs the height and what its levels add. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)

/-- The value of a level when its variables are 1, with `imax` read as `max`. -/
def depth : Level → Nat
  | .zero => 0
  | .param _ => 1
  | .succ l => depth l + 1
  | .max a b | .imax a b => Nat.max (depth a) (depth b)

theorem eval_le {v : Nat → Nat} {b : Nat} (hv : ∀ i, v i ≤ b + 1) (l : Level) : l.eval v ≤ b + depth l := by
  induction l with
  | zero => exact Nat.zero_le _
  | param i => exact hv i
  | succ l ih => simp only [Level.eval, depth]; omega
  | max a c iha ihb =>
    simp only [Level.eval, depth]
    exact Nat.max_le.2 ⟨Nat.le_trans iha (Nat.add_le_add_left (Nat.le_max_left ..) _),
      Nat.le_trans ihb (Nat.add_le_add_left (Nat.le_max_right ..) _)⟩
  | imax a c iha ihb =>
    simp only [Level.eval, depth]
    split
    · exact Nat.zero_le _
    · exact Nat.max_le.2 ⟨Nat.le_trans iha (Nat.add_le_add_left (Nat.le_max_left ..) _),
        Nat.le_trans ihb (Nat.add_le_add_left (Nat.le_max_right ..) _)⟩

/-- When the variables are at most `b + 1`, the value of `l` is at most `b + k`. -/
def Within (l : Level) (k : Nat) : Prop := ∀ (b : Nat) (v : Nat → Nat), (∀ i, v i ≤ b + 1) → l.eval v ≤ b + k

namespace Within
variable {l l' : Level} {k k' : Nat}

theorem of_depth (h : depth l ≤ k) : Within l k := fun b _ hv => Nat.le_trans (eval_le hv l) (Nat.add_le_add_left h b)
theorem mono (h : Within l k) (hk : k ≤ k') : Within l k' := fun b v hv => Nat.le_trans (h b v hv) (Nat.add_le_add_left hk b)
theorem equiv (h : Within l k) (hq : LevelsEquiv [l] [l']) : Within l' k := fun b v hv =>
  Nat.le_trans (Nat.le_of_eq (List.cons.inj (hq v)).1.symm) (h b v hv)
theorem succ (h : Within l k) : Within (.succ l) (k + 1) := fun b v hv => Nat.succ_le_succ (h b v hv)
theorem imax (h : Within l k) (h' : Within l' k) : Within (.imax l l') k := fun b v hv => by
  simp only [Level.eval]; split
  · exact Nat.zero_le _
  · exact Nat.max_le.2 ⟨h b v hv, h' b v hv⟩
end Within

theorem eval_of {l l' : Level} (h : LevelsEquiv [l] [l']) (v : Nat → Nat) : l.eval v = l'.eval v := (List.cons.inj (h v)).1
theorem equiv_of {l l' : Level} (h : ∀ v, l.eval v = l'.eval v) : LevelsEquiv [l] [l'] := fun v => by simp only [List.map_cons, List.map_nil, h v]

theorem mem_equiv {ls ls' : List Level} (h : LevelsEquiv ls ls') {l' : Level} (hl : l' ∈ ls') : ∃ l ∈ ls, LevelsEquiv [l] [l'] := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
  have h1 (v : Nat → Nat) : (ls[i]?).map (·.eval v) = some (l'.eval v) := by
    rw [← List.getElem?_map, h v, List.getElem?_map, hi]; rfl
  cases e : ls[i]? with
  | none => have := h1 fun _ => 0; rw [e] at this; cases this
  | some l => exact ⟨l, List.mem_of_getElem? e, equiv_of fun v => by have := h1 v; rw [e] at this; exact Option.some.inj this⟩

/-- The first recursor stands for the constants of a block. -/
def blockKey (B : Block) : Name := B.recName 0

/-- The name under which a declaration has its height. -/
def key : Decl → Name
  | .axiom c .. | .def c .. | .opaque c .. | .theorem c .. => c
  | .quot _ => `Quot
  | .induct B | .proofProjs B => blockKey B

/-- A constant of height `k` at the levels `ls` stays within the budget `m`. -/
def Fits (k m : Nat) (ls : List Level) : Prop := k ≤ m ∧ ∀ l ∈ ls, Within l (m + 1 - k)

theorem Fits.mono {k m m' : Nat} {ls : List Level} (hm : m ≤ m') (h : Fits k m ls) : Fits k m' ls :=
  ⟨Nat.le_trans h.1 hm, fun l hl => (h.2 l hl).mono (by omega)⟩

theorem Fits.down {k k' m : Nat} {ls : List Level} (hk : k ≤ k') (h : Fits k' m ls) : Fits k m ls :=
  ⟨Nat.le_trans hk h.1, fun l hl => (h.2 l hl).mono (by omega)⟩
theorem Fits.lvl {k m : Nat} {ls : List Level} (h : Fits k m ls) {l : Level} (hl : l ∈ ls) : Within l (m + 1) := (h.2 l hl).mono (Nat.sub_le _ _)
theorem Fits.equiv {k m : Nat} {ls ls' : List Level} (h : Fits k m ls) (hq : LevelsEquiv ls ls') : Fits k m ls' :=
  ⟨h.1, fun _ hl => let ⟨l, h1, h2⟩ := mem_equiv hq hl; (h.2 l h1).equiv h2⟩

/-- A computable condition for `Fits`. -/
def FitsD (k m : Nat) (ls : List Level) : Prop := k ≤ m ∧ ∀ l ∈ ls, depth l + k ≤ m + 1

instance {k m : Nat} {ls : List Level} : Decidable (FitsD k m ls) := inferInstanceAs (Decidable (_ ∧ _))

theorem FitsD.fits {k m : Nat} {ls : List Level} (h : FitsD k m ls) : Fits k m ls :=
  ⟨h.1, fun l hl => .of_depth (by have := h.2 l hl; omega)⟩

/-- The height `N` of the models, which have the universes `W 0`, ..., `W N`, and the heights of the constants. -/
class Bd where
  N : Nat
  H : Name → Nat

/-- The values of the level variables leave room for the budget `m` below `N`. -/
def Room [Bd] (m : Nat) (v : Nat → Nat) : Prop := ∃ b, (∀ i, v i ≤ b + 1) ∧ b + m + 3 ≤ Bd.N

namespace Room
variable [Bd] {k m : Nat} {v : Nat → Nat}

theorem mono (h : Room m v) (hk : k ≤ m) : Room k v := h.imp fun b h => ⟨h.1, by omega⟩

theorem lvl0 (h : Room m v) {l : Level} (hl : Within l (m + 1)) : l.eval v + 2 ≤ Bd.N := by
  obtain ⟨b, h1, h2⟩ := h
  have := hl b v h1
  omega

theorem var (h : Room m v) (i : Nat) : v i + 2 ≤ Bd.N := by
  obtain ⟨b, h1, h2⟩ := h
  have := h1 i; omega

theorem of_le {v' : Nat → Nat} (h : Room m v) (h' : ∀ i, v' i = 0 ∨ ∃ j, v' i = v j) : Room m v' := by
  obtain ⟨b, h1, h2⟩ := h
  refine ⟨b, fun i => ?_, h2⟩
  rcases h' i with e | ⟨j, e⟩
  · omega
  · exact e ▸ h1 j

theorem const (h : Room m v) (i : Nat) {n : Nat} (hn : n ≤ Nat.max 1 (v i)) : Room m fun _ => n := by
  obtain ⟨b, h1, h2⟩ := h
  have := h1 i
  have : Nat.max 1 (v i) ≤ b + 1 := Nat.max_le.2 ⟨by omega, by omega⟩
  exact ⟨b, fun _ => Nat.le_trans hn this, h2⟩

/-- Instantiation of level variables. -/
theorem inst (h : Room m v) {ls : List Level} (hl : Fits k m ls) :
    Room k fun i => (ls[i]?.getD (.param i)).eval v := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := hl
  refine ⟨b + (m - k), fun i => ?_, by omega⟩
  dsimp only
  cases e : ls[i]? with
  | none => have := h1 i; simp only [Option.getD_none, Level.eval]; omega
  | some l =>
    have := h4 l (List.mem_of_getElem? e) b v h1
    simp only [Option.getD_some]; omega
end Room

mutual

/-- `HasType` with all levels within the budget `m`. -/
inductive HTb (H : Name → Nat) (m : Nat) (E : Env) (n : Nat) : Ctx → Term → Term → Prop
  | var {Γ i A} : Γ[i]? = some A → HTb H m E n Γ (.var i) (A.shift (i + 1) 0)
  | sort {Γ l} : l.Scoped n → Within l (m + 1) → HTb H m E n Γ (.sort l) (.sort (.succ l))
  | const {Γ c ls} : c ∈ E.consts → ls.length = c.univs → (∀ l ∈ ls, l.Scoped n) → Fits (H c.name) m ls →
      HTb H m E n Γ (.const c.name ls) (c.type.instL ls)
  | app {Γ f a A B} : HTb H m E n Γ f (.pi A B) → HTb H m E n Γ a A → HTb H m E n Γ (.app f a) (B.inst a)
  | lam {Γ A b B l} : HTb H m E n Γ A (.sort l) → Within l (m + 1) → HTb H m E n (A :: Γ) b B → HTb H m E n Γ (.lam A b) (.pi A B)
  | pi {Γ A B l l'} : HTb H m E n Γ A (.sort l) → Within l (m + 1) → HTb H m E n (A :: Γ) B (.sort l') → Within l' (m + 1) →
      HTb H m E n Γ (.pi A B) (.sort (.imax l l'))
  | letE {Γ A e b B l} : HTb H m E n Γ A (.sort l) → HTb H m E n Γ e A → HTb H m E n Γ (b.inst e) B → HTb H m E n Γ (.letE A e b) B
  | proj {Γ d p s ls Ps} : d ∈ E → p ∈ d.projections → Fits (H (key d)) m ls → HTb H m E n Γ s (Term.apps (.const p.typeName ls) Ps) →
      HTb H m E n Γ (.proj p.typeName p.index s) (Term.apps (p.type.instL ls) (Ps ++ [s]))
  | proofProj {Γ d p s ls Ps} : d ∈ E → p ∈ d.proofProjections → (∀ l ∈ p.proofs, (l.inst ls).AlwaysProp) → Fits (H (key d)) m ls →
      HTb H m E n [] (p.type.instL ls) (p.family.instL ls) → HTb H m E n Γ s (Term.apps (.const p.typeName ls) Ps) →
      HTb H m E n Γ (.proj p.typeName p.index s) (Term.apps (p.type.instL ls) (Ps ++ [s]))
  | lit {Γ l A} : HTb H m E n Γ l.expand A → HTb H m E n Γ (.lit l) A
  | conv {Γ e A B} : HTb H m E n Γ e A → DEb H m E n Γ A B → HTb H m E n Γ e B

/-- `DefEq` with all levels within the budget `m`. -/
inductive DEb (H : Name → Nat) (m : Nat) (E : Env) (n : Nat) : Ctx → Term → Term → Prop
  | refl {Γ e A} : HTb H m E n Γ e A → DEb H m E n Γ e e
  | symm {Γ e e'} : DEb H m E n Γ e e' → DEb H m E n Γ e' e
  | trans {Γ e e' e''} : DEb H m E n Γ e e' → DEb H m E n Γ e' e'' → DEb H m E n Γ e e''
  | sort {Γ l l'} : l.Scoped n → l'.Scoped n → LevelsEquiv [l] [l'] → DEb H m E n Γ (.sort l) (.sort l')
  | const {Γ c ls ls' A A'} : HTb H m E n Γ (.const c ls) A → HTb H m E n Γ (.const c ls') A' → LevelsEquiv ls ls' →
      DEb H m E n Γ (.const c ls) (.const c ls')
  | app {Γ f f' a a' A B} : HTb H m E n Γ f (.pi A B) → HTb H m E n Γ f' (.pi A B) → DEb H m E n Γ f f' →
      HTb H m E n Γ a A → HTb H m E n Γ a' A → DEb H m E n Γ a a' → DEb H m E n Γ (.app f a) (.app f' a')
  | lam {Γ A A' b b' l} : HTb H m E n Γ A (.sort l) → Within l (m + 1) → DEb H m E n Γ A A' → DEb H m E n (A :: Γ) b b' →
      DEb H m E n Γ (.lam A b) (.lam A' b')
  | pi {Γ A A' B B' l l'} : HTb H m E n Γ A (.sort l) → Within l (m + 1) → DEb H m E n Γ A A' → HTb H m E n (A :: Γ) B (.sort l') →
      DEb H m E n (A :: Γ) B B' → DEb H m E n Γ (.pi A B) (.pi A' B')
  | proj {Γ T i s s' A A'} : HTb H m E n Γ (.proj T i s) A → HTb H m E n Γ (.proj T i s') A' → DEb H m E n Γ s s' →
      DEb H m E n Γ (.proj T i s) (.proj T i s')
  | beta {Γ A b B a} : HTb H m E n (A :: Γ) b B → HTb H m E n Γ a A → DEb H m E n Γ (.app (.lam A b) a) (b.inst a)
  | eta {Γ e A B} : HTb H m E n Γ e (.pi A B) → DEb H m E n Γ (.lam A (.app (e.shift 1 0) (.var 0))) e
  | proofIrrel {Γ p h h'} : HTb H m E n Γ p (.sort .zero) → HTb H m E n Γ h p → HTb H m E n Γ h' p → DEb H m E n Γ h h'
  | zeta {Γ A e b B l} : HTb H m E n Γ A (.sort l) → HTb H m E n Γ e A → HTb H m E n Γ (b.inst e) B → DEb H m E n Γ (.letE A e b) (b.inst e)
  | lit {Γ l A} : HTb H m E n Γ l.expand A → DEb H m E n Γ (.lit l) l.expand
  | eqn {Γ d q ls} : d ∈ E → q ∈ d.eqns → ls.length = q.univs → (∀ l ∈ ls, l.Scoped n) → Fits (H (key d)) m ls →
      DEb H m E n Γ (q.lhs.instL ls) (q.rhs.instL ls)

end

section
variable {H : Name → Nat} {m m' : Nat} {E : Env} {n : Nat}

mutual

theorem HTb.toHasType {Γ : Ctx} {e A : Term} : HTb H m E n Γ e A → HasType E n Γ e A
  | .var h => .var h
  | .sort h _ => .sort h
  | .const h h1 h2 _ => .const h h1 h2
  | .app h h' => .app h.toHasType h'.toHasType
  | .lam h _ h2 => .lam h.toHasType h2.toHasType
  | .pi h _ h2 _ => .pi h.toHasType h2.toHasType
  | .letE h h1 h2 => .letE h.toHasType h1.toHasType h2.toHasType
  | .proj hd h _ h2 => .proj (List.mem_flatMap.2 ⟨_, hd, h⟩) h2.toHasType
  | .proofProj hd h h0 _ h1 h2 => .proofProj (List.mem_flatMap.2 ⟨_, hd, h⟩) h0 h1.toHasType h2.toHasType
  | .lit h => .lit h.toHasType
  | .conv h h' => .conv h.toHasType h'.toDefEq

theorem DEb.toDefEq {Γ : Ctx} {e e' : Term} : DEb H m E n Γ e e' → DefEq E n Γ e e'
  | .refl h => .refl h.toHasType
  | .symm h => .symm h.toDefEq
  | .trans h h' => .trans h.toDefEq h'.toDefEq
  | .sort h h1 h2 => .sort h h1 h2
  | .const h h1 h2 => .const h.toHasType h1.toHasType h2
  | .app h h1 h2 h3 h4 h5 => .app h.toHasType h1.toHasType h2.toDefEq h3.toHasType h4.toHasType h5.toDefEq
  | .lam h _ h2 h3 => .lam h.toHasType h2.toDefEq h3.toDefEq
  | .pi h _ h2 h3 h4 => .pi h.toHasType h2.toDefEq h3.toHasType h4.toDefEq
  | .proj h h1 h2 => .proj h.toHasType h1.toHasType h2.toDefEq
  | .beta h h1 => .beta h.toHasType h1.toHasType
  | .eta h => .eta h.toHasType
  | .proofIrrel h h1 h2 => .proofIrrel h.toHasType h1.toHasType h2.toHasType
  | .zeta h h1 h2 => .zeta h.toHasType h1.toHasType h2.toHasType
  | .lit h => .lit h.toHasType
  | .eqn hd h h1 h2 _ => .eqn (List.mem_flatMap.2 ⟨_, hd, h⟩) h1 h2

end

mutual

theorem HTb.mono (hm : m ≤ m') {Γ : Ctx} {e A : Term} : HTb H m E n Γ e A → HTb H m' E n Γ e A
  | .var h => .var h
  | .sort h h' => .sort h (h'.mono (Nat.succ_le_succ hm))
  | .const h h1 h2 h3 => .const h h1 h2 (h3.mono hm)
  | .app h h' => .app (h.mono hm) (h'.mono hm)
  | .lam h h1 h2 => .lam (h.mono hm) (h1.mono (Nat.succ_le_succ hm)) (h2.mono hm)
  | .pi h h1 h2 h3 => .pi (h.mono hm) (h1.mono (Nat.succ_le_succ hm)) (h2.mono hm) (h3.mono (Nat.succ_le_succ hm))
  | .letE h h1 h2 => .letE (h.mono hm) (h1.mono hm) (h2.mono hm)
  | .proj hd h h1 h2 => .proj hd h (h1.mono hm) (h2.mono hm)
  | .proofProj hd h h0 h1 h2 h3 => .proofProj hd h h0 (h1.mono hm) (h2.mono hm) (h3.mono hm)
  | .lit h => .lit (h.mono hm)
  | .conv h h' => .conv (h.mono hm) (h'.mono hm)

theorem DEb.mono (hm : m ≤ m') {Γ : Ctx} {e e' : Term} : DEb H m E n Γ e e' → DEb H m' E n Γ e e'
  | .refl h => .refl (h.mono hm)
  | .symm h => .symm (h.mono hm)
  | .trans h h' => .trans (h.mono hm) (h'.mono hm)
  | .sort h h1 h2 => .sort h h1 h2
  | .const h h1 h2 => .const (h.mono hm) (h1.mono hm) h2
  | .app h h1 h2 h3 h4 h5 => .app (h.mono hm) (h1.mono hm) (h2.mono hm) (h3.mono hm) (h4.mono hm) (h5.mono hm)
  | .lam h h1 h2 h3 => .lam (h.mono hm) (h1.mono (Nat.succ_le_succ hm)) (h2.mono hm) (h3.mono hm)
  | .pi h h1 h2 h3 h4 => .pi (h.mono hm) (h1.mono (Nat.succ_le_succ hm)) (h2.mono hm) (h3.mono hm) (h4.mono hm)
  | .proj h h1 h2 => .proj (h.mono hm) (h1.mono hm) (h2.mono hm)
  | .beta h h1 => .beta (h.mono hm) (h1.mono hm)
  | .eta h => .eta (h.mono hm)
  | .proofIrrel h h1 h2 => .proofIrrel (h.mono hm) (h1.mono hm) (h2.mono hm)
  | .zeta h h1 h2 => .zeta (h.mono hm) (h1.mono hm) (h2.mono hm)
  | .lit h => .lit (h.mono hm)
  | .eqn hd h h1 h2 h3 => .eqn hd h h1 h2 (h3.mono hm)

end

/-- A larger environment, and other heights for constants that the smaller one does not have. -/
structure Ext (H H' : Name → Nat) (E E' : Env) : Prop where
  sub : ∀ d ∈ E, d ∈ E'
  const : ∀ c ∈ E.consts, H' c.name = H c.name
  key : ∀ d ∈ E, H' (key d) = H (key d)

section
variable {H' : Name → Nat} {E' : Env} (h' : Ext H H' E E')
include h'

theorem Ext.consts {c : Const} (hc : c ∈ E.consts) : c ∈ E'.consts :=
  let ⟨d, hd, hc⟩ := List.mem_flatMap.1 hc; List.mem_flatMap.2 ⟨d, h'.sub d hd, hc⟩

mutual

theorem HTb.ext {Γ : Ctx} {e A : Term} : HTb H m E n Γ e A → HTb H' m E' n Γ e A
  | .var h => .var h
  | .sort h h1 => .sort h h1
  | .const h h1 h2 h3 => .const (h'.consts h) h1 h2 (h'.const _ h ▸ h3)
  | .app h h1 => .app h.ext h1.ext
  | .lam h h1 h2 => .lam h.ext h1 h2.ext
  | .pi h h1 h2 h3 => .pi h.ext h1 h2.ext h3
  | .letE h h1 h2 => .letE h.ext h1.ext h2.ext
  | .proj hd h h1 h2 => .proj (h'.sub _ hd) h (h'.key _ hd ▸ h1) h2.ext
  | .proofProj hd h h0 h1 h2 h3 => .proofProj (h'.sub _ hd) h h0 (h'.key _ hd ▸ h1) h2.ext h3.ext
  | .lit h => .lit h.ext
  | .conv h h1 => .conv h.ext h1.ext

theorem DEb.ext {Γ : Ctx} {e e' : Term} : DEb H m E n Γ e e' → DEb H' m E' n Γ e e'
  | .refl h => .refl h.ext
  | .symm h => .symm h.ext
  | .trans h h1 => .trans h.ext h1.ext
  | .sort h h1 h2 => .sort h h1 h2
  | .const h h1 h2 => .const h.ext h1.ext h2
  | .app h h1 h2 h3 h4 h5 => .app h.ext h1.ext h2.ext h3.ext h4.ext h5.ext
  | .lam h h1 h2 h3 => .lam h.ext h1 h2.ext h3.ext
  | .pi h h1 h2 h3 h4 => .pi h.ext h1 h2.ext h3.ext h4.ext
  | .proj h h1 h2 => .proj h.ext h1.ext h2.ext
  | .beta h h1 => .beta h.ext h1.ext
  | .eta h => .eta h.ext
  | .proofIrrel h h1 h2 => .proofIrrel h.ext h1.ext h2.ext
  | .zeta h h1 h2 => .zeta h.ext h1.ext h2.ext
  | .lit h => .lit h.ext
  | .eqn hd h h1 h2 h3 => .eqn (h'.sub _ hd) h h1 h2 (h'.key _ hd ▸ h3)

end
end

/-- `P` holds for all large bounds. -/
def Large (P : Nat → Prop) : Prop := ∃ K, ∀ K', K ≤ K' → P K'

namespace Large
variable {P Q : Nat → Prop}

theorem of_all (h : ∀ K, P K) : Large P := ⟨0, fun K _ => h K⟩
theorem mono (h : Large P) (f : ∀ K, P K → Q K) : Large Q := h.imp fun _ h K hK => f K (h K hK)
theorem and (h : Large P) (h' : Large Q) : Large fun K => P K ∧ Q K :=
  let ⟨a, ha⟩ := h; let ⟨b, hb⟩ := h'
  ⟨Nat.max a b, fun K hK => ⟨ha K (Nat.le_trans (Nat.le_max_left ..) hK), hb K (Nat.le_trans (Nat.le_max_right ..) hK)⟩⟩
theorem ge (n : Nat) : Large fun K => n ≤ K := ⟨n, fun _ h => h⟩

theorem all_mem {α : Type} {P : α → Nat → Prop} : {l : List α} → (∀ a ∈ l, Large (P a)) → Large fun K => ∀ a ∈ l, P a K
  | [], _ => of_all fun _ _ h => by cases h
  | a :: l, h => ((h a (.head _)).and (all_mem fun b hb => h b (.tail _ hb))).mono fun _ h b hb => by
    cases hb with
    | head => exact h.1
    | tail _ hb => exact h.2 b hb

theorem all_getElem? {α : Type} {P : Nat → α → Nat → Prop} {l : List α}
    (h : ∀ i a, l[i]? = some a → Large (P i a)) : Large fun K => ∀ i a, l[i]? = some a → P i a K := by
  have := all_mem (l := l.zipIdx) (P := fun x => P x.2 x.1) fun x hx =>
    h _ _ (List.mk_mem_zipIdx_iff_getElem?.1 hx)
  exact this.mono fun M hM i a ha => hM (a, i) (List.mk_mem_zipIdx_iff_getElem?.2 ha)

theorem fits (k : Nat) (ls : List Level) : Large fun m => Fits k m ls :=
  ((ge k).and (all_mem fun l _ => (ge (depth l + k)).mono fun _ => Nat.le_succ_of_le)).mono fun _ h => FitsD.fits h
theorem level (l : Level) : Large fun m => Within l (m + 1) := (ge (depth l)).mono fun _ h => .of_depth (Nat.le_succ_of_le h)
end Large

mutual

/-- Every derivation meets finitely many levels. -/
theorem HTb.large {Γ : Ctx} {e A : Term} : HasType E n Γ e A → Large fun m => HTb H m E n Γ e A
  | .var h => .of_all fun _ => .var h
  | .sort (l := l) h => (Large.level l).mono fun _ h' => .sort h h'
  | .const (ls := ls) h h1 h2 => (Large.fits _ ls).mono fun _ => .const h h1 h2
  | .app h h' => ((HTb.large h).and (HTb.large h')).mono fun _ h => .app h.1 h.2
  | .lam (l := l) h h' => (((HTb.large h).and (HTb.large h')).and (.level l)).mono fun _ h => .lam h.1.1 h.2 h.1.2
  | .pi (l := l) (l' := l') h h' => (((HTb.large h).and (HTb.large h')).and ((Large.level l).and (.level l'))).mono
      fun _ h => .pi h.1.1 h.2.1 h.1.2 h.2.2
  | .letE h h1 h2 => ((HTb.large h).and ((HTb.large h1).and (HTb.large h2))).mono fun _ h => .letE h.1 h.2.1 h.2.2
  | .proj (ls := ls) h h' => by
    obtain ⟨d, hd, h⟩ := List.mem_flatMap.1 h
    exact ((HTb.large h').and (.fits _ ls)).mono fun _ h1 => .proj hd h h1.2 h1.1
  | .proofProj (ls := ls) h h0 h1 h2 => by
    obtain ⟨d, hd, h⟩ := List.mem_flatMap.1 h
    exact (((HTb.large h1).and (HTb.large h2)).and (.fits _ ls)).mono fun _ h3 => .proofProj hd h h0 h3.2 h3.1.1 h3.1.2
  | .lit h => (HTb.large h).mono fun _ => .lit
  | .conv h h' => ((HTb.large h).and (DEb.large h')).mono fun _ h => .conv h.1 h.2

theorem DEb.large {Γ : Ctx} {e e' : Term} : DefEq E n Γ e e' → Large fun m => DEb H m E n Γ e e'
  | .refl h => (HTb.large h).mono fun _ => .refl
  | .symm h => (DEb.large h).mono fun _ => .symm
  | .trans h h' => ((DEb.large h).and (DEb.large h')).mono fun _ h => .trans h.1 h.2
  | .sort h h1 h2 => .of_all fun _ => .sort h h1 h2
  | .const h h1 h2 => ((HTb.large h).and (HTb.large h1)).mono fun _ h => .const h.1 h.2 h2
  | .app h h1 h2 h3 h4 h5 => ((((HTb.large h).and (HTb.large h1)).and (DEb.large h2)).and
      (((HTb.large h3).and (HTb.large h4)).and (DEb.large h5))).mono fun _ h => .app h.1.1.1 h.1.1.2 h.1.2 h.2.1.1 h.2.1.2 h.2.2
  | .lam (l := l) h h2 h3 => (((HTb.large h).and (.level l)).and ((DEb.large h2).and (DEb.large h3))).mono
      fun _ h => .lam h.1.1 h.1.2 h.2.1 h.2.2
  | .pi (l := l) h h2 h3 h4 => ((((HTb.large h).and (.level l)).and ((DEb.large h2).and (DEb.large h4))).and (HTb.large h3)).mono
      fun _ h => .pi h.1.1.1 h.1.1.2 h.1.2.1 h.2 h.1.2.2
  | .proj h h1 h2 => (((HTb.large h).and (HTb.large h1)).and (DEb.large h2)).mono fun _ h => .proj h.1.1 h.1.2 h.2
  | .beta h h1 => ((HTb.large h).and (HTb.large h1)).mono fun _ h => .beta h.1 h.2
  | .eta h => (HTb.large h).mono fun _ => .eta
  | .proofIrrel h h1 h2 => (((HTb.large h).and (HTb.large h1)).and (HTb.large h2)).mono fun _ h => .proofIrrel h.1.1 h.1.2 h.2
  | .zeta h h1 h2 => ((HTb.large h).and ((HTb.large h1).and (HTb.large h2))).mono fun _ h => .zeta h.1 h.2.1 h.2.2
  | .lit h => (HTb.large h).mono fun _ => .lit
  | .eqn (ls := ls) h h1 h2 => by
    obtain ⟨d, hd, h⟩ := List.mem_flatMap.1 h
    exact (Large.fits _ ls).mono fun _ => .eqn hd h h1 h2

end

def TeleB (H : Name → Nat) (m : Nat) (E : Env) (n : Nat) : Ctx → Tele → Prop
  | _, [] => True
  | Γ, A :: Δ => (∃ l, HTb H m E n Γ A (.sort l) ∧ Within l (m + 1)) ∧ TeleB H m E n (A :: Γ) Δ

theorem TeleB.large {Γ : Ctx} {Δ : Tele} (h : IsTele E n Γ Δ) : Large fun m => TeleB H m E n Γ Δ := by
  induction Δ generalizing Γ with
  | nil => exact .of_all fun _ => trivial
  | cons A Δ ih =>
    obtain ⟨⟨l, hA⟩, h⟩ := h
    exact (((HTb.large hA).and (.level l)).and (ih h)).mono fun _ h => ⟨⟨l, h.1⟩, h.2⟩

theorem TeleB.ext {H' : Name → Nat} {E' : Env} (h' : Ext H H' E E') {Γ : Ctx} {Δ : Tele} (h : TeleB H m E n Γ Δ) : TeleB H' m E' n Γ Δ := by
  induction Δ generalizing Γ with
  | nil => trivial
  | cons A Δ ih => exact ⟨h.1.imp fun _ h => ⟨h.1.ext h', h.2⟩, ih h.2⟩
end

end OwnTheory
