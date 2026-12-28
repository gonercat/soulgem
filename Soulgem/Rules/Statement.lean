module

public import Soulgem.Rules.LeanRules

/-! What a well-formed environment has to add: typed constants, equations with one type for both sides, typed families of projections.
Stated in the terms of `LeanRules.lean`. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules

open Term

/-- `as` fit the function type `T` one by one, and `R` is the type that is left. -/
inductive Args (E : Env) (n : Nat) (Γ : Ctx) : Term → List Term → Term → Prop
  | nil {T} : Args E n Γ T [] T
  | cons {A B a as R} : HasType E n Γ a A → Args E n Γ (B.inst a) as R → Args E n Γ (.pi A B) (a :: as) R

/-- One telescope `Θ` for both sides and one type `R` below it. -/
structure EqnTyped (E : Env) (q : Eqn) : Prop where
  sides : ∃ Θ l r R, q.lhs = lams Θ l ∧ q.rhs = lams Θ r ∧ (∀ A b, l ≠ .lam A b) ∧ IsTele E q.univs [] Θ ∧ IsType E q.univs Θ.reverse R ∧
    HasType E q.univs Θ.reverse l R ∧ HasType E q.univs Θ.reverse r R ∧
    -- a left side with a constant at its head: the arguments fit the type of the constant, and use up its binders
    ∀ c ∈ E.consts, ∀ ls ts, l = apps (.const c.name ls) ts →
      ls.length = c.univs ∧ (∀ u ∈ ls, u.Scoped q.univs) ∧ (∃ Ξ S, c.type = pis Ξ S ∧ Ξ.length = ts.length) ∧ Args E q.univs Θ.reverse (c.type.instL ls) ts R

structure Adds (E : Env) : Prop where
  const : ∀ c ∈ E.consts, IsType E c.univs [] c.type
  levels : ∀ c ∈ E.consts, ∀ n ls ls', ls.length = c.univs → ls'.length = c.univs → (∀ l ∈ ls, l.Scoped n) → (∀ l ∈ ls', l.Scoped n) →
    LevelsEquiv ls ls' → DefEq E n [] (c.type.instL ls) (c.type.instL ls')
  eqn : ∀ q ∈ E.eqns, EqnTyped E q
  /-- The type of a projection is a family over the parameters and the structure. Its level is not above that of the block, and it stays
  equal at equal levels. -/
  proj : ∀ B, .induct B ∈ E → ∀ p ∈ B.projections, ∃ Θ C l, p.type = lams Θ C ∧ Θ.length = B.params.length + 1 ∧ IsTele E B.univs [] Θ ∧
    HasType E B.univs Θ.reverse C (.sort l) ∧ l.LE B.level ∧ ∀ n ls ls', ls.length = B.univs → ls'.length = B.univs → (∀ u ∈ ls, u.Scoped n) →
    (∀ u ∈ ls', u.Scoped n) → LevelsEquiv ls ls' → DefEq E n (Θ.map (·.instL ls)).reverse (C.instL ls) (C.instL ls')

/-- The statement that is asked for. -/
def AddsTyped : Prop := ∀ o E, Env.WF o E → Adds E

end LeanRules
