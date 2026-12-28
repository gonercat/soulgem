module

public import Soulgem.Rules.Connect.Generated

/-! An environment may be exchanged for one whose constants have equal types and whose equations hold. -/

@[expose] public section

set_option autoImplicit false

namespace Laws

open LeanRules LeanRules.Term OwnTheory Needs

variable {o : Bool} {S E : Env} {n : Nat}

structure Swaps (S E : Env) : Prop where
  consts : ∀ c ∈ S.consts, ∃ c' ∈ E.consts, c'.name = c.name ∧ c'.univs = c.univs ∧ DefEq E c.univs [] c'.type c.type
  eqns : ∀ q ∈ S.eqns, DefEq E q.univs [] q.lhs q.rhs
  projections : ∀ p ∈ S.projections, p ∈ E.projections
  proofProjections : ∀ p ∈ S.proofProjections, ∃ p' ∈ E.proofProjections, SameProjection p p'

/-- An equation of closed terms holds at all levels in every context. -/
theorem defEq_at (hE : Env.WF o E) {k : Nat} {Γ : Ctx} {t u : Term} {ls : List Level} (h : DefEq E k [] t u) (h1 : ls.length = k) (h2 : ∀ l ∈ ls, l.Scoped n) :
    DefEq E n Γ (t.instL ls) (u.instL ls) := by
  have := defEq_subst (Δ := Γ) hE.closed.sig (σ := .var) maps_nil (hE.eq_instL .nil h1 h2 h)
  rwa [subst_var, subst_var] at this

theorem Swaps.into (hE : Env.WF o E) (s : Swaps S E) : Into S E where
  const c hc _ _ _ h1 h2 := by
    obtain ⟨c', h3, h4, h5, h6⟩ := s.consts c hc
    rw [← h4]; exact .conv (.const h3 (h1.trans h5.symm) h2) (defEq_at hE h6 h1 h2)
  eqn q hq := defEq_at hE (s.eqns q hq)
  proj := s.projections
  prf := s.proofProjections

end Laws
