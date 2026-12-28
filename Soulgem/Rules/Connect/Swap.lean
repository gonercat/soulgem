module

public import Soulgem.Rules.Connect.Generated

/-! An environment may be exchanged for one whose constants have equal types and whose equations hold. -/

@[expose] public section

set_option autoImplicit false

namespace Laws

open LeanRules LeanRules.Term OwnTheory Needs

variable {S E : Env} {n : Nat}

/-- Projections that differ in how the levels of their proofs are spelled. -/
def SameProjection (p p' : ProofProjection) : Prop :=
  { p' with proofs := [] } = { p with proofs := [] } ∧ ∀ ls, (∀ l ∈ p.proofs, (l.inst ls).AlwaysProp) → ∀ l ∈ p'.proofs, (l.inst ls).AlwaysProp

structure Swaps (S E : Env) : Prop where
  consts : ∀ c ∈ S.consts, ∃ c' ∈ E.consts, c'.name = c.name ∧ c'.univs = c.univs ∧ DefEq E c.univs [] c'.type c.type
  eqns : ∀ q ∈ S.eqns, DefEq E q.univs [] q.lhs q.rhs
  projections : ∀ p ∈ S.projections, p ∈ E.projections
  proofProjections : ∀ p ∈ S.proofProjections, ∃ p' ∈ E.proofProjections, SameProjection p p'

/-- An equation of closed terms holds at all levels in every context. -/
theorem defEq_at (K : ClosedEnv E) (hE : ScopedEnv E) {k : Nat} {Γ : Ctx} {t u : Term} {ls : List Level} (h : DefEq E k [] t u) (h1 : ls.length = k) (h2 : ∀ l ∈ ls, l.Scoped n) :
    DefEq E n Γ (t.instL ls) (u.instL ls) := by
  have := defEq_subst (Δ := Γ) K.sig (σ := .var) maps_nil (defEq_instL hE h1 h2 ctxCnt_nil h)
  rwa [subst_var, subst_var] at this

section
variable (K : ClosedEnv E) (hE : ScopedEnv E) (s : Swaps S E)
include K hE s

mutual

theorem hasType_swap {Γ : Ctx} {e A : Term} : HasType S n Γ e A → HasType E n Γ e A
  | .var h => .var h
  | .sort h => .sort h
  | .const h h1 h2 => by
    obtain ⟨c', h3, h4, h5, h6⟩ := s.consts _ h
    rw [← h4]
    exact .conv (.const h3 (h1.trans h5.symm) h2) (defEq_at K hE h6 h1 h2)
  | .app hf ha => .app (hasType_swap hf) (hasType_swap ha)
  | .lam hA hb => .lam (hasType_swap hA) (hasType_swap hb)
  | .pi hA hB => .pi (hasType_swap hA) (hasType_swap hB)
  | .letE hA he hb => .letE (hasType_swap hA) (hasType_swap he) (hasType_swap hb)
  | .proj hp h => .proj (s.projections _ hp) (hasType_swap h)
  | .proofProj hp h0 h1 h => by
    obtain ⟨_, hp', e, he⟩ := s.proofProjections _ hp
    obtain ⟨e1, e2, -, e3, e4, -⟩ := (ProofProjection.mk.injEq ..).mp e
    have := HasType.proofProj hp' (he _ h0) (e3 ▸ e4 ▸ hasType_swap h1) (e1 ▸ hasType_swap h)
    rwa [e1, e2, e3] at this
  | .lit h => .lit (hasType_swap h)
  | .conv h h' => .conv (hasType_swap h) (defEq_swap h')

theorem defEq_swap {Γ : Ctx} {e e' : Term} : DefEq S n Γ e e' → DefEq E n Γ e e'
  | .refl h => .refl (hasType_swap h)
  | .symm h => .symm (defEq_swap h)
  | .trans h h' => .trans (defEq_swap h) (defEq_swap h')
  | .sort h h' e => .sort h h' e
  | .const h h' e => .const (hasType_swap h) (hasType_swap h') e
  | .app hf hf' h ha ha' h' => .app (hasType_swap hf) (hasType_swap hf') (defEq_swap h) (hasType_swap ha) (hasType_swap ha') (defEq_swap h')
  | .lam hA h h' => .lam (hasType_swap hA) (defEq_swap h) (defEq_swap h')
  | .pi hA h hB h' => .pi (hasType_swap hA) (defEq_swap h) (hasType_swap hB) (defEq_swap h')
  | .proj h h' e => .proj (hasType_swap h) (hasType_swap h') (defEq_swap e)
  | .beta hb ha => .beta (hasType_swap hb) (hasType_swap ha)
  | .eta h => .eta (hasType_swap h)
  | .proofIrrel hP h h' => .proofIrrel (hasType_swap hP) (hasType_swap h) (hasType_swap h')
  | .zeta hA he hb => .zeta (hasType_swap hA) (hasType_swap he) (hasType_swap hb)
  | .lit h => .lit (hasType_swap h)
  | .eqn hq h1 h2 => defEq_at K hE (s.eqns _ hq) h1 h2

end
end

end Laws
