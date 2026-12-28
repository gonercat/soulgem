module

public import Soulgem.Rules.Truth.ContainerSyn

/-! Composition of substitutions. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)

/-- The arguments `As` for the variables above `p` local ones. -/
def atσ (As : List Term) (p : Nat) (t : Term) : Term := t.subst (upn p (pushes .var As))

theorem instAt_atσ {ls : List Level} {Ds : List Term} {p : Nat} {t : Term} : instAt ls Ds p t = atσ Ds p (t.instL ls) := instAt_eq

/-- Arguments for the inner variables, then for the outer ones. -/
theorem atσ_atσ {As Bs : List Term} {p : Nat} {t : Term} : atσ As p (atσ Bs p t) = atσ (As ++ Bs.map (·.subst (pushes .var As))) p t := by
  rw [atσ, atσ, subst_cmp, cmp_upn, pushes_cmp, atσ, pushes_append]; rfl

theorem close_atσ {B : Block} {p : Nat} {A : Term} : B.close p A = atσ (B.fams.map fun f => f.at B f.name) p A := by
  rw [Block.close, atσ]
  refine subst_congr fun i => ?_
  rw [upn_pushes_eq]
  grind

end OwnTheory
