module

public import Soulgem.Rules.LeanRules

/-! A nested family has the name of the family that it is an instance of. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules.Block
open Term
open Lean (Name)

/-- An application of a constant, with the constant's name. -/
theorem at_spine (f : Family) (B : Block) (c : Name) : ∃ ls, (f.at B c).spine.1 = const c ls := by
  have h (as : List Term) (t : Term) : (apps t as).spine.1 = t.spine.1 := by
    induction as generalizing t with
    | nil => rfl
    | cons a as ih => exact ih _
  rw [Family.at]
  split <;> exact ⟨_, h _ _⟩

theorem spine_const {t t' : Term} (h : t.EqUpToLevels t') {c c' : Name} {ls ls' : List Level}
    (h1 : t.spine.1 = const c ls) (h2 : t'.spine.1 = const c' ls') : c = c' := by
  induction t generalizing t' with
  | app _ _ ih => cases t' <;> first | exact h.elim | exact ih h.1 h1 h2
  | const => cases t' <;> first | exact h.elim | (cases h1; cases h2; exact h.1)
  | _ => cases h1

theorem spine_inst {t : Term} {c : Name} {ls us : List Level} {σ : Nat → Term} (h : t.spine.1 = const c ls) :
    ∃ ls', ((t.instL us).subst σ).spine.1 = const c ls' := by
  induction t with
  | app _ _ ih => exact ih h
  | const => cases h; exact ⟨_, rfl⟩
  | _ => cases h

theorem Instance.name {B B₀ : Block} {ls : List Level} {Ds : List Term} {f g : Family}
    (h : B.Instance B₀ ls Ds f g) : f.name = g.name := by
  obtain ⟨_, h1⟩ := at_spine f B f.name
  obtain ⟨_, h2⟩ := at_spine g B₀ g.name
  obtain ⟨_, h3⟩ := spine_inst (us := ls) h2
  exact spine_const h.type h1 h3

end LeanRules.Block
