module

public import Soulgem.Rules.Map

/-! Contexts, and what a typed term says of its parts. No fact about an environment but that it is closed. -/

@[expose] public section

set_option autoImplicit false

namespace Needs

open LeanRules LeanRules.Term OwnTheory

variable {E : Env} {n : Nat} {Γ : Ctx}

theorem pi_inv' {e T A B : Term} : HasType E n Γ e T → e = .pi A B → IsType E n Γ A ∧ IsType E n (A :: Γ) B
  | .pi hA hB, h => by cases h; exact ⟨⟨_, hA⟩, _, hB⟩
  | .conv h _, e => pi_inv' h e

theorem app_ty {e T f a : Term} : HasType E n Γ e T → e = .app f a → ∃ A B, HasType E n Γ f (.pi A B) ∧ HasType E n Γ a A
  | .app hf ha, e => by cases e; exact ⟨_, _, hf, ha⟩
  | .conv h _, e => app_ty h e

theorem apps_type {f : Term} : ∀ {as : List Term} {T : Term}, HasType E n Γ (apps f as) T → (∃ T', HasType E n Γ f T') ∧ ∀ a ∈ as, ∃ A, HasType E n Γ a A
  | [], T, h => ⟨⟨T, h⟩, nofun⟩
  | a :: as, _, h => by
    obtain ⟨⟨_, h⟩, h1⟩ := apps_type (as := as) h
    obtain ⟨_, _, h, h2⟩ := app_ty h rfl
    exact ⟨⟨_, h⟩, List.forall_mem_cons.2 ⟨⟨_, h2⟩, h1⟩⟩

end Needs
