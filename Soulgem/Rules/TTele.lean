module

public import Soulgem.Rules.TBase

/-! Telescopes, lists of arguments as typed substitutions, and application of telescope abstractions. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj

/-! ### Typing -/

section
variable {E : Sig} {n : Nat}

/-- Types checked one after the other. -/
theorem teleOK_of {Γ : Ctx} {Δ : Tele} (h : ∀ (q : Nat) (A : Term), Δ[q]? = some A → IsTel E n Γ (Δ.take q) → ∃ l, J E n ((Δ.take q).reverse ++ Γ) A A (.sort l)) :
    IsTel E n Γ Δ := by
  have : ∀ q, IsTel E n Γ (Δ.take q) := fun q => by
    induction q with
    | zero => trivial
    | succ q ih =>
      rw [List.take_add_one]
      cases hA : Δ[q]? with
      | none => simpa [hA] using ih
      | some A => exact IsTel.append.2 ⟨ih, h q A hA ih, trivial⟩
  have := this Δ.length; rwa [List.take_length] at this

variable (hE : ClosedEnv E)
include hE

theorem _root_.Inj.SubEq.upn {Δ : Tele} : ∀ {σ : Nat → Term} {Γ Θ : Ctx}, SubEq E n Γ Θ σ σ → IsTel E n Θ Δ →
    IsTel E n Γ (telS σ Δ) ∧ SubEq E n ((telS σ Δ).reverse ++ Γ) (Δ.reverse ++ Θ) (upn Δ.length σ) (upn Δ.length σ) := by
  induction Δ with
  | nil => exact fun h _ => ⟨trivial, h⟩
  | cons A Δ ih =>
    intro σ Γ Θ h h'
    obtain ⟨l, h1⟩ := h'.1
    have h2 := h1.subst hE h
    obtain ⟨h3, h4⟩ := ih (h.up hE h2 h2) h'.2
    rw [upn_succ] at h4
    simp only [telS, rev_cons]
    exact ⟨⟨⟨_, h2⟩, h3⟩, h4⟩

omit hE in
theorem _root_.Inj.SubEq.drop {Γ : Ctx} {Δ Θ : Ctx} {τ : Nat → Term} (h : SubEq E n Γ (Δ ++ Θ) τ τ) : SubEq E n Γ Θ (fun i => τ (i + Δ.length)) (fun i => τ (i + Δ.length)) := by
  have h1 : ∀ i A, Θ[i]? = some A → J E n Γ (τ (i + Δ.length)) (τ (i + Δ.length)) ((A.shift (i + 1) 0).subst fun i => τ (i + Δ.length)) := fun i A hA => by
    have := h.left (i + Δ.length) A (by rw [List.getElem?_append_right (by omega)]; simpa using hA)
    rw [shift0_subst] at this ⊢
    simpa only [show ∀ j, j + (i + 1) + Δ.length = j + (i + Δ.length + 1) by intro j; omega] using this
  exact ⟨h.1, h1, h1, h1⟩

theorem _root_.Inj.SubEq.wk {Δ Γ : Ctx} (h : CtxOK E n (Δ ++ Γ)) : SubEq E n (Δ ++ Γ) Γ (wk Δ.length) (wk Δ.length) := (SubEq.id hE h).drop

theorem _root_.Inj.SubEq.cmp {Γ Δ Θ : Ctx} {σ τ : Nat → Term} (h : SubEq E n Δ Θ σ σ) (h' : SubEq E n Γ Δ τ τ) : SubEq E n Γ Θ (LeanRules.Term.cmp σ τ) (LeanRules.Term.cmp σ τ) := by
  have h1 : ∀ i A, Θ[i]? = some A → J E n Γ ((σ i).subst τ) ((σ i).subst τ) ((A.shift (i + 1) 0).subst (LeanRules.Term.cmp σ τ)) := fun i A hA => by
    have := (h.left i A hA).subst hE h'; rwa [subst_cmp] at this
  exact ⟨h'.1, h1, h1, h1⟩

omit hE in
/-- The arguments of a typed application, when their number is known or when the application and the end of the telescope are sorts. -/
theorem Good.args_of (hG : Good E) {Γ : Ctx} (hΓ : CtxOK E n Γ) {Δ : Tele} {B T : Term} {as : List Term} : ∀ {f : Term} {σ : Nat → Term},
    J E n Γ f f ((pis Δ B).subst σ) → J E n Γ (apps f as) (apps f as) T → (as.length = Δ.length ∨ ∃ l l', B = .sort l ∧ T = .sort l') → Args E n Γ σ Δ as as := by
  have hE := hG.ok.closed
  induction as generalizing Δ with
  | nil =>
    intro f σ h h' hl
    cases Δ with
    | nil => trivial
    | cons A Δ =>
      obtain hl | ⟨_, _, rfl, rfl⟩ := hl
      · cases hl
      · obtain ⟨_, h1⟩ := hG.uq hΓ h h' ((h.regular hE hΓ).1.ty nofun); exact (hG.pi_sort hΓ h1).elim
  | cons a as ih =>
    intro f σ h h' hl
    obtain ⟨_, h1⟩ := apps_head hE hΓ (f := .app f a) h'
    obtain ⟨A', B', h2, h3⟩ := h1.app_inv hE hΓ
    obtain ⟨_, h4⟩ := hG.uq hΓ h2 h ((h2.regular hE hΓ).1.ty nofun)
    cases Δ with
    | nil =>
      obtain hl | ⟨_, _, rfl, rfl⟩ := hl
      · cases hl
      · exact (hG.pi_sort hΓ h4).elim
    | cons A Δ =>
      obtain ⟨_, h5⟩ := hG.pi_inj hΓ h4
      have h6 := J.conv h3 h5
      have h7 := J.ap hE hΓ h h6
      rw [up_inst] at h7
      exact ⟨h6, ih h7 h' (hl.imp_left Nat.succ.inj)⟩

omit hE in
theorem Good.args (hG : Good E) {Γ : Ctx} (hΓ : CtxOK E n Γ) {Δ : Tele} {l l' : Level} {as : List Term} {f : Term} {σ : Nat → Term}
    (h : J E n Γ f f ((pis Δ (.sort l)).subst σ)) (h' : J E n Γ (apps f as) (apps f as) (.sort l')) : Args E n Γ σ Δ as as := hG.args_of hΓ h h' (.inr ⟨_, _, rfl, rfl⟩)
end
end TE
