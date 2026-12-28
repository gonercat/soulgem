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

/-! ### Syntax -/

/-- A telescope under a substitution. -/
def telS (σ : Nat → Term) : Tele → Tele
  | [] => []
  | A :: Δ => A.subst σ :: telS (up σ) Δ

/-- Composition: first `σ`, then `τ`. -/
def cmp (σ τ : Nat → Term) : Nat → Term := fun i => (σ i).subst τ

theorem vars_eq {k m : Nat} : vars k m = lst (wk m) k := rfl
theorem shift_wk {t : Term} {k : Nat} : t.shift k 0 = t.subst (wk k) := by rw [shift_eq_subst]; rfl
theorem subst_cmp {t : Term} {σ τ : Nat → Term} : (t.subst σ).subst τ = t.subst (cmp σ τ) := subst_subst

/-- A substitution under `k` binders is determined by its values. -/
theorem upn_ext {k : Nat} {σ τ : Nat → Term} (h : ∀ i, i < k → τ i = .var i) (h' : ∀ i, τ (i + k) = (σ i).shift k 0) : upn k σ = τ := by
  funext i
  by_cases hi : i < k
  · rw [upn_lt hi, h i hi]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
    rw [upn_ge, h']

theorem telS_length {Δ : Tele} : ∀ {σ : Nat → Term}, (telS σ Δ).length = Δ.length := by
  induction Δ with
  | nil => exact rfl
  | cons A Δ ih => exact congrArg (· + 1) ih

theorem telS_get {Δ : Tele} : ∀ {σ : Nat → Term} {i : Nat}, (telS σ Δ)[i]? = Δ[i]?.map (·.subst (upn i σ)) := by
  induction Δ with
  | nil => intro σ i; rfl
  | cons A Δ ih =>
    intro σ i
    cases i with
    | zero => rfl
    | succ i => simp only [telS, List.getElem?_cons_succ, ih, upn_succ]; rfl

theorem telS_append {Δ Δ' : Tele} : ∀ {σ : Nat → Term}, telS σ (Δ ++ Δ') = telS σ Δ ++ telS (upn Δ.length σ) Δ' := by
  induction Δ with
  | nil => exact rfl
  | cons A Δ ih => intro σ; simp only [List.cons_append, telS, ih, List.length_cons, upn, upn_succ]

theorem telS_telS {Δ : Tele} : ∀ {σ τ : Nat → Term}, telS τ (telS σ Δ) = telS (cmp σ τ) Δ := by
  induction Δ with
  | nil => exact rfl
  | cons A Δ ih =>
    intro σ τ
    simp only [telS, subst_cmp, ih]
    congr 2; funext i; cases i with
    | zero => rfl
    | succ i => exact shift_up

theorem telS_mapIdx {Δ : Tele} {f : Nat → Term → Term} : ∀ {σ : Nat → Term}, (∀ i (A : Term), Δ[i]? = some A → f i A = A.subst (upn i σ)) → Δ.mapIdx f = telS σ Δ := by
  induction Δ generalizing f with
  | nil => exact fun _ => rfl
  | cons A Δ ih =>
    intro σ h
    rw [List.mapIdx_cons, h 0 A rfl]
    exact congrArg _ (ih fun i B hB => by rw [upn_succ]; exact h (i + 1) B hB)

theorem pis_subst {Δ : Tele} {B : Term} {σ : Nat → Term} : (pis Δ B).subst σ = pis (telS σ Δ) (B.subst (upn Δ.length σ)) := by
  rw [subst_pis, telS_mapIdx fun _ _ _ => rfl]

theorem shift_upn {t : Term} {m k : Nat} : t.shift m k = t.subst (upn k (wk m)) := by
  rw [shift_eq_subst]
  congr 1
  refine (upn_ext (fun i hi => ite_eq_left hi) fun i => ?_).symm
  simp only [wk, Term.shift, Nat.not_lt_zero, ite_false]
  rw [ite_eq_right (by omega)]; congr 1; omega

theorem tele_shift {Δ : Tele} {m : Nat} : Tele.shift Δ m 0 = telS (wk m) Δ :=
  telS_mapIdx fun i A _ => by rw [Nat.zero_add, shift_upn]

theorem lst_length {τ : Nat → Term} {k : Nat} : (lst τ k).length = k := by simp [lst]

theorem lst_add {τ : Nat → Term} {k m : Nat} : lst τ (k + m) = lst (fun i => τ (i + m)) k ++ lst τ m := by
  induction k with
  | zero => simp [lst]
  | succ k ih => rw [show k + 1 + m = (k + m) + 1 by omega, lst_succ, ih, lst_succ]; rfl

theorem lst_subst {τ σ : Nat → Term} {k : Nat} : (lst τ k).map (·.subst σ) = lst (cmp τ σ) k := by simp only [lst, List.map_map]; rfl

theorem lst_congr {τ σ : Nat → Term} {k : Nat} (h : ∀ i, i < k → τ i = σ i) : lst τ k = lst σ k :=
  List.map_congr_left fun i hi => h i (by simpa using hi)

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

theorem _root_.Inj.SubEq.cmp {Γ Δ Θ : Ctx} {σ τ : Nat → Term} (h : SubEq E n Δ Θ σ σ) (h' : SubEq E n Γ Δ τ τ) : SubEq E n Γ Θ (TE.cmp σ τ) (TE.cmp σ τ) := by
  have h1 : ∀ i A, Θ[i]? = some A → J E n Γ ((σ i).subst τ) ((σ i).subst τ) ((A.shift (i + 1) 0).subst (TE.cmp σ τ)) := fun i A hA => by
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
