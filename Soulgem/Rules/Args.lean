module

public import Soulgem.Rules.Tel2

/-! Typed arguments for a telescope: iterated application and iterated beta. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)

section
variable {E : Sig} {n : Nat}

theorem CtxOK.cons {Γ : Ctx} {A : Term} (h : ∃ l, J E n Γ A A (.sort l)) (h' : CtxOK E n Γ) : CtxOK E n (A :: Γ) := ⟨h, h'⟩

/-- Equal lists of arguments for the telescope `Δ` under `σ`. -/
def Args (E : Sig) (n : Nat) (Γ : Ctx) : (Nat → Term) → Tele → List Term → List Term → Prop
  | _, [], [], [] => True
  | σ, A :: Δ, a :: as, a' :: as' => J E n Γ a a' (A.subst σ) ∧ Args E n Γ (push a σ) Δ as as'
  | _, _, _, _ => False

theorem Args.length {Γ : Ctx} {Δ : Tele} {as as' : List Term} : ∀ {σ : Nat → Term}, Args E n Γ σ Δ as as' → as.length = Δ.length ∧ as'.length = Δ.length := by
  induction Δ generalizing as as' with
  | nil => intro σ h; cases as <;> cases as' <;> first | exact ⟨rfl, rfl⟩ | exact h.elim
  | cons A Δ ih =>
    intro σ h
    cases as <;> cases as' <;> first | exact h.elim | exact ⟨congrArg (· + 1) (ih h.2).1, congrArg (· + 1) (ih h.2).2⟩

theorem Args.append {Γ : Ctx} {Δ Δ' : Tele} {as as' bs bs' : List Term} : ∀ {σ : Nat → Term}, Args E n Γ σ Δ as as' → Args E n Γ (pushes σ as) Δ' bs bs' →
    Args E n Γ σ (Δ ++ Δ') (as ++ bs) (as' ++ bs') := by
  induction Δ generalizing as as' with
  | nil => intro σ h h'; cases as <;> cases as' <;> first | exact h' | exact h.elim
  | cons A Δ ih => intro σ h h'; cases as <;> cases as' <;> first | exact h.elim | exact ⟨h.1, ih h.2 h'⟩

theorem Args.of {Γ : Ctx} {Δ : Tele} : ∀ {σ : Nat → Term} {as bs : List Term}, as.length = Δ.length → bs.length = Δ.length →
    (∀ (j : Nat) (A a b : Term), Δ[j]? = some A → as[j]? = some a → bs[j]? = some b → J E n Γ a b (A.subst (pushes σ (as.take j)))) → Args E n Γ σ Δ as bs := by
  induction Δ with
  | nil => intro σ as bs h h' _; cases as <;> cases bs <;> first | trivial | cases h | cases h'
  | cons A Δ ih =>
    intro σ as bs h h' h1
    cases as with
    | nil => cases h
    | cons a as =>
    cases bs with
    | nil => cases h'
    | cons b bs => exact ⟨h1 0 A a b rfl rfl rfl, ih (Nat.succ.inj h) (Nat.succ.inj h') fun j B c d hB hc hd => h1 (j + 1) B c d hB (by simpa using hc) (by simpa using hd)⟩

theorem Args.mono {E' : Sig} (hs : E.Le E') {Γ : Ctx} {Δ : Tele} {as as' : List Term} : ∀ {σ : Nat → Term}, Args E n Γ σ Δ as as' → Args E' n Γ σ Δ as as' := by
  induction Δ generalizing as as' with
  | nil => intro σ h; cases as <;> cases as' <;> first | trivial | exact h.elim
  | cons A Δ ih =>
    intro σ h
    cases as <;> cases as' <;> first | exact h.elim | exact ⟨h.1.mono hs, ih h.2⟩

theorem Args.one {Γ : Ctx} {σ : Nat → Term} {A a a' : Term} (h : J E n Γ a a' (A.subst σ)) : Args E n Γ σ [A] [a] [a'] := ⟨h, trivial⟩

theorem SubEq.nil {Γ : Ctx} (h : CtxOK E n Γ) {σ σ' : Nat → Term} : SubEq E n Γ [] σ σ' := ⟨h, nofun, nofun, nofun⟩

theorem IsTel.ctx {Δ : Tele} : ∀ {Γ : Ctx}, CtxOK E n Γ → IsTel E n Γ Δ → CtxOK E n (Δ.reverse ++ Γ) := by
  induction Δ with
  | nil => exact fun h _ => h
  | cons A Δ ih => intro Γ h ⟨hA, hΔ⟩; rw [rev_cons]; exact ih (show CtxOK E n (A :: Γ) from ⟨hA, h⟩) hΔ

variable (hE : ClosedEnv E)
include hE

theorem apps_head {Γ : Ctx} (hΓ : CtxOK E n Γ) {as : List Term} : ∀ {f T : Term}, J E n Γ (apps f as) (apps f as) T → ∃ T', J E n Γ f f T' := by
  induction as with
  | nil => exact fun h => ⟨_, h⟩
  | cons a as ih =>
    intro f T h
    obtain ⟨_, h1⟩ := ih h
    obtain ⟨_, _, h2, _⟩ := h1.app_inv hE hΓ
    exact ⟨_, h2⟩

omit hE in
theorem lams_ty {Δ : Tele} {b b' B : Term} : ∀ {Γ : Ctx}, IsTel E n Γ Δ → (∃ l, J E n (Δ.reverse ++ Γ) B B (.sort l)) → J E n (Δ.reverse ++ Γ) b b' B → J E n Γ (lams Δ b) (lams Δ b') (pis Δ B) := by
  induction Δ with
  | nil => exact fun _ _ h => h
  | cons A Δ ih =>
    intro Γ h hB h'
    rw [rev_cons] at h' hB
    have h1 := ih h.2 hB h'
    obtain ⟨_, h2⟩ := hB.elim fun _ hB => IsTel.pis h.2 hB
    exact .lam h.1.choose_spec h.1.choose_spec h2 h1

theorem pis_inv {Δ : Tele} {B e T : Term} : ∀ {Γ : Ctx}, CtxOK E n Γ → J E n Γ (pis Δ B) e T → (Δ = [] → ∃ l, J E n Γ B B (.sort l)) →
    IsTel E n Γ Δ ∧ ∃ l, J E n (Δ.reverse ++ Γ) B B (.sort l) := by
  induction Δ generalizing e T with
  | nil => exact fun _ _ h => ⟨trivial, h rfl⟩
  | cons A Δ ih =>
    intro Γ hΓ h _
    obtain ⟨l, l', h1, h2⟩ := J.pi_inv hE hΓ h
    have h3 : CtxOK E n (A :: Γ) := ⟨⟨_, h1⟩, hΓ⟩
    obtain ⟨h4, h5⟩ := ih h3 h2 fun h => by subst h; exact ⟨_, h2⟩
    rw [rev_cons]; exact ⟨⟨⟨_, h1⟩, h4⟩, h5⟩

omit hE in
theorem SubEq.pushes {Γ : Ctx} {Δ : Tele} {as : List Term} : ∀ {σ : Nat → Term} {Θ : Ctx}, SubEq E n Γ Θ σ σ → Args E n Γ σ Δ as as →
    SubEq E n Γ (Δ.reverse ++ Θ) (pushes σ as) (pushes σ as) := by
  induction Δ generalizing as with
  | nil => intro σ Θ h h'; cases as <;> first | exact h | exact h'.elim
  | cons A Δ ih =>
    intro σ Θ h h'
    cases as with
    | nil => exact h'.elim
    | cons a as => rw [rev_cons]; exact ih (σ := push a σ) (h.snoc h'.1 h'.1 h'.1) h'.2

omit hE in
/-- The values of a typed substitution are arguments. -/
theorem SubEq.args {Γ : Ctx} {Δ : Tele} {Θ : Ctx} : ∀ {τ : Nat → Term}, SubEq E n Γ (Δ.reverse ++ Θ) τ τ →
    Args E n Γ (fun i => τ (i + Δ.length)) Δ (lst τ Δ.length) (lst τ Δ.length) := by
  induction Δ generalizing Θ with
  | nil => exact fun _ => trivial
  | cons A Δ ih =>
    intro τ h
    rw [List.length_cons, lst_succ]
    rw [rev_cons] at h
    have h1 := h.left Δ.length A (by rw [List.getElem?_append_right (by simp)]; simp)
    refine ⟨?_, ?_⟩
    · rwa [shift0_subst] at h1
    · have := ih h
      rwa [show push (τ Δ.length) (fun i => τ (i + (Δ.length + 1))) = fun i => τ (i + Δ.length) from funext fun i => by cases i with
        | zero => simp [push]
        | succ i => simp only [push]; congr 1; omega]

theorem apps_ty {Γ : Ctx} (hΓ : CtxOK E n Γ) {Δ : Tele} {B : Term} {as as' : List Term} : ∀ {f f' : Term} {σ : Nat → Term}, J E n Γ f f' ((pis Δ B).subst σ) →
    Args E n Γ σ Δ as as' → J E n Γ (apps f as) (apps f' as') (B.subst (pushes σ as)) := by
  induction Δ generalizing as as' with
  | nil => intro f f' σ h h'; cases as <;> cases as' <;> first | exact h | exact h'.elim
  | cons A Δ ih =>
    intro f f' σ h h'
    cases as with
    | nil => cases as' <;> exact h'.elim
    | cons a as =>
      cases as' with
      | nil => exact h'.elim
      | cons a' as' =>
        have h1 := J.ap hE hΓ h h'.1
        rw [up_inst] at h1
        exact ih (σ := push a σ) h1 h'.2

/-- Application to the values of a substitution. -/
theorem apps_lst {Γ Θ : Ctx} {Δ : Tele} {B f f' : Term} {τ : Nat → Term} (hτ : SubEq E n Γ (Δ.reverse ++ Θ) τ τ)
    (h : J E n Γ f f' ((pis Δ B).subst fun i => τ (i + Δ.length))) : J E n Γ (apps f (lst τ Δ.length)) (apps f' (lst τ Δ.length)) (B.subst τ) := by
  have := apps_ty hE hτ.1 h hτ.args
  rwa [pushes_lst] at this

/-- Applying the abstraction of a telescope. -/
theorem lams_beta {Γ : Ctx} {Δ : Tele} {b B : Term} {as : List Term} : ∀ {σ : Nat → Term} {Θ : Ctx}, SubEq E n Γ Θ σ σ → IsTel E n Θ Δ → (∃ l, J E n (Δ.reverse ++ Θ) B B (.sort l)) →
    J E n (Δ.reverse ++ Θ) b b B → Args E n Γ σ Δ as as → J E n Γ (apps ((lams Δ b).subst σ) as) (b.subst (pushes σ as)) (B.subst (pushes σ as)) := by
  induction Δ generalizing as with
  | nil => intro σ Θ hs _ _ hb h; cases as <;> first | exact hb.subst hE hs | exact h.elim
  | cons A Δ ih =>
    intro σ Θ hs hΔ hC hb h
    cases as with
    | nil => exact h.elim
    | cons a as =>
      rw [rev_cons] at hb hC
      obtain ⟨l, hA⟩ := hΔ.1
      have hb1 := lams_ty hΔ.2 hC hb
      obtain ⟨_, hB⟩ := hC.elim fun _ hC => IsTel.pis hΔ.2 hC
      have hA' := hA.subst hE hs
      have hs' := hs.up hE hA' hA'
      have h1 := J.beta hA' (hB.subst hE hs') (hb1.subst hE hs') h.1
      rw [up_inst, up_inst] at h1
      exact .trans (apps_ty hE hs.1 (Δ := Δ) (σ := push a σ) h1 h.2) (ih (σ := push a σ) (hs.snoc h.1 h.1 h.1) hΔ.2 hC hb h.2)

/-- A closed function at the variables of its telescope. -/
theorem J.vars {Δ : Tele} {f f' C : Term} (hΔ : IsTel E n [] Δ) (hf : J E n [] f f' (pis Δ C)) : J E n Δ.reverse (apps f (vars Δ.length 0)) (apps f' (vars Δ.length 0)) C := by
  have h0 := List.append_nil Δ.reverse
  have h1 := apps_lst hE (Θ := []) (τ := .var) (B := C) (by rw [h0]; exact .id hE (h0 ▸ hΔ.ctx trivial)) (Below.closed (hf.free hE).2.2 _ ▸ hf.anywhere hE)
  rwa [subst_var] at h1

theorem J.beta_vars {Δ : Tele} {b C : Term} {l : Level} (hΔ : IsTel E n [] Δ) (hC : J E n Δ.reverse C C (.sort l)) (hb : J E n Δ.reverse b b C) :
    J E n Δ.reverse (apps (lams Δ b) (LeanRules.vars Δ.length 0)) b C := by
  have h0 := List.append_nil Δ.reverse
  have hc : CtxOK E n Δ.reverse := h0 ▸ hΔ.ctx trivial
  have hC' : J E n (Δ.reverse ++ []) C C (.sort l) := by rwa [h0]
  have hb' : J E n (Δ.reverse ++ []) b b C := by rwa [h0]
  have h1 := lams_beta hE (.nil hc) hΔ ⟨_, hC'⟩ hb' (SubEq.args (Θ := []) (by rw [h0]; exact .id hE hc))
  rwa [pushes_lst (τ := .var), subst_var, subst_var, Below.closed ((lams_ty hΔ ⟨_, hC'⟩ hb').free hE).1] at h1

end
end Inj
