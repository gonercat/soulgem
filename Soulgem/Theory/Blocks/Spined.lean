module

public import Soulgem.Theory.Blocks.Values

/-! The arguments of a typed application of a closed term. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ ℓ' n m : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

theorem Ctx.args_closed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (Θ : Ctx ζ ℓ 0 m) :
    ∀ {f X : Expr ζ ℓ n} {T : Expr ζ ℓ m} {xs : Subst ζ ℓ m n}, E[Γ] ⊢ f : (Θ.pi T).wkClosed → E[Γ] ⊢ f.apps xs : X →
      (E[Γ] ⊢ xs ⊣ Θ) ∧ E[Γ] ⊢ f.apps xs : T.subst xs := by
  induction Θ with
  | nil =>
    intro f X T xs hf _
    refine ⟨fun v => v.elim0, ?_⟩
    rw [Expr.apps_zero, show T.subst xs = T.wkClosed from Expr.subst_closed ..]
    exact hf
  | @snoc m Θ A ih =>
    intro f X T xs hf h
    rw [Expr.apps_last] at h ⊢
    obtain ⟨C, D, h1, h2, _⟩ := h.app_inv
    obtain ⟨h3, h4⟩ := ih (T := .forallE A T) (xs := fun i => xs i.castSucc) hf h1
    have h5 := (Defeq.uniqTy hE hΓ h1 h4).forallE_inj hE hΓ
    have h6 := h5.1.conv h2
    have e (B : Expr ζ ℓ m) : B.wk.subst xs = B.subst fun i => xs i.castSucc := by
      conv_lhs => rw [← Subst.extend_wk_comp xs]
      exact Expr.wk_subst_extend _ _ _
    refine ⟨fun v => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) v
      · rw [Ctx.get_last, e]; exact h6
      · rw [Ctx.get_castSucc, e]; exact h3 i
    · have h7 := h4.app h6
      rw [Expr.inst_subst_lift] at h7
      convert h7 using 2
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact (Subst.extend_last ..).symm
      · simp [Subst.extend]

theorem Head.ind_of_apps (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {us : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n} {is X}
    (h : E[Γ] ⊢ (η.formerTerm E s){us}.wkClosed.apps (Fin.append ps is) : X) :
    E[Γ] ⊢ (η.formerTerm E s){us}.wkClosed.apps (Fin.append ps is) ≡ .ind η s us ps is : X := by
  have h1 := ((η.formerTerm_typed hE s).instLevel us).wkClosed (Γ := Γ)
  rw [Ctx.pi_instL] at h1
  obtain ⟨h2, h3⟩ := Ctx.args_closed hE hΓ _ h1 h
  obtain ⟨hp, hx⟩ := ((E.get η).block.forall_argSubst us (Defeq E Γ)).mp h2
  have hi := Defeq.indDF (a₁ := ⟨η, us, ps⟩) (a₂ := ⟨η, us, ps⟩) (s := s) rfl rfl hp hx
  exact (Head.ind_value hE hΓ hi).retype hE hΓ h

end Metalean
