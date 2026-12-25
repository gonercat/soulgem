/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Injectivity.Block
public import Metalean.Injectivity.Approximation

@[expose] public section

/-! Type formers: the code of a type contains the codes of the formers of its block, so equal formers are shown
to have equal values by induction on the approximation of the evaluator. -/

namespace Metalean

open OmegaCompletePartialOrder Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m}

theorem Judgment.id (hΓ : E[Γ] ⊢ ok) (v : Var m) :
    Judgment E Δ Γ (Subst.id v) (Subst.id v) ((Γ.get v).subst Subst.id) := by
  have ⟨_, ht⟩ := hΓ.get v
  rw [Expr.subst_id]
  exact .var ht

theorem Context.lam_congr {p : Nat} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ p (p + k)}
    {ψ₁ ψ₂ : Subst ζ ℓ p m} {b₁ b₂ B : Expr ζ ℓ (m + k)}
    (h : Context E Δ (Θ ++ Ξ))
    (hp : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁))
    (hb : Judgment E Δ (Γ ++ Ξ.substN ψ₁ k) b₁ b₂ B) :
    Judgment E Δ Γ ((Ξ.substN ψ₁ k).lam b₁) ((Ξ.substN ψ₂ k).lam b₂)
      ((Ξ.substN ψ₁ k).pi B) := by
  induction Ξ using Tele.addInduction with
  | nil => exact hb
  | snoc k Ξ t ih =>
    have .snoc h ⟨u, ht⟩ := h
    have hw : TeleWF E (fun _ => True) Θ Ξ := by
      simpa using (Context.wf h).teleWF.of_append.2
    have jt := ht.substitution_congr h (Judgment.liftN hw hp)
    have ⟨_, hB⟩ := hb.eq.regular
    exact ih h (jt.lambda hB (jt.eq.snocConv hB) hb (jt.eq.snocConv hb.eq))

theorem Context.approximates_lam {p : Nat} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ p (p + k)}
    {ψ₁ ψ₂ : Subst ζ ℓ p m} {b₁ b₂ : Expr ζ ℓ (m + k)} {r : Evaluation ζ ℓ n}
    (h : Context E Δ (Θ ++ Ξ)) (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hp : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁))
    (hb : Approximates E Δ r (Γ ++ Ξ.substN ψ₁ k) b₁ b₂) :
    Approximates E Δ r Γ ((Ξ.substN ψ₁ k).lam b₁) ((Ξ.substN ψ₂ k).lam b₂) := by
  induction Ξ using Tele.addInduction with
  | nil => exact hb
  | snoc k Ξ t ih =>
    have .snoc h ⟨_, ht⟩ := h
    have hw : TeleWF E (fun _ => True) Θ Ξ := by
      simpa using (Context.wf h).teleWF.of_append.2
    have jt := ht.substitution_congr h (Judgment.liftN hw hp)
    exact ih h (Approximates.lambda hr he jt.left jt hb)

structure IndArgsJudgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m)
    (a₁ a₂ : IndArgs ζ ℓ m ι) : Prop where
  head : a₁.head = a₂.head
  levels : a₁.levels = a₂.levels
  params : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p) ((a₁.block E).paramType a₁.levels a₁.params p)

namespace IndArgsJudgment

theorem left (h : IndArgsJudgment E Δ Γ a₁ a₂) : IndArgsJudgment E Δ Γ a₁ a₁ :=
  ⟨rfl, rfl, fun p => (h.params p).left⟩

theorem eq (h : IndArgsJudgment E Δ Γ a₁ a₂) : IndArgsEq E Γ a₁ a₂ :=
  ⟨h.head, h.levels, fun p => (h.params p).eq⟩

theorem wkN {Ξ : Ctx ζ ℓ m (m + k)} (h : IndArgsJudgment E Δ Γ a₁ a₂) :
    IndArgsJudgment E Δ (Γ ++ Ξ) (a₁.subst (Subst.wkN k)) (a₂.subst (Subst.wkN k)) :=
  ⟨h.head, h.levels, fun p => by
    simpa [Expr.wkN_eq_subst, -Expr.subst_vars] using! (h.params p).wkN (Ξ := Ξ)⟩

theorem paramSubst (h : IndArgsJudgment E Δ Γ a₁ a₂) (i) : Judgment E Δ Γ (a₁.params i) (a₂.params i)
    (((a₁.block E).params{a₁.levels}.get i).subst a₁.params) :=
  ((a₁.block E).forall_paramSubst a₁.levels (Judgment E Δ Γ)).mpr h.params i

end IndArgsJudgment

theorem Approximates.ind_step {r : Evaluation ζ ℓ n} (hr : r ≤ fun _ => eval E Δ) (hE : EnvWF E)
    (hargs : IndArgsJudgment E Δ Γ a₁ a₂)
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (a₁.block E).indexType a₁.levels s a₁.params is₁ i)
    (hf : ∀ s, Approximates E Δ r Γ (a₁.former E s) (a₂.former E s)) :
    Approximates E Δ (evalStep E Δ r) Γ (a₁.ind s is₁) (a₂.ind s is₂) := by
  have hcode {ξ₁ ξ₂ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} (w : Related E Δ Γ ξ₁ ξ₂ ρ)
      (xp : Val ζ ℓ n ι.nparams) (xf : Val ζ ℓ n ι.nsorts) :
      inductiveCode E Δ (a₁.subst ξ₁) s (is₁.comp ξ₁) r xp xf =
        inductiveCode E Δ (a₂.subst ξ₂) s (is₂.comp ξ₂) r xp xf := by
    have hq : IndArgsEq E Δ (a₁.subst ξ₁) (a₂.subst ξ₂) :=
      ⟨hargs.head, hargs.levels, fun p => by simpa using! w.sub (hargs.params p).eq⟩
    have hj := indexNames_eq (s := s) hE hq (is₁ := is₁.comp ξ₁) (is₂ := is₂.comp ξ₂) fun i => by
      simpa using! w.sub (hi i)
    simp only [inductiveCode, indArgsName_eq hE hq, hj, hargs.head, hargs.levels]
  have hmono (b : IndArgs ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)
      {ps₁ ps₂ : Val ζ ℓ n ι.nparams} {fs₁ fs₂ : Val ζ ℓ n ι.nsorts} (h₁ : ps₁ ≤ ps₂) (h₂ : fs₁ ≤ fs₂) :
      inductiveCode E Δ b s is r ps₁ fs₁ ≤ inductiveCode E Δ b s is (fun _ => eval E Δ) ps₂ fs₂ := by
    have hm : ωScottContinuous (fun x : Evaluation ζ ℓ n × Val ζ ℓ n ι.nparams × Val ζ ℓ n ι.nsorts =>
        inductiveCode E Δ b s is x.1 x.2.1 x.2.2) := by scott
    exact hm.monotone (⟨hr, h₁, h₂⟩ : (r, ps₁, fs₁) ≤ (fun _ => eval E Δ, ps₂, fs₂))
  constructor
  intro k ψ σ ρ τ xs w
  have hstep (a : IndArgs ζ ℓ m ι) (is : Subst ζ ℓ (ι.nindices s) m) :
      evalStep E Δ r k ((a.ind s is).subst ψ) σ ρ =
        inductiveCode E Δ (a.subst (ψ.comp σ)) s (is.comp (ψ.comp σ)) r
          (fun p => r k ((a.params p).subst ψ) σ ρ) (fun s => r k ((a.former E s).subst ψ) σ ρ) := by
    simp only [IndArgs.former_subst, ← IndArgs.subst_subst, ← Subst.comp_assoc]
    rfl
  have hev (a : IndArgs ζ ℓ m ι) (is : Subst ζ ℓ (ι.nindices s) m) :
      eval E Δ (a.ind s is) τ xs =
        inductiveCode E Δ (a.subst τ) s (is.comp τ) (fun _ => eval E Δ)
          (fun p => eval E Δ (a.params p) τ xs) (fun s => eval E Δ (a.former E s) τ xs) :=
    eval_eq E Δ (a.ind s is) τ xs
  have hp p := ((hargs.params p).approximates hr).le ψ σ ρ w
  rw [hstep, hstep, hev, hev, hcode w, ← hcode w.symm]
  exact ⟨hmono _ _ (fun p => (hp p).1) fun s => ((hf s).le ψ σ ρ w).1,
    hmono _ _ (fun p => (hp p).2) fun s => ((hf s).le ψ σ ρ w).2⟩

/-- Types of equal arguments have related approximations. -/
def PreservesFormation (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (I : Inductive ζ ι) (r : Evaluation ζ ℓ n) : Prop :=
  ∀ {m : Nat} {Γ : Ctx ζ ℓ 0 m} {a₁ a₂ : IndArgs ζ ℓ m ι} {s} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m},
    a₁.block E = I → E[Γ] ⊢ ok → IndArgsJudgment E Δ Γ a₁ a₂ →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (a₁.block E).indexType a₁.levels s a₁.params is₁ i) →
    Approximates E Δ r Γ (a₁.ind s is₁) (a₂.ind s is₂)

theorem PreservesFormation.former {r : Evaluation ζ ℓ n} (h : PreservesFormation E Δ (a₁.block E) r)
    (hE : EnvWF E) (j : Block E Δ (a₁.block E)) (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hΓ : E[Γ] ⊢ ok) (hargs : IndArgsJudgment E Δ Γ a₁ a₂) (s) :
    Approximates E Δ r Γ (a₁.former E s) (a₂.former E s) := by
  have hB : InductiveWF E (a₁.block E) := (hE.entryWF a₁.head).block
  have hp p := (hargs.params p).eq.left
  have hj := j.indices a₁.levels s
  rw [Ctx.instL_append] at hj
  have hb := h (Γ := Γ ++ (a₁.block E).indexTele a₁.levels s a₁.params) (a₁ := a₁.subst (Subst.wkN _))
    (a₂ := a₂.subst (Subst.wkN _)) (s := s) rfl ((hB.indexTele hp).appendCtxWF hΓ) hargs.wkN (hB.indexVars s hp)
  have hl := hj.approximates_lam hr he hargs.paramSubst hb
  simpa only [IndArgs.former, indexTele, IndArgs.block, ← hargs.head, ← hargs.levels] using hl

theorem preservesFormation (hE : EnvWF E) (I : Inductive ζ ι) (j : Block E Δ I) :
    PreservesFormation E Δ I (fun _ => eval E Δ) := by
  apply ContinuousHom.leastFix_induction_le (evalStep E Δ) (P := PreservesFormation E Δ I)
  · exact fun _ _ _ _ => ⟨fun _ _ _ _ _ => ⟨bot_le, bot_le⟩⟩
  · intro r hstep he hrec m Γ a₁ a₂ s is₁ is₂ hI hΓ hargs hi
    subst hI
    exact .ind_step he hE hargs hi (hrec.former hE j hstep he hΓ hargs)
  · intro c ih m Γ a₁ a₂ s is₁ is₂ hI hΓ hargs hi
    constructor
    intro k ψ σ ρ τ xs w
    have h i := (ih i hI hΓ hargs hi).le ψ σ ρ w
    exact ⟨ωSup_le _ _ fun i => (h i).1, ωSup_le _ _ fun i => (h i).2⟩

theorem evalStep_fix : (fun _ => eval E Δ) ≤ evalStep E Δ (fun _ => eval E Δ) :=
  le_of_eq (ContinuousHom.leastFix_eq (evalStep E Δ))

section

variable (hE : EnvWF E) (j : Block E Δ (a₁.block E)) (hargs : IndArgsJudgment E Δ Γ a₁ a₂)
include hE j hargs

theorem Judgment.ind (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (a₁.block E).indexType a₁.levels s a₁.params is₁ i) :
    Judgment E Δ Γ (a₁.ind s is₁) (a₂.ind s is₂) (.sort (a₁.block E).level{a₁.levels}) := by
  apply Judgment.ofSort (.indDF hargs.head hargs.levels hargs.eq.params hi)
  · exact fun w => (preservesFormation hE _ j rfl w.left.source hargs hi).agrees w
  · intro σ ρ _ hz
    rw [IndArgs.ind, eval_eq, evaluate, decodeProp_unfold, inductiveCode, unpack_pack, restrict]
    simp [indArgsName, hz]

variable (hΓ : E[Γ] ⊢ ok)
include hΓ

theorem Judgment.former (s) : Judgment E Δ Γ (a₁.former E s) (a₂.former E s)
    (((a₁.block E).indexTele a₁.levels s a₁.params).pi (.sort (a₁.block E).level{a₁.levels})) := by
  have hB : InductiveWF E (a₁.block E) := (hE.entryWF a₁.head).block
  have hp p := (hargs.params p).eq.left
  have hj := j.indices a₁.levels s
  rw [Ctx.instL_append] at hj
  have hb := Judgment.ind (Γ := Γ ++ (a₁.block E).indexTele a₁.levels s a₁.params) (a₁ := a₁.subst (Subst.wkN _))
    (a₂ := a₂.subst (Subst.wkN _)) (s := s) hE j hargs.wkN (hB.indexVars s hp)
  have hl := hj.lam_congr hargs.paramSubst hb
  simpa only [IndArgs.former, indexTele, IndArgs.block, ← hargs.head, ← hargs.levels] using! hl

theorem Judgment.base (v) : Judgment E Δ Γ (a₁.base E v) (a₂.base E v)
    (((a₁.block E).ctx{a₁.levels}.get v).subst (a₁.base E)) := by
  rw [Inductive.ctx, Ctx.instL_append]
  refine Judgment.extendFamily hargs.paramSubst (fun s => ?_) v
  have hf := Judgment.former hE j hargs hΓ s
  simpa [Group.fams, Ctx.ofTypes, Ctx.pi_subst, indexTele] using hf

variable {c : Fin (ι.nctors s)} {fs₁ fs₂ : Subst ζ ℓ (ι.nfields s c) m}

theorem Judgment.fieldSubst {count : Nat} (hc : count ≤ ι.nfields s c)
    (hf : ∀ g : Fin (ι.nfields s c), g.val < count → Judgment E Δ Γ (fs₁ g) (fs₂ g) (a₁.fieldType E s c fs₁ g)) (v) :
    Judgment E Δ Γ (Fin.append (a₁.base E) (fun j : Fin count => fs₁ (j.castLE hc)) v)
      (Fin.append (a₂.base E) (fun j : Fin count => fs₂ (j.castLE hc)) v)
      ((((a₁.block E).ctx ++ (a₁.block E).types.tele s c count hc){a₁.levels}.get v).subst
        (Fin.append (a₁.base E) fun j => fs₁ (j.castLE hc))) := by
  rw [Ctx.instL_append]
  refine Judgment.extendFamily (Judgment.base hE j hargs hΓ) (fun g => ?_) v
  have h := hf (g.castLE hc) g.isLt
  simpa [Group.tele] using! h

/-- The types of a field at equal earlier fields. -/
theorem Judgment.fieldType (f : Fin (ι.nfields s c))
    (hf : ∀ g, g < f → Judgment E Δ Γ (fs₁ g) (fs₂ g) (a₁.fieldType E s c fs₁ g)) :
    Judgment E Δ Γ (a₁.fieldType E s c fs₁ f) (a₂.fieldType E s c fs₂ f)
      (.sort ((a₁.block E).types.fieldLevel s c f){a₁.levels}) := by
  have ht := (j.field a₁.levels s c f).substitution_congr (j.tele a₁.levels s c f.val f.isLt.le)
    (Judgment.fieldSubst hE j hargs hΓ f.isLt.le fun g hg => hf g hg)
  simpa only [IndArgs.fieldType, IndArgs.block, ← hargs.head, ← hargs.levels] using! ht

end

end Metalean
