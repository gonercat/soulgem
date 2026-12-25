/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Injectivity/Applications.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Injectivity/Case.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Injectivity/Recursive.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Metalean.Data.Basic
public import Metalean.Injectivity.Elimination

import Metalean.Syntax.Inductive.Naturality

@[expose] public section

/-! The value of a recursor respects equality of its arguments. -/

namespace Metalean

open OmegaCompletePartialOrder Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {r : Evaluation ζ ℓ n} {F₁ F₂ : Eliminator ζ ℓ m ι} {k : ι.Cls}
  {is₁ is₂ : Subst ζ ℓ (ι.ar k) m} {maj₁ maj₂ : Expr ζ ℓ m}

theorem canonical_eq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : EliminatorEq E Γ F₁ F₂) :
    canonical E Γ F₁ = canonical E Γ F₂ := by
  have ea := indArgsName_eq hE h.args
  have em k : name E Γ (F₁.motiveType E k) (F₁.motive k) = name E Γ (F₂.motiveType E k) (F₂.motive k) :=
    name_eq (Eliminator.motiveType_congr hE h.args h.level k) (h.motives k)
  have ec g s c : name E Γ (F₁.minorType E g s c) (F₁.minor g s c) =
      name E Γ (F₂.minorType E g s c) (F₂.minor g s c) :=
    name_eq (h.toMotivesEq.minorType hE hΓ g s c) (h.minors g s c)
  exact show Eliminator.mk _ _ _ _ = Eliminator.mk _ _ _ _ from congr (congr (congrArg₂ Eliminator.mk ea h.level) (funext em)) (funext fun g => funext fun s => funext (ec g s))

theorem EliminatorEq.substitution_congr {σ τ : Subst ζ ℓ m n} (h : EliminatorEq E Γ F₁ F₂) (hΓ : E[Γ] ⊢ ok)
    (w : E[Δ] ⊢ σ ≡ τ ⊣ Γ) : EliminatorEq E Δ (F₁.subst σ) (F₂.subst τ) :=
  ⟨⟨⟨h.args.head, h.args.levels, fun p => by simpa using! (h.args.params p).substitution_congr hΓ w⟩, h.level,
    fun k => by simpa using (h.motives k).substitution_congr hΓ w⟩, h.allowed,
    fun g s c => by simpa using (h.minors g s c).substitution_congr hΓ w⟩

theorem Approximates.recr_step (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hF : EliminatorEq E Γ F₁ F₂)
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : ((F₁.args.grp E k.1).block E).indexType (F₁.args.grp E k.1).levels k.2
      (F₁.args.grp E k.1).params is₁ i)
    (hj : ∀ i, Approximates E Δ r Γ (is₁ i) (is₂ i))
    (hx : E[Γ] ⊢ maj₁ ≡ maj₂ : (F₁.args.grp E k.1).ind k.2 is₁)
    (hd : Approximates E Δ r Γ (Inductive.motiveResult (F₁.motive k) is₁ maj₁) (Inductive.motiveResult (F₂.motive k) is₂ maj₂))
    (hcase : ∀ c, Approximates E Δ r Γ (Metalean.caseBody E F₁ k.1 k.2 c) (Metalean.caseBody E F₂ k.1 k.2 c))
    (hmajor : Approximates E Δ r Γ maj₁ maj₂) :
    Approximates E Δ (evalStep E Δ r) Γ (F₁.apply k is₁ maj₁) (F₂.apply k is₂ maj₂) := by
  have hrec := Defeq.recr hF.args hF.level hF.allowed hF.motives hF.minors hi hx
  have hres := motiveResult_congr (hF.motives k) hi hx
  have hq := hF.args.grp hE k.1
  have hind := Defeq.indDF hq.head hq.levels hq.params hi
  have hrecursor {ξ₁ ξ₂ : Subst ζ ℓ m n} {ν : Val ζ ℓ n m} (w : Related E Δ Γ ξ₁ ξ₂ ν)
      (cs : Fin ((ι.sigOf k.1).nctors k.2) → V ζ ℓ n) (js : Fin (ι.ar k) → V ζ ℓ n) (d x : V ζ ℓ n) :
      recursor E Δ (F₁.subst ξ₁) k cs (is₁.comp ξ₁) (maj₁.subst ξ₁) js d x =
        recursor E Δ (F₂.subst ξ₂) k cs (is₂.comp ξ₂) (maj₂.subst ξ₂) js d x := by
    have hF' := hF.substitution_congr hΓ w.eq
    have hq' := hF'.args.grp hE k.1
    have hcanon := canonical_eq hE w.left.target hF'
    have hnm := name_eq (w.type hres) (w.sub hrec)
    have hnx := name_eq (w.type hind) (w.sub hx)
    have hni := indexNames_eq (s := k.2) (is₁ := is₁.comp ξ₁) (is₂ := is₂.comp ξ₂) hE hq' fun i => by
      rw [← IndArgs.grp_subst]
      have h := w.sub (hi i)
      rw [Inductive.indexType_subst] at h
      exact h
    have hb := indArgsName_eq hE hq'
    simp only [Eliminator.apply_subst, Inductive.motiveResult_subst] at hnm
    simp only [IndArgs.ind_subst, IndArgs.grp_subst] at hnx
    simp only [recursor]
    rw [hnm, hb, hcanon, hni, hnx]
  have hmono (G : Eliminator ζ ℓ n ι) (is : Subst ζ ℓ (ι.ar k) n) (a : Expr ζ ℓ n)
      {cs₁ cs₂ : Fin ((ι.sigOf k.1).nctors k.2) → V ζ ℓ n} {js₁ js₂ : Fin (ι.ar k) → V ζ ℓ n}
      {d₁ d₂ x₁ x₂ : V ζ ℓ n} (hc : cs₁ ≤ cs₂) (hj : js₁ ≤ js₂) (hd : d₁ ≤ d₂) (hx : x₁ ≤ x₂) :
      recursor E Δ G k cs₁ is a js₁ d₁ x₁ ≤ recursor E Δ G k cs₂ is a js₂ d₂ x₂ := by
    have h₁ : ωScottContinuous fun cs => recursor E Δ G k cs is a js₁ d₁ x₁ := by scott
    have h₂ : ωScottContinuous fun js => recursor E Δ G k cs₂ is a js d₁ x₁ := by scott
    have h₃ : ωScottContinuous fun d => recursor E Δ G k cs₂ is a js₂ d x₁ := by scott
    have h₄ : ωScottContinuous fun x => recursor E Δ G k cs₂ is a js₂ d₂ x := by scott
    exact le_trans (h₁.monotone hc) (le_trans (h₂.monotone hj) (le_trans (h₃.monotone hd) (h₄.monotone hx)))
  constructor
  intro p ψ σ ρ τ xs w
  have hstep (G : Eliminator ζ ℓ m ι) (is : Subst ζ ℓ (ι.ar k) m) (a : Expr ζ ℓ m) :
      evalStep E Δ r p ((G.apply k is a).subst ψ) σ ρ =
        recursor E Δ (G.subst (ψ.comp σ)) k (fun c => r p ((Metalean.caseBody E G k.1 k.2 c).subst ψ) σ ρ)
          (is.comp (ψ.comp σ)) (a.subst (ψ.comp σ)) (fun i => r p ((is i).subst ψ) σ ρ)
          (r p ((Inductive.motiveResult (G.motive k) is a).subst ψ) σ ρ) (r p (a.subst ψ) σ ρ) := by
    simp only [caseBody_subst, ← Eliminator.subst_subst, ← Subst.comp_assoc, ← Expr.subst_subst,
      Inductive.motiveResult_subst]
    rfl
  have hev (G : Eliminator ζ ℓ m ι) (is : Subst ζ ℓ (ι.ar k) m) (a : Expr ζ ℓ m) :
      eval E Δ (G.apply k is a) τ xs =
        recursor E Δ (G.subst τ) k (fun c => eval E Δ (Metalean.caseBody E G k.1 k.2 c) τ xs) (is.comp τ) (a.subst τ)
          (fun i => eval E Δ (is i) τ xs) (eval E Δ (Inductive.motiveResult (G.motive k) is a) τ xs) (eval E Δ a τ xs) :=
    eval_eq E Δ (G.apply k is a) τ xs
  rw [hstep, hstep, hev, hev, hrecursor w, ← hrecursor w.symm]
  have hd' := hd.le ψ σ ρ w
  have hx' := hmajor.le ψ σ ρ w
  exact ⟨hmono _ _ _ (fun c => ((hcase c).le ψ σ ρ w).1) (fun i => ((hj i).le ψ σ ρ w).1) hd'.1 hx'.1,
    hmono _ _ _ (fun c => ((hcase c).le ψ σ ρ w).2) (fun i => ((hj i).le ψ σ ρ w).2) hd'.2 hx'.2⟩

theorem Approximates.motiveResult (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ) (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok) (hF : EliminatorJudgment E Δ Γ F₁ F₂)
    (hi : ∀ i, Judgment E Δ Γ (is₁ i) (is₂ i) (((F₁.args.grp E k.1).block E).indexType (F₁.args.grp E k.1).levels
      k.2 (F₁.args.grp E k.1).params is₁ i))
    (hx : Judgment E Δ Γ maj₁ maj₂ ((F₁.args.grp E k.1).ind k.2 is₁)) :
    Approximates E Δ r Γ (Inductive.motiveResult (F₁.motive k) is₁ maj₁) (Inductive.motiveResult (F₂.motive k) is₂ maj₂) := by
  let a := F₁.args.grp E k.1
  have ha : IndArgsEq E Γ a a := IndArgsEq.grp hE ⟨rfl, rfl, fun p => (hF.args.params p).eq.left⟩ k.1
  let Ξ := (a.block E).indexTele a.levels k.2 a.params
  let A := (a.subst (Subst.wkN (ι.ar k))).ind k.2 (Expr.boundVars m _ 0)
  let Φ : Ctx ζ ℓ (m + ι.ar k) (m + ι.ar k + 1) := .snoc .nil A
  have hw : E[Γ ++ (Ξ ++ Φ)] ⊢ ok := (ha.majorTele hE k.2).left.appendCtxWF hΓ
  have hs : E[Γ] ⊢ Fin.append Subst.id is₁ ≡ Fin.append Subst.id is₂ ⊣ Γ ++ Ξ :=
    SubstEq.extendFamily (SubstWF.id hΓ) fun i => by
      simpa [Ξ, Inductive.indexTele, Inductive.indexType, Subst.liftN_comp_append] using! (hi i).eq
  have hi₁ : Subst.comp (Expr.boundVars m (ι.ar k) 0) (Fin.append (n := ι.ar k) Subst.id is₁) = is₁ := by
    funext i
    simp [Expr.boundVars]
  have hx₁ : E[Γ] ⊢ maj₁ ≡ maj₂ : A.subst (Fin.append Subst.id is₁) := by
    simpa [A, hi₁] using! hx.eq
  have hsub := SubstEq.extend hx₁ hs
  have h := Approximates.apps (Ξ := Ξ) (Φ := Φ) hr he hw (hF.motives k)
    (ys₁ := Fin.snoc Fin.elim0 maj₁) (ys₂ := Fin.snoc Fin.elim0 maj₂)
    (by simpa [Φ, Fin.append_snoc, Subst.extend] using hsub)
    (fun i => (hi i).approximates he) (fun i => by
      have e : i = Fin.last 0 := Subsingleton.elim _ _
      rw [e, Fin.snoc_last, Fin.snoc_last]
      exact hx.approximates he)
  rw [Expr.apps_last, Expr.apps_last, Fin.snoc_last, Fin.snoc_last] at h
  exact h

theorem preservesElimination (hE : EnvWF E) (Δ : Ctx ζ ℓ 0 n) :
    PreservesElimination E Δ (fun _ => eval E Δ) := by
  apply ContinuousHom.leastFix_induction_le (evalStep E Δ) (P := PreservesElimination E Δ)
  · exact fun _ _ _ _ _ => ⟨fun _ _ _ _ _ => ⟨bot_le, bot_le⟩⟩
  · intro r hstep he hrec m Γ ι F₁ F₂ k is₁ is₂ maj₁ maj₂ hΓ j hF hi hx
    exact .recr_step hE hΓ hF.eq (fun i => (hi i).eq) (fun i => (hi i).approximates he) hx.eq
      (.motiveResult hstep he hE hΓ hF hi hx) (.caseBody hE hΓ j hstep he hrec hF k.1 k.2) (hx.approximates he)
  · intro c ih m Γ ι F₁ F₂ k is₁ is₂ maj₁ maj₂ hΓ j hF hi hx
    constructor
    intro p ψ σ ρ τ xs w
    have h i := (ih i hΓ j hF hi hx).le ψ σ ρ w
    exact ⟨ωSup_le _ _ fun i => (h i).1, ωSup_le _ _ fun i => (h i).2⟩

theorem Judgment.recr (hE : EnvWF E) (j : Blocks E Δ F₁.args) (hF : EliminatorJudgment E Δ Γ F₁ F₂)
    (hi : ∀ i, Judgment E Δ Γ (is₁ i) (is₂ i) (((F₁.args.grp E k.1).block E).indexType (F₁.args.grp E k.1).levels
      k.2 (F₁.args.grp E k.1).params is₁ i))
    (hx : Judgment E Δ Γ maj₁ maj₂ ((F₁.args.grp E k.1).ind k.2 is₁)) :
    Judgment E Δ Γ (F₁.apply k is₁ maj₁) (F₂.apply k is₂ maj₂) (Inductive.motiveResult (F₁.motive k) is₁ maj₁) :=
  ⟨Defeq.recr hF.eq.args hF.level hF.allowed hF.eq.motives hF.eq.minors (fun i => (hi i).eq) hx.eq,
    fun w => (preservesElimination hE Δ w.left.source j hF hi hx).agrees w,
    fun {σ ρ} _ => by
      rw [eval_eq E Δ (F₁.apply k is₁ maj₁) σ ρ]
      simp only [Eliminator.apply_subst, Inductive.motiveResult_subst]
      exact project_idempotent ..⟩

end Metalean
