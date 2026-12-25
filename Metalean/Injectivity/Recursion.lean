/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Injectivity/Computation.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Injectivity.Structure

@[expose] public section

/-! The recursion of a field in the model: the generic lemma `BlockWF.hypEq` at the judgement of the model. -/

namespace Metalean

open OmegaCompletePartialOrder Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n} {ι : IndSig}

theorem TeleJudgment.ofTypes {k : Nat} {ts : Subst ζ ℓ k m}
    (ht : ∀ i, ∃ u, Judgment E Δ Γ (ts i) (ts i) (.sort u)) :
    TeleJudgment E Δ Γ (Ctx.ofTypes ts) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have ⟨u, h⟩ := ht (Fin.last k)
    exact .snoc (ih fun i => ht i.castSucc) ⟨u, by
      simpa [Ctx.ofTypes] using h.wkN⟩

theorem Context.get (h : Context E Δ Γ) (v : Var m) : ∃ u, Judgment E Δ Γ (Γ.get v) (Γ.get v) (.sort u) := by
  induction h with
  | nil => exact v.elim0
  | @snoc m Γ A _ ht ih =>
    cases v using Fin.lastCases with
    | last =>
      have ⟨u, ht⟩ := ht
      exact ⟨u, by simpa using! ht.wkN (Ξ := .snoc .nil A)⟩
    | cast v =>
      have ⟨u, hv⟩ := ih v
      exact ⟨u, by simpa using! hv.wkN (Ξ := .snoc .nil A)⟩

theorem Judgment.lam_apps {Ξ : Ctx ζ ℓ m (m + k)} {b B : Expr ζ ℓ (m + k)} {xs : Subst ζ ℓ k m}
    (hΓ : E[Γ] ⊢ ok) (hΞ : TeleJudgment E Δ Γ Ξ) (hb : Judgment E Δ (Γ ++ Ξ) b b B)
    (hx : ∀ i, Judgment E Δ Γ (xs i) (xs i)
      ((Ξ.proj i).subst (Fin.append Subst.id fun j => xs (j.castLE i.isLt.le)))) :
    Judgment E Δ Γ ((Ξ.lam b).apps xs) (b.subst (Fin.append Subst.id xs)) (B.subst (Fin.append Subst.id xs)) := by
  have hw := hΞ.wf.appendCtxWF hΓ
  have hs := Judgment.extendFamily (Judgment.id (Δ := Δ) hΓ) hx
  refine .ofRight (Ctx.lam_applyFamily (.id hΓ) hΞ.wf (fun i => (hx i).eq) hb.eq) (hb.substitution hw hs) ?_
  intro σ ρ w
  have v := w.comp hw hs
  have es : Subst.comp (Fin.append Subst.id xs) σ = Fin.append σ (xs.comp σ) := by simp
  have e : (fun i => eval E Δ (Fin.append Subst.id xs i) σ ρ) =
      Fin.append ρ fun i => eval E Δ (xs i) σ ρ := by
    funext i
    cases i using Fin.addCases <;> simp [Subst.id, eval_eq E Δ (.var _), evaluate]
  rw [es, e] at v
  rw [eval_apps, eval_subst, es, e]
  exact hΞ.apps_lam hb.agrees v

section

variable {a : IndArgs ζ ℓ m ι} (hE : EnvWF E) (j : Block E Δ (a.block E)) (hΓ : E[Γ] ⊢ ok)
  (hargs : IndArgsJudgment E Δ Γ a a) {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) m}
  (hi : ∀ i, Judgment E Δ Γ (is i) (is i) ((a.block E).indexType a.levels s a.params is i))
include hE j hΓ hargs hi

theorem Judgment.former_apps :
    Judgment E Δ Γ ((a.former E s).apps is) (a.ind s is) (.sort (a.block E).level{a.levels}) := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have hj := j.indices a.levels s
  rw [Ctx.instL_append] at hj
  have h := Judgment.lam_apps (xs := is) hΓ (hj.substN hargs.paramSubst)
    (Judgment.ind (a₁ := a.subst (Subst.wkN _)) (a₂ := a.subst (Subst.wkN _)) hE j hargs.wkN
      (hB.indexVars s fun p => (hargs.params p).eq))
    fun i => by simpa [Inductive.indexType, Subst.liftN_comp_append] using hi i
  have he : Subst.comp (Expr.boundVars m (ι.nindices s) 0) (Fin.append (n := ι.nindices s) Subst.id is) = is := by
    funext i
    simp [Expr.boundVars]
  simpa [IndArgs.former, he] using! h

end

/-- Judgements of the model at the levels `us` transfer to the model. -/
theorem modelTransfers (hE : EnvWF E) (us : Param k → Level ℓ) :
    Transfers E (modelRel E Δ) (fun Γ => Judgment E Δ Γ) us (fun Θ => Context E Δ Θ{us})
      (fun η => Block E Δ (E.get η).block) where
  snoc h hA := .snoc h ⟨_, hA us⟩
  subst hΘ h hσ := (h us).substitution_congr hΘ hσ
  symm h := h.symm
  trans h k := h.trans k
  conv h k := h.conv k
  typed h := h.eq
  last h := by
    have ⟨_, hv⟩ := h.get (Fin.last _)
    simpa using Judgment.var hv
  wk h := by simpa using! h.wkN (Ξ := .snoc .nil _)
  ind j hη hl hp hi := .ind hE j ⟨hη, hl, hp⟩ fun i => (hi i).eq
  former j hΓ hp hi := .former_apps hE j hΓ ⟨rfl, rfl, hp⟩ hi
  index {_ _ _ a s is₁ is₂} j hp hi i := by
    have h := j.indices a.levels s
    have ⟨_, h'⟩ := h.get (i.natAdd _)
    have := h'.substitution_congr h (ψ₁ := Fin.append a.params is₁) (ψ₂ := Fin.append a.params is₂)
      (((a.block E).forall_argSubst a.levels (Judgment E Δ _)).mpr ⟨hp, hi⟩)
    rw [← Ctx.get_instL, Inductive.indexType_eq_get_subst, Inductive.indexType_eq_get_subst] at this
    exact .single ⟨_, this⟩
  param {_ _ _ a₁ a₂} j hη hl hp p := by
    obtain ⟨η, us, ps⟩ := a₁
    obtain ⟨η', us', ps'⟩ := a₂
    dsimp only at hη hl hp
    subst hη hl
    have h := j.params us
    have ⟨_, h'⟩ := h.get p
    have := h'.substitution_congr h (((E.get η).block.forall_paramSubst us (Judgment E Δ _)).mpr hp)
    rw [← Ctx.get_instL, Inductive.paramType_eq_get_subst, Inductive.paramType_eq_get_subst] at this
    exact .single ⟨_, this⟩

end Metalean
