/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

import Metalean.Data.Basic
public import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {A A₁ A₂ t t₁ t₂ : Expr ζ ℓ n} {B B₁ B₂ : Expr ζ ℓ (n + 1)}

def typeName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) : Expr ζ ℓ n :=
  @Classical.epsilon _ ⟨A⟩ fun B => E[Γ] ⊢ A ≡ B typ

def name (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A t : Expr ζ ℓ n) : Expr ζ ℓ n :=
  @Classical.epsilon _ ⟨t⟩ fun u => E[Γ] ⊢ t ≡ u : A

theorem typeName_eq (h : E[Γ] ⊢ A₁ ≡ A₂ typ) :
    typeName E Γ A₁ = typeName E Γ A₂ := by
  apply congrArg (@Classical.epsilon _ ⟨A₁⟩)
  ext B
  exact ⟨h.symm.trans, h.trans⟩

theorem name_eq (hA : E[Γ] ⊢ A₁ ≡ A₂ typ) (h : E[Γ] ⊢ t₁ ≡ t₂ : A₁) :
    name E Γ A₁ t₁ = name E Γ A₂ t₂ := by
  apply congrArg (@Classical.epsilon _ ⟨t₁⟩)
  ext u
  exact ⟨fun e => hA.conv (h.symm.trans e), fun e => h.trans (hA.symm.conv e)⟩

theorem eq_typeName (h : E[Γ] ⊢ A typ) : E[Γ] ⊢ A ≡ typeName E Γ A typ :=
  Classical.epsilon_spec (p := fun B => E[Γ] ⊢ A ≡ B typ) ⟨A, h.typeEq⟩

theorem eq_name (h : E[Γ] ⊢ t : A) : E[Γ] ⊢ t ≡ name E Γ A t : A :=
  Classical.epsilon_spec (p := fun u => E[Γ] ⊢ t ≡ u : A) ⟨t, h⟩

theorem of_name_eq (hA : E[Γ] ⊢ A₁ ≡ A₂ typ)
    (h₁ : E[Γ] ⊢ t₁ : A₁) (h₂ : E[Γ] ⊢ t₂ : A₂)
    (e : name E Γ A₁ t₁ = name E Γ A₂ t₂) : E[Γ] ⊢ t₁ ≡ t₂ : A₁ :=
  (eq_name h₁).trans (e ▸ hA.symm.conv (eq_name h₂).symm)

def piName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) :
    Expr ζ ℓ n :=
  let a := typeName E Γ A
  .forallE a (typeName E (Γ.snoc a) B)

theorem piName_inj (h₁ : E[Γ] ⊢ .forallE A₁ B₁ typ) (h₂ : E[Γ] ⊢ .forallE A₂ B₂ typ)
    (e : piName E Γ A₁ B₁ = piName E Γ A₂ B₂) :
    E[Γ] ⊢ A₁ ≡ A₂ typ ∧ E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ ∧ E[Γ.snoc A₂] ⊢ B₁ ≡ B₂ typ := by
  have ⟨_, h₁⟩ := h₁
  have ⟨_, h₂⟩ := h₂
  have ⟨ha₁, hb₁⟩ := h₁.forallE_inv
  have ⟨ha₂, hb₂⟩ := h₂.forallE_inv
  have ⟨ea, eb⟩ := Expr.forallE.inj e
  have h := (eq_typeName ha₁).trans (ea ▸ (eq_typeName ha₂).symm)
  have k := eq_typeName ((eq_typeName ha₁).snocConvTy hb₁.typeEq).left
  have k' := eq_typeName ((eq_typeName ha₂).snocConvTy hb₂.typeEq).left
  rw [← ea] at k' eb
  have b := (eq_typeName ha₁).symm.snocConvTy (k.trans (eb ▸ k'.symm))
  exact ⟨h, b, h.snocConvTy b⟩

variable {ι : IndSig} {s : Fin ι.nsorts} {a₁ a₂ : IndArgs ζ ℓ n ι}
  {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

def indArgsName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) : IndArgs ζ ℓ n ι :=
  { a with params p := name E Γ ((a.block E).paramType a.levels a.params p) (a.params p) }

def indexNames (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) (i : Fin (ι.nindices s)) : Expr ζ ℓ n :=
  name E Γ ((a.block E).indexType a.levels s a.params is i) (is i)

def indName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  (indArgsName E Γ a).ind s (indexNames E Γ a s is)

theorem eq_indArgsName
    (hp : ∀ p, E[Γ] ⊢ a₁.params p : (a₁.block E).paramType a₁.levels a₁.params p) :
    IndArgsEq E Γ a₁ (indArgsName E Γ a₁) :=
  ⟨rfl, rfl, fun p => eq_name (hp p)⟩

theorem indArgsName_eq (hE : EnvWF E) (hargs : IndArgsEq E Γ a₁ a₂) :
    indArgsName E Γ a₁ = indArgsName E Γ a₂ := by
  have ⟨hη, hl, hp⟩ := hargs
  have ep : (indArgsName E Γ a₁).params = (indArgsName E Γ a₂).params := funext fun p => by
    simpa [indArgsName, IndArgs.block, ← hη, ← hl] using
      name_eq (Inductive.paramType_congr (hE.entryWF a₁.head).block p hp) (hp p)
  exact show IndArgs.mk _ _ _ = IndArgs.mk _ _ _ from congr (congrArg₂ IndArgs.mk hη hl) ep

theorem indexNames_eq (hE : EnvWF E) (hargs : IndArgsEq E Γ a₁ a₂)
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (a₁.block E).indexType a₁.levels s a₁.params is₁ i) :
    indexNames E Γ a₁ s is₁ = indexNames E Γ a₂ s is₂ := by
  funext i
  simpa [indexNames, IndArgs.block, ← hargs.head, ← hargs.levels] using
    name_eq (Inductive.indexType_congr (hE.entryWF _).block i hargs.params hi) (hi i)

theorem indName_inj (hE : EnvWF E) {X₁ X₂ : Expr ζ ℓ n}
    (e : indName E Γ a₁ s is₁ = indName E Γ a₂ s is₂)
    (h₁ : E[Γ] ⊢ a₁.ind s is₁ : X₁) (h₂ : E[Γ] ⊢ a₂.ind s is₂ : X₂) :
    IndArgsEq E Γ a₁ a₂ ∧
    ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (a₁.block E).indexType a₁.levels s a₁.params is₁ i := by
  have ⟨η₂, ls₂, ps₂⟩ := a₂
  simp only [indName, IndArgs.ind, indArgsName, Expr.ind.injEq, heq_eq_eq, true_and] at e
  have ⟨eh, el, ep, ei⟩ := e
  subst η₂ ls₂
  have ⟨hp₁, hi₁⟩ := h₁.ind_typed hE
  have ⟨hp₂, hi₂⟩ := h₂.ind_typed hE
  have hB := (hE.entryWF a₁.head).block
  have hp p : E[Γ] ⊢ a₁.params p ≡ ps₂ p : (a₁.block E).paramType a₁.levels a₁.params p := by
    induction p using Fin.strong_induction_on with
    | ind p ih =>
      exact of_name_eq (Inductive.paramType_congrLt hB p hp₁ ih) (hp₁ p) (hp₂ p) (congrFun ep p)
  refine ⟨⟨rfl, rfl, hp⟩, fun i => ?_⟩
  induction i using Fin.strong_induction_on with
  | ind i ih =>
    exact of_name_eq (Inductive.indexType_congrLt hB i hp hi₁ ih) (hi₁ i) (hi₂ i) (congrFun ei i)

def quotName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .init_quot) (u : Level ℓ)
    (α r : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .quot η u (name E Γ (.sort u) α) (name E Γ (Quot.relType α) r)

theorem quotName_eq {η : Head ζ .init_quot} {u : Level ℓ} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n}
    (hα : E[Γ] ⊢ α₁ ≡ α₂ : .sort u) (hr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁) :
    quotName E Γ η u α₁ r₁ = quotName E Γ η u α₂ r₂ :=
  congrArg₂ (Expr.quot η u) (name_eq (.ofDefEq .sortDF) hα) (name_eq (.ofDefEq (Quot.relType_congr hα)) hr)

theorem quotName_inj {η : Head ζ .init_quot} {u₁ u₂ : Level ℓ} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n}
    (h₁ : E[Γ] ⊢ .quot η u₁ α₁ r₁ typ) (h₂ : E[Γ] ⊢ .quot η u₂ α₂ r₂ typ)
    (e : quotName E Γ η u₁ α₁ r₁ = quotName E Γ η u₂ α₂ r₂) :
    u₁ = u₂ ∧ E[Γ] ⊢ α₁ ≡ α₂ : .sort u₁ ∧ E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ := by
  unfold quotName at e
  simp only [Expr.quot.injEq, true_and] at e
  have ⟨eu, ea, er⟩ := e
  subst u₂
  have ⟨_, h₁⟩ := h₁
  have ⟨_, h₂⟩ := h₂
  have ⟨ha₁, hr₁⟩ := h₁.quot_formation_inv
  have ⟨ha₂, hr₂⟩ := h₂.quot_formation_inv
  have ha := of_name_eq (.ofDefEq .sortDF) ha₁ ha₂ ea
  exact ⟨rfl, ha, of_name_eq (.ofDefEq (Quot.relType_congr ha)) hr₁ hr₂ er⟩

end Metalean
