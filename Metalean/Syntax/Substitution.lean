/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Syntax.Inductive.Naturality

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ n m k : Nat}
  {ι : IndSig} {s : Fin ι.nsorts} (I : Inductive ζ ι)
  (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ m)

@[simp] theorem Quot.compatType_subst (η : Head ζ (.inductive Eq.sig)) (u : Level ℓ)
    (α r β f : Expr ζ ℓ m) (σ : Subst ζ ℓ m n) :
    (compatType η u α r β f).subst σ =
      compatType η u (α.subst σ) (r.subst σ) (β.subst σ) (f.subst σ) := by
  simp! [compatType, eqApp, Fin.fun_vecCons, Fin.const_fin_one]

@[simp↓]
theorem Inductive.indexTele_proj_subst (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ ℓ m) (σ : Subst ζ ℓ m n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (i : Fin (ι.nindices s)) :
    ((I.indexTele ls s ps).proj i).subst
        (Fin.append σ fun previous =>
          is (previous.castLE i.isLt.le)) =
      I.indexType ls s (fun p => (ps p).subst σ) is i := by
  simp [Inductive.indexTele, Inductive.indexType]

@[simp] theorem Inductive.indexTele_get (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (Γ : Ctx ζ ℓ 0 n) (i : Fin (ι.nindices s)) :
    Ctx.get (Fin.natAdd n i)
        (Γ ++ I.indexTele ls s ps) =
      I.indexType ls s
        (fun p => (ps p).wkN (ι.nindices s))
        (fun i => .var (i.natAdd n)) i := by
  have h := Ctx.get_subst_append_right Γ (I.indexTele ls s ps)
    (fun v => Subst.id (v.castAdd (ι.nindices s))) (fun j => Subst.id (j.natAdd n)) i
  rw [Fin.append_castAdd_natAdd, Expr.subst_id,
    I.indexTele_proj_subst ls s ps _ (fun j => Subst.id (j.natAdd n)) i] at h
  simpa [Expr.wkN_eq_subst, Ren.wkN, Subst.id] using h

@[simp] theorem Inductive.params_get (param : Fin ι.nparams) :
    Ctx.get param I.params{ls} =
      I.paramType ls Expr.var param := by
  rw [← Expr.subst_id (Ctx.get param I.params{ls}),
    Ctx.get_subst _ Subst.id param param.val param.isLt rfl,
    ← Ctx.entry_instL]
  rfl

theorem Inductive.paramType_eq_get_subst (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin ι.nparams) :
    (I.params.get f){ls}.subst ps = I.paramType ls ps f := by
  simp [Ctx.get_instL]

theorem Inductive.forall_paramSubst {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    (motive : Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop) :
    (∀ p, motive (ps₁ p) (ps₂ p) ((I.params{ls}.get p).subst ps₁)) ↔
      ∀ p, motive (ps₁ p) (ps₂ p) (I.paramType ls ps₁ p) := by
  simp

theorem Inductive.indexType_eq_get_subst (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (f : Fin (ι.nindices s)) :
    (Ctx.get (f.natAdd ι.nparams)
          (I.params ++ I.indices s)){ls}.subst
        (Fin.append ps is) =
      I.indexType ls s ps is f := by
  rw [Ctx.get_instL, Ctx.instL_append, Ctx.get_subst_append_right, Ctx.proj_instL, indexType]

theorem Inductive.forall_argSubst {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
    (motive : Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop) :
    (∀ j, motive (Fin.append ps₁ is₁ j) (Fin.append ps₂ is₂ j)
      ((((I.argTele s){ls}).get j).subst (Fin.append ps₁ is₁))) ↔
      (∀ p, motive (ps₁ p) (ps₂ p) (I.paramType ls ps₁ p)) ∧
      ∀ i, motive (is₁ i) (is₂ i) (I.indexType ls s ps₁ is₁ i) := by
  rw [Fin.forall_fin_add]
  apply and_congr
  · simp [argTele]
  · apply forall_congr'
    intro i
    rw [argTele, ← Ctx.get_instL, Fin.append_right, Fin.append_right, I.indexType_eq_get_subst]

variable {cut : Nat}

@[simp] theorem Inductive.paramType_wkFrom (f : Fin ι.nparams) :
    (I.paramType ls ps f).wkFrom cut =
      I.paramType ls (fun i => (ps i).wkFrom cut) f := by
  simp [Expr.wkFrom_eq_subst]

@[simp] theorem Inductive.paramType_wkN (f : Fin ι.nparams) (k : Nat) :
    (I.paramType ls ps f).wkN k =
      I.paramType ls (fun i => (ps i).wkN k) f := by
  simp [Expr.wkN_eq_subst]

end Metalean
