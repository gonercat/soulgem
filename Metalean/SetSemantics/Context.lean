/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.SetSemantics.Realization

public section

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ n m k : Nat} {ν : Param ℓ → Nat}
  {ε : SemEnv.{u} ζ ℓ} {ε₁ : SemEnv.{u} ζ₁ ℓ} {ε₂ : SemEnv.{u} ζ₂ ℓ}
  {Γ : Ctx ζ ℓ 0 n} {γ : Slots.{u} n} {Δ : Ctx ζ ℓ n (n + k)} {xs : Slots.{u} k}

theorem SemCtx.map (pre : Sigs.Prefix ζ₁ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    {Γ : Ctx ζ₁ ℓ 0 n} :
    ε₂[ν] ⊨ γ : Γ.map pre ↔ ε₁[ν] ⊨ γ : Γ := by
  unfold SemCtx Domains.Fits
  simp [← Ctx.entry_map, Expr.denote_map pre hmap]

variable {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Subst ζ ℓ ι.nparams n}

theorem SemCtx.params (hp : ∀ p, ε[ν; γ]⟦ps p⟧ ∈ ε[ν; γ]⟦I.paramType ls ps p⟧) :
    ε[ν] ⊨ (ε[ν; γ]⟦ps ·⟧) : I.params{ls} := by
  intro p
  have h := hp p
  rw [Inductive.paramType, Expr.denote_subst, Ctx.entry_instL] at h
  exact h

end Metalean
