/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Syntax.Eq
public import Metalean.Typing.Inductive.Rule

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}

judgement EntryWF (E : Env ζ) : {sig : Sig} → Entry ζ sig → Prop where

  E[.nil] ⊢ t typ
  ──────────────────── «axiom» {ℓ : Nat} {t : Expr ζ ℓ 0}
  EntryWF E (.axiom t)

  E[.nil] ⊢ e : t
  E[.nil] ⊢ t typ
  ──────────────────── «opaque» {ℓ : Nat} {e t : Expr ζ ℓ 0}
  EntryWF E (.opaque t)

  E[.nil] ⊢ t typ
  E[.nil] ⊢ e : t
  ──────────────────── «def» {ℓ : Nat} {e t : Expr ζ ℓ 0}
  EntryWF E (.def t e)

  (E.get η).block = Eq.block
  ──────────────────── quot {η : Head ζ (.inductive Eq.sig)} {legacy : Bool}
  EntryWF E (.quot η legacy)

  InductiveWF E I
  ──────────────────── «inductive» {ι : IndSig} {I : Inductive ζ ι}
  EntryWF E (.inductive I)

inductive EnvWF : {ζ : Sigs} → Env ζ → Prop
  | nil :
    EnvWF .nil
  | snoc {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} :
    EnvWF E →
    EntryWF E entry →
    EnvWF (.snoc E entry)

theorem EnvWF.snoc_inv {sig : Sig} {entry : Entry ζ sig} :
    EnvWF (E.snoc entry) → EnvWF E ∧ EntryWF E entry := by
  intro h
  generalize he : E.snoc entry = E' at h
  cases h with
  | snoc hE hentry =>
    obtain ⟨rfl, rfl⟩ := Env.snoc_inj he
    exact ⟨hE, hentry⟩

theorem EnvWF.comap {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.Prefix E₂) :
    EnvWF E₂ →
    EnvWF E₁ := by
  intro hE
  induction pre with
  | refl => exact hE
  | step _ ih => exact ih hE.snoc_inv.1

theorem EntryWF.block {ι : IndSig} {entry : Entry ζ (.inductive ι)} :
    EntryWF E entry → InductiveWF E entry.block := by
  intro h
  cases h with
  | «inductive» hi => exact hi

end Metalean
