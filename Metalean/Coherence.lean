/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.SubjectReduction

import Metalean.Injectivity.Inversion
import Metalean.Typing.Env
import Metalean.Typing.Inversion

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

section

variable {n : Nat} {Γ : Ctx ζ ℓ 0 n}

def EqWhenTyped (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a b : Expr ζ ℓ n) : Prop :=
  ∀ ⦃t₁ t₂⦄, E[Γ] ⊢ a : t₁ → E[Γ] ⊢ b : t₂ → E[Γ] ⊢ a ≡ b : t₁

namespace EqWhenTyped

theorem extend {a₁ a₂ b₁ b₂ t₁ t₂ : Expr ζ ℓ n} :
    EqWhenTyped E Γ a₂ b₂ →
    E[Γ] ⊢ a₁ ≡ a₂ : t₁ →
    E[Γ] ⊢ b₁ ≡ b₂ : t₂ →
    E[Γ] ⊢ a₁ ≡ b₂ : t₁ :=
  fun h ha hb => ha.trans (h ha.right hb.right)

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
include hE hΓ

theorem app {f₁ f₂ a₁ a₂ : Expr ζ ℓ n} :
    EqWhenTyped E Γ f₁ f₂ →
    EqWhenTyped E Γ a₁ a₂ →
    EqWhenTyped E Γ (.app f₁ a₁) (.app f₂ a₂) := by
  intro hf ha _ _ he₁ he₂
  have ⟨_, _, hf₁, ha₁, hty⟩ := he₁.app_inv
  have ⟨_, _, hf₂, ha₂, _⟩ := he₂.app_inv
  have hfg := hf hf₁ hf₂
  have ⟨hdom, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hfg.right hf₂)
  exact hty.symm.conv (hfg.app (ha ha₁ (hdom.symm.conv ha₂)))

section

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
  {ps₁ ps₂ : Subst ζ ℓ ι.nparams n} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n}

theorem ind :
    (∀ p, EqWhenTyped E Γ (ps₁ p) (ps₂ p)) →
    (∀ i, EqWhenTyped E Γ (is₁ i) (is₂ i)) →
    EqWhenTyped E Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) := by
  intro hp hi _ _ h₁ h₂
  have ⟨hp₁, hi₁⟩ := Defeq.ind_typed (a := ⟨η, ls, ps₁⟩) hE h₁
  have ⟨hp₂, hi₂⟩ := Defeq.ind_typed (a := ⟨η, ls, ps₂⟩) hE h₂
  exact Defeq.retype hE hΓ (Defeq.indDF (a₁ := ⟨η, ls, ps₁⟩) (a₂ := ⟨η, ls, ps₂⟩) rfl rfl
    (fun p => hp p (hp₁ p) (hp₂ p)) fun i => hi i (hi₁ i) (hi₂ i)) h₁

theorem ctor {c : Fin (ι.nctors s)} {fs₁ fs₂ : Subst ζ ℓ (ι.nfields s c) n} :
    (∀ p, EqWhenTyped E Γ (ps₁ p) (ps₂ p)) →
    (∀ f, EqWhenTyped E Γ (fs₁ f) (fs₂ f)) →
    EqWhenTyped E Γ (.ctor η s c ls ps₁ fs₁) (.ctor η s c ls ps₂ fs₂) := by
  intro hp hf _ _ h₁ h₂
  have ⟨hp₁, hf₁⟩ := Defeq.ctor_typed (a := ⟨η, ls, ps₁⟩) hE h₁
  have ⟨hp₂, hf₂⟩ := Defeq.ctor_typed (a := ⟨η, ls, ps₂⟩) hE h₂
  have hargs : IndArgsEq E Γ (⟨η, ls, ps₁⟩ : IndArgs ζ ℓ n ι) ⟨η, ls, ps₂⟩ :=
    ⟨rfl, rfl, fun p => hp p (hp₁ p) (hp₂ p)⟩
  exact Defeq.retype hE hΓ (hargs.ctor hE fun f => hf f (hf₁ f) (hf₂ f)) h₁

end

variable {η : Head ζ .init_quot} {l l₁ l₂ : Level ℓ}
  {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ ℓ n}

theorem quot :
    EqWhenTyped E Γ α₁ α₂ → EqWhenTyped E Γ r₁ r₂ →
    EqWhenTyped E Γ (.quot η l α₁ r₁) (.quot η l α₂ r₂) := by
  intro hα hr _ _ he₁ he₂
  have ⟨hα₁, hr₁⟩ := he₁.quot_formation_inv
  have ⟨hα₂, hr₂⟩ := he₂.quot_formation_inv
  exact Defeq.retype hE hΓ (.quotDF (hα hα₁ hα₂) (hr hr₁ hr₂)) he₁

theorem quotMk :
    EqWhenTyped E Γ α₁ α₂ → EqWhenTyped E Γ r₁ r₂ → EqWhenTyped E Γ a₁ a₂ →
    EqWhenTyped E Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) := by
  intro hα hr ha _ _ he₁ he₂
  have .quotMk _ hα₁ hr₁ ha₁ := he₁.generation
  have .quotMk _ hα₂ hr₂ ha₂ := he₂.generation
  have h := Defeq.quotMkDF (η := η) hα₁ hr₁ ha₁
  exact Defeq.retype hE hΓ (h.symm.trans (.quotMkDF (hα.extend hα₁ hα₂)
    (hr.extend hr₁ hr₂) (ha.extend ha₁ ha₂))) he₁

theorem quotLift :
    EqWhenTyped E Γ α₁ α₂ → EqWhenTyped E Γ r₁ r₂ → EqWhenTyped E Γ β₁ β₂ →
    EqWhenTyped E Γ f₁ f₂ → EqWhenTyped E Γ h₁ h₂ → EqWhenTyped E Γ a₁ a₂ →
    EqWhenTyped E Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁)
      (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) := by
  intro hα hr hβ hf hh ha _ _ he₁ he₂
  have .quotLift _ hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁ := he₁.generation
  have .quotLift _ hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂ := he₂.generation
  have h := Defeq.quotLiftDF (η := η) hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁
  exact Defeq.retype hE hΓ (h.symm.trans (.quotLiftDF (hα.extend hα₁ hα₂)
    (hr.extend hr₁ hr₂) (hβ.extend hβ₁ hβ₂) (hf.extend hf₁ hf₂)
    (hh.extend hh₁ hh₂) (ha.extend ha₁ ha₂))) he₁

theorem quotInd :
    EqWhenTyped E Γ α₁ α₂ → EqWhenTyped E Γ r₁ r₂ → EqWhenTyped E Γ β₁ β₂ →
    EqWhenTyped E Γ f₁ f₂ → EqWhenTyped E Γ a₁ a₂ →
    EqWhenTyped E Γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂) := by
  intro hα hr hβ hf ha _ _ he₁ he₂
  have .quotInd _ hα₁ hr₁ hβ₁ hf₁ ha₁ hres := he₁.generation
  have .quotInd _ hα₂ hr₂ hβ₂ hf₂ ha₂ _ := he₂.generation
  have h := Defeq.quotIndDF (η := η) hα₁ hr₁ hβ₁ hf₁ ha₁ hres
  have hb := hβ.extend hβ₁ hβ₂
  have hx := ha.extend ha₁ ha₂
  have ⟨_, hmotive⟩ := hb.regular
  have ⟨⟨_, hquot⟩, ⟨_, hprop⟩⟩ := hmotive.forallE_inv
  exact Defeq.retype hE hΓ (h.symm.trans (.quotIndDF (hα.extend hα₁ hα₂)
    (hr.extend hr₁ hr₂) hb (hf.extend hf₁ hf₂) hx
    (.appDF hquot hprop hb hx (hprop.inst_congr hx)))) he₁

end EqWhenTyped

end

end Metalean
