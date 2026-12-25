/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.SetSemantics.Context
public import Metalean.SetSemantics.Group
public import Metalean.Typing.Inductive.Rule

@[expose] public section

/-! What the model of a block needs from the containers it is nested in. -/

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet

variable {ζ : Sigs} {ℓ n m : Nat} {ι : IndSig} {E : Env ζ} {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat}
  {J : TypingRel ζ ℓ}

def Sem (J : TypingRel ζ ℓ) (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n}, J Γ a b t →
    ∀ θ, ε[ν] ⊨ θ : Γ → ε[ν; θ] ⊨ a ≡ b : t

structure ContainerOK (E : Env ζ) (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) (η : Head ζ (.inductive ι))
    (us : Fin ι.nlevels → Level ℓ) : Prop where
  level : (ε.get η us).level = (E.get η).block.level{us}.eval ν
  fieldLevel : (E.get η).block.level{us}.eval ν ≠ 0 → ∀ s c f,
    ((E.get η).block.types.fieldLevel s c f){us}.eval ν ≤ (E.get η).block.level{us}.eval ν
  own : ∀ π, ε[ν] ⊨ π : (E.get η).block.params{us} → ∃ V,
    ((E.get η).block.types.sem (ε.instL us) (Level.eval ν ∘ us) π).IsLfp V ∧
      ∀ s xs, (ε.get η us).block π s xs = Aczel.apps (V s) xs

namespace IndArgs

abbrev types (E : Env ζ) (a : IndArgs ζ ℓ n ι) : Group ζ ℓ n ι.types :=
  (a.block E).types.inst a.levels a.params

abbrev ParamsOK (E : Env ζ) (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) (a : IndArgs ζ ℓ n ι) (θ : Slots.{u} n) :
    Prop :=
  ε[ν] ⊨ (ε[ν; θ]⟦a.params ·⟧) : (a.block E).params{a.levels}

theorem types_sem (a : IndArgs ζ ℓ n ι) (θ : Slots.{u} n) : (a.types E).sem ε ν θ =
    (a.block E).types.sem (ε.instL a.levels) (Level.eval ν ∘ a.levels) (ε[ν; θ]⟦a.params ·⟧) :=
  Group.sem_inst ..

theorem types_ren (a : IndArgs ζ ℓ m ι) (ρ : Ren m n) (θ : Slots.{u} n) :
    ((a.subst fun v => .var (ρ v)).types E).sem ε ν θ = (a.types E).sem ε ν fun v => θ (ρ v) := by
  rw [types_sem, types_sem]
  simp only [Subst.comp, Expr.denote_subst, Expr.denote]

end IndArgs

theorem ContainerOK.at {a : IndArgs ζ ℓ n ι} (h : ContainerOK E ε ν a.head a.levels) {θ : Slots.{u} n}
    (hp : a.ParamsOK E ε ν θ) : ∃ V, ((a.types E).sem ε ν θ).IsLfp V ∧
      ∀ s is, ε[ν; θ]⟦a.ind s is⟧ = Aczel.apps (V s) (ε[ν; θ]⟦is ·⟧) := by
  have ⟨V, hV, e⟩ := h.own _ hp
  exact ⟨V, a.types_sem (E := E) θ ▸ hV, fun s is => e s _⟩

theorem ArgsEq.ok {Γ : Ctx ζ ℓ 0 n} {a a' : IndArgs ζ ℓ n ι} (h : ArgsEq J E Γ a a') (hJ : Sem J ε ν)
    {θ : Slots.{u} n} (hθ : ε[ν] ⊨ θ : Γ) : a.ParamsOK E ε ν θ :=
  SemCtx.params fun p => (hJ (h.params p) θ hθ).mem

theorem ArgsEq.container {Γ : Ctx ζ ℓ 0 n} {a a' : IndArgs ζ ℓ n ι} (h : ArgsEq J E Γ a a')
    (hc : ContainerOK E ε ν a'.head a'.levels) : ContainerOK E ε ν a.head a.levels := by
  rwa [h.head, h.levels]

theorem ArgsEq.sem {Γ : Ctx ζ ℓ 0 n} {a a' : IndArgs ζ ℓ n ι} (h : ArgsEq J E Γ a a') (hJ : Sem J ε ν)
    {θ : Slots.{u} n} (hθ : ε[ν] ⊨ θ : Γ) : (a.types E).sem ε ν θ = (a'.types E).sem ε ν θ := by
  have hp : (ε[ν; θ]⟦a.params ·⟧) = (ε[ν; θ]⟦a'.params ·⟧) := funext fun p => (hJ (h.params p) θ hθ).eq
  obtain ⟨η, us, ps⟩ := a
  obtain ⟨η', us', ps'⟩ := a'
  obtain ⟨h₁, h₂, _⟩ := h
  dsimp only at h₁ h₂ hp
  subst h₁ h₂
  rw [IndArgs.types_sem, IndArgs.types_sem]
  dsimp only
  rw [hp]

theorem Expr.Only.denote {P : Var n → Prop} {e : Expr ζ ℓ n} (h : e.Only P) {θ θ' : Slots.{u} n}
    (hθ : ∀ v, P v → θ v = θ' v) : ε[ν; θ]⟦e⟧ = ε[ν; θ']⟦e⟧ := by
  obtain ⟨m, ρ, e₀, rfl, hP⟩ := h
  rw [Expr.denote_rename, Expr.denote_rename]
  congr 1
  exact funext fun v => hθ _ (hP v)

end Metalean
