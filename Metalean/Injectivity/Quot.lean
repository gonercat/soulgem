/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Injectivity.Reflector

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n : Nat} {X : Type} [OmegaCompletePartialOrder X]

theorem Entry.eq_zero_of_quotLevel {entry : Entry ζ .init_quot} {u : Level ℓ}
    (h : entry.quotLevel u = .zero) : u = .zero := by
  cases entry with
  | quot _ legacy =>
    cases legacy with
    | true => exact h
    | false => exact (Level.max_one_ne_zero u h).elim

def liftSpine (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .init_quot) (u v : Level ℓ)
    (α r β f h : Expr ζ ℓ n) : Layer.Spine ζ ℓ n → Layer.Spine ζ ℓ n :=
  Layer.Spine.quotLift η u v (name E Γ (.sort u) α) (name E Γ (Quot.relType α) r)
    (name E Γ (.sort v) β) (name E Γ (.forallE α β.wk) f)
    (name E Γ (Quot.compatType (E.get η).eqHead v α r β f) h)

/-- The quotient of a proposition has one value, at any proof `t` of the proposition. -/
def liftProof (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (f : V ζ ℓ n) : V ζ ℓ n :=
  app f (@Classical.epsilon _ ⟨A⟩ fun t => E[Γ] ⊢ t : A) ⊥

@[scott_rule] theorem ωScottContinuous_liftProof (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n)
    {f : X → V ζ ℓ n} (hf : ωScottContinuous f) : ωScottContinuous fun x => liftProof E Γ A (f x) := by
  unfold liftProof
  scott

@[scott_rule] theorem ωScottContinuous_ite {p : Prop} [Decidable p] {f g : X → V ζ ℓ n}
    (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous fun x => if p then f x else g x := by
  split <;> assumption

def liftAt (k : Layer.Spine ζ ℓ n → Layer.Spine ζ ℓ n) (f : V ζ ℓ n) :
    Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .quotMk t x => app f t x
  | .ne z => pack (.ne (k z))
  | _ => ⊥

@[scott_rule] theorem ωScottContinuous_liftAt {f : X → V ζ ℓ n} {a : X → Layer ζ ℓ n (V ζ ℓ n)}
    (k : Layer.Spine ζ ℓ n → Layer.Spine ζ ℓ n)
    (hf : ωScottContinuous f) (ha : ωScottContinuous a) :
    ωScottContinuous fun x => liftAt k (f x) (a x) := by
  refine (ωScottContinuous.fromProd (f := fun p : V ζ ℓ n × Layer ζ ℓ n (V ζ ℓ n) =>
    liftAt k p.1 p.2) ?_ ?_).comp (ωScottContinuous.prodMk hf ha)
  · intro v
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> scott [liftAt]
  · intro v
    cases v <;> scott [liftAt]

end Metalean
