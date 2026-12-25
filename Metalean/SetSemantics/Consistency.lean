/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.SetSemantics.Soundness
public import Metalean.Typing.Env.Within

public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {k : Nat}

/-- `k + 1` universes suffice for the derivations within `k`. -/
theorem Within.not_false (hc : UniverseChain.{u} k) (hE : EnvWF E) {e : Expr ζ 0 0} :
    ¬ Within E (fun _ => False) k .nil e e .falseTy := by
  intro h
  have ⟨_, hk⟩ := hc.exists_universes
  have ⟨ε, hε⟩ := hE.exists_values.{u} fun _ _ _ => ∅
  simpa using (h.sound hE hε (fun _ _ => False.elim) hk ![] .nil).mem

theorem StandardEnv.not_false (hc : ∀ k, UniverseChain.{u} k) (hA : StandardEnv (fun _ => False) E)
    (hE : EnvWF E) : ¬ ∃ e : Expr ζ 0 0, E[.nil] ⊢ e : .falseTy := by
  intro ⟨e, h⟩
  have ⟨k, h⟩ := (hE.eventually_within hA h).exists
  exact h.not_false (hc k) hE

end Metalean
