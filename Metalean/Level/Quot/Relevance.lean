/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Level.Quot.Basic

@[expose] public section

namespace Metalean.Level

variable {ℓ : Nat}

@[simp] noncomputable def rel (u : Level ℓ) : Bool := decide (u ≠ zero)

theorem max_one_ne_zero (u : Level ℓ) : Level.max .one u ≠ .zero := by
  intro h
  have he := congrArg (eval fun _ => 1) h
  simp at he

theorem imax_eq_zero_iff (u v : Level ℓ) : u.imax v = zero ↔ v = zero := by
  constructor
  · intro h
    exact ext fun ν => by simpa using congrArg (eval ν) h
  · intro rfl
    exact ext <| by simp

@[simp] theorem rel_imax (u v : Level ℓ) : (u.imax v).rel = v.rel := by
  simp [imax_eq_zero_iff]

end Metalean.Level
