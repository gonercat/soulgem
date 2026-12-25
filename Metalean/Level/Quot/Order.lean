/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Level.Quot.Basic
public import Metalean.Order.Basic

public section

namespace Metalean.Level

variable {ℓ : Nat}

instance : PartialOrder (Level ℓ) where
  le l₁ l₂ := ∀ ν, l₁.eval ν ≤ l₂.eval ν
  le_refl _ _ := Nat.le_refl _
  le_trans _ _ _ h h' ν := Nat.le_trans (h ν) (h' ν)
  le_antisymm _ _ h h' := Level.ext fun ν => Nat.le_antisymm (h ν) (h' ν)

end Metalean.Level
