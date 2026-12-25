module

/-! The native operations from `mac` (`x * y + w`) and `ncmp`. Core Lean only. -/

@[expose] public section

namespace Soulgem.R

variable {a b r q s t u v p k : Nat}

theorem div_mod_of (h : q * b + r = a) (hr : r < b) : a / b = q ∧ a % b = r := by
  subst h
  rw [Nat.mul_comm]
  exact ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

theorem shiftLeft_of (hp : 2 ^ k = p) (h : a * p + 0 = r) : a <<< k = r := by
  rw [Nat.shiftLeft_eq, hp]; omega
end Soulgem.R
