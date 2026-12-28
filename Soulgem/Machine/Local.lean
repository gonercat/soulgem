import Soulgem.Machine.CpuLocal

namespace Soulgem.X86

/-- `f n`, with `n` evaluated first by the kernel. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

def bytesOf : Nat → Nat → List UInt8
  | _, 0 => []
  | N, n + 1 => UInt8.ofNat N :: bytesOf (N >>> 8) n

theorem length_bytesOf (N n : Nat) : (bytesOf N n).length = n := by
  induction n generalizing N <;> simp [bytesOf, *]

set_option autoImplicit true

theorem bytesOf_add (N k j : Nat) : bytesOf N (k + j) = bytesOf N k ++ bytesOf (N >>> (8 * k)) j := by
  induction k generalizing N with
  | zero => simp [bytesOf]
  | succ k ih =>
    rw [show k + 1 + j = (k + j) + 1 by omega]
    simp only [bytesOf, ih, List.cons_append, ← Nat.shiftRight_add]
    rw [show 8 + 8 * k = 8 * (k + 1) by omega]

theorem bytesOf_mod (N k : Nat) : bytesOf (N % 2 ^ (8 * k)) k = bytesOf N k := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih =>
    simp only [bytesOf]
    congr 1
    · apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat']
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    · rw [← ih (N >>> 8), ← ih ((N % _) >>> 8)]
      congr 1
      simp only [Nat.shiftRight_eq_div_pow]
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod]

end Soulgem.X86
