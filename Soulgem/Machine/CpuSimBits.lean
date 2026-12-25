import Soulgem.Machine.CpuSimArg

set_option autoImplicit true

namespace Soulgem.X86

theorem mask_bit (n k i : Nat) : (BitVec.ofNat n (2 ^ k - 1)).getLsbD i = (decide (i < n) && decide (i < k)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]

theorem count_below (k n : Nat) (h : k ≤ n) : ((List.range n).filter (· < k)).length = k := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hk : k ≤ n
    · rw [ih hk]; simp [show ¬ n < k by omega]
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.2 fun x hx => by simpa using Nat.lt_succ_of_lt (List.mem_range.1 hx)]; simp

theorem zeros_eq {n : Nat} (v : BitVec n) (hv : v ≠ 0) :
    Cpu.count (fun i => v &&& .ofNat n (2 ^ (i + 1) - 1) == 0) n = lowZeros v := by
  have some_bit : ∃ i < n, v.getLsbD i = true := by
    refine Classical.byContradiction fun h => hv (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    simpa using fun h' => h ⟨i, hi, h'⟩
  unfold lowZeros
  cases hf : (List.range n).find? v.getLsbD with
  | none =>
    obtain ⟨i, hi, hb⟩ := some_bit
    exact absurd hb (by simpa using List.find?_eq_none.1 hf i (List.mem_range.2 hi))
  | some k =>
    obtain ⟨hb, hk, hl⟩ := List.find?_range_eq_some.1 hf
    have hk := List.mem_range.1 hk
    show _ = k
    refine (congrArg List.length (List.filter_congr fun i hi => ?_)).trans (count_below k n (Nat.le_of_lt hk))
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h0
      refine Nat.lt_of_not_le fun hle => ?_
      have := congrArg (·.getLsbD k) h0
      simp only [BitVec.getLsbD_and, mask_bit, hb, hk, show k < i + 1 by omega] at this
      simp at this
    · intro hlt
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_and, mask_bit]
      by_cases h : j < i + 1
      · have := hl j (by omega)
        simp_all
      · simp [h]

end Soulgem.X86
