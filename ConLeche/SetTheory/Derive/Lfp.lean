module

public import ConLeche.SetTheory.Derive.Univ

@[expose] public section

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

theorem univ_mem_of_subset_mem {w : Nat} {y z : V} (hy : y ∈ˢ (univ w : V)) (hz : z ⊆ˢ y) :
    z ∈ˢ (univ w : V) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [univ_zero] at hy ⊢
    rw [mem_univZero] at hy ⊢
    exact hz.trans hy
  · exact (univ_isTGUniverse (Nat.pos_iff_ne_zero.mp hw)).mem_of_subset_mem hy hz

theorem univ_sep_mem {w : Nat} {a : V} {p : V → Prop} (ha : a ∈ˢ (univ w : V)) :
    sep a p ∈ˢ (univ w : V) :=
  univ_mem_of_subset_mem ha sep_subset

end ConLeche.SetTheory
