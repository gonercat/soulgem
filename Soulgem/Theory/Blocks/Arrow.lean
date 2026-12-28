module

public import Soulgem.Theory.Blocks.GroupOpen

/-! The hypotheses of a minor premise do not read each other, and a hypothesis at a greater depth is the lifted one. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

namespace Tree

end Tree

section

variable (S : DSkel) {b : RawBlock} {ls : List RawLevel} {c : Tree → Tree → Tree} (hc : IsBinder c) {H : Nat → Nat × Nat → List Tree → Tree → Tree} {D a g f : Nat}

def FormReads (S : DSkel) (T f i : Nat) : Prop := i < f ∨ f + T ≤ i ∧ i < f + T + S.np

theorem varsAt_lift {D a k j : Nat} (h : a + k ≤ D) : varsAt (D + j) a k = (varsAt D a k).map (·.lift j 0) := by
  simp only [varsAt, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  simp only [Function.comp, Tree.lift, Nat.not_lt_zero, ite_false]
  congr 1; omega

end

end Soulgem
