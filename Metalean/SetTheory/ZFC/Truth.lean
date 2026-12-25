/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.SetTheory.ZFC.Basic

public noncomputable section

namespace Metalean.ZFSet

/-- All proof of a true proposition -/
@[simp] abbrev proof : ZFSet := ∅

/-- A false proposition -/
@[simp] abbrev falsum : ZFSet := ∅

/-- A true proposition -/
@[simp] abbrev verum : ZFSet := {proof}

/-- Propositions -/
@[simp] abbrev truth : ZFSet := powerset verum

/-- If z is a proof of a proposition, then it is equal to the canonical proof value -/
@[simp] theorem mem_verum {z : ZFSet} : z ∈ verum ↔ z = proof := by simp

theorem proof_mem_verum : proof ∈ verum := by simp
theorem falsum_mem_truth : falsum ∈ truth := mem_powerset.mpr (empty_subset _)

/-- Propositions are either true or false -/
@[simp] theorem mem_truth {z : ZFSet} : z ∈ truth ↔ z = falsum ∨ z = verum := by
  rw [mem_powerset]
  constructor
  · intro h
    by_cases hz : ∀ w, w ∉ z
    · exact .inl (eq_empty.mpr hz)
    · have ⟨w, hw⟩ := Classical.not_forall_not.mp hz
      have hp : proof ∈ z := mem_verum.mp (h hw) ▸ hw
      exact .inr (ext fun v => ⟨fun hv => h hv, fun hv => mem_verum.mp hv ▸ hp⟩)
  · rintro (rfl | rfl)
    · exact empty_subset _
    · exact fun _ => id

variable {p u v : ZFSet}

/-- If u is a proof of p, then p is a true proposition -/
theorem eq_verum_of_mem (hp : p ∈ truth) (hu : u ∈ p) : p = verum := by
  rcases mem_truth.mp hp with rfl | rfl
  · simp at hu
  · rfl

/-- Proof irrelevance -/
theorem eq_of_mem_truth (hp : p ∈ truth) (hu : u ∈ p) (hv : v ∈ p) :
    u = v := by
  rcases mem_truth.mp hp with rfl | rfl
  · simp at hu
  · exact (mem_verum.mp hu).trans (mem_verum.mp hv).symm

end Metalean.ZFSet
