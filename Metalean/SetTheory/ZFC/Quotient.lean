/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.SetTheory.ZFC.Function

@[expose] public noncomputable section

namespace Metalean.ZFSet

universe u v

variable {a c x y v : ZFSet.{u}} {r : ZFSet → ZFSet → Prop}

def equivClosure (a : ZFSet) (r : ZFSet → ZFSet → Prop) (x : ZFSet) : ZFSet :=
  a.sep fun y => Quot.mk (fun x y => x ∈ a ∧ y ∈ a ∧ r x y) x = Quot.mk _ y

theorem equivClosure_subset : equivClosure a r x ⊆ a := sep_subset

theorem self_mem_equivClosure (hx : x ∈ a) : x ∈ equivClosure a r x :=
  mem_sep.mpr ⟨hx, rfl⟩

theorem equivClosure_eq_of_rel (hx : x ∈ a) (hy : y ∈ a) (hr : r x y) :
    equivClosure a r x = equivClosure a r y := by
  rw [equivClosure, equivClosure, Quot.sound ⟨hx, hy, hr⟩]

theorem eq_of_mem_equivClosure {β : Type v} {f : ZFSet → β}
    (hcompat : ∀ x ∈ a, ∀ y ∈ a, r x y → f x = f y)
    (hv : v ∈ equivClosure a r x) : f v = f x := by
  exact congrArg (Quot.lift f fun _ _ h => hcompat _ h.1 _ h.2.1 h.2.2) (mem_sep.mp hv).2.symm

noncomputable def quotient (a : ZFSet) (r : ZFSet → ZFSet → Prop) : ZFSet :=
  image (equivClosure a r) a

@[simp] theorem mem_quotient : c ∈ quotient a r ↔ ∃ x ∈ a, c = equivClosure a r x := by
  simp [quotient, eq_comm]

noncomputable def quotientLift (f : ZFSet → ZFSet) (c : ZFSet) : ZFSet :=
  ⋃₀ image f c

theorem quotientLift_equivClosure {f : ZFSet → ZFSet} (hx : x ∈ a)
    (hcompat : ∀ x ∈ a, ∀ y ∈ a, r x y → f x = f y) :
    quotientLift f (equivClosure a r x) = f x := by
  ext z
  exact mem_sUnion_image.trans ⟨fun ⟨_, hy, hz⟩ => eq_of_mem_equivClosure hcompat hy ▸ hz,
    fun hz => ⟨x, self_mem_equivClosure hx, hz⟩⟩

end Metalean.ZFSet
