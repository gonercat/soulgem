module

public import ConLeche.SetTheory.Core

@[expose] public section

/-! # The empty set, derived -/

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

theorem empty_exists : ∃ e : V, ∀ z, ¬ z ∈ˢ e := by
  obtain ⟨htrans, -, -, -⟩ := univChain_tg (V := V) 1
  obtain ⟨y, hy, hmin⟩ :=
    regularity (univChain (V := V) 1) ⟨univChain 0, univChain_mem 0⟩
  exact ⟨y, fun z hz => hmin ⟨z, hz, htrans y z hy hz⟩⟩

noncomputable def empty : V := Classical.choose empty_exists

theorem not_mem_empty (z : V) : ¬ z ∈ˢ (empty : V) :=
  Classical.choose_spec empty_exists z

theorem eq_empty {x : V} (h : ∀ z, ¬ z ∈ˢ x) : x = empty :=
  ext fun z => ⟨fun hz => absurd hz (h z), fun hz => absurd hz (not_mem_empty z)⟩

theorem ne_empty_of_mem {x z : V} (h : z ∈ˢ x) : x ≠ empty :=
  fun he => not_mem_empty z (he ▸ h)

theorem empty_subset (x : V) : (empty : V) ⊆ˢ x :=
  fun z hz => absurd hz (not_mem_empty z)

theorem not_mem_self (x : V) : ¬ x ∈ˢ x := by
  intro hx
  obtain ⟨y, hy, hmin⟩ := regularity (upair x x) ⟨x, mem_upair.mpr (Or.inl rfl)⟩
  have hyx : y = x := by rcases mem_upair.mp hy with h | h <;> exact h
  subst hyx
  exact hmin ⟨y, hx, mem_upair.mpr (Or.inl rfl)⟩

attribute [irreducible] empty

theorem no_two_cycle {a b : V} (hab : a ∈ˢ b) (hba : b ∈ˢ a) : False := by
  obtain ⟨y, hy, hmin⟩ := regularity (upair a b) ⟨a, mem_upair.mpr (Or.inl rfl)⟩
  rcases mem_upair.mp hy with h | h <;> subst h
  · exact hmin ⟨b, hba, mem_upair.mpr (Or.inr rfl)⟩
  · exact hmin ⟨a, hab, mem_upair.mpr (Or.inl rfl)⟩

end ConLeche.SetTheory
