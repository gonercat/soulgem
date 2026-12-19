module

public import ConLeche.SetModel.TaggedSum
public import ConLeche.SetTheory.Core
public import ConLeche.SetTheory.Derive.Empty

@[expose] public section

/-! # Finite iterates and countable unions (task #188) -/

namespace ConLeche.SetTheory.Tower

universe u

variable {V : Type u} [SetTheory V]

noncomputable def iterF (Φ : V → V) : Nat → V
  | 0 => empty
  | n + 1 => Φ (iterF Φ n)

@[simp] theorem iterF_zero (Φ : V → V) : iterF Φ 0 = empty := rfl
@[simp] theorem iterF_succ (Φ : V → V) (n : Nat) : iterF Φ (n + 1) = Φ (iterF Φ n) := rfl

noncomputable def natUnion (f : Nat → V) : V :=
  sUnion (image (natFibre f) omega)

theorem mem_natUnion {f : Nat → V} {x : V} : x ∈ˢ natUnion f ↔ ∃ n, x ∈ˢ f n := by
  unfold natUnion
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    obtain ⟨n, rfl, hfib⟩ := natFibre_of_mem f hk
    rw [hfib] at hxy
    exact ⟨n, hxy⟩
  · rintro ⟨n, hn⟩
    exact ⟨natFibre f (vnat n), mem_image.mpr ⟨vnat n, vnat_mem_omega n, rfl⟩,
      by rw [natFibre_vnat]; exact hn⟩

theorem natUnion_mem_univ_pos {w : Nat} (hw : w ≠ 0) {f : Nat → V}
    (h : ∀ n, f n ∈ˢ (univ w : V)) : natUnion f ∈ˢ (univ w : V) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  unfold natUnion
  refine (univ_isTGUniverse (Nat.succ_ne_zero w')).famUnion_mem (omega_mem_univ_succ w') ?_
  intro k hk
  obtain ⟨n, rfl, hfib⟩ := natFibre_of_mem f hk
  rw [hfib]
  exact h n

end ConLeche.SetTheory.Tower
