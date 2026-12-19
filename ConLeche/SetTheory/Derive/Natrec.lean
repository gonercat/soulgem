module

public import ConLeche.SetTheory.Derive.Omega
public import ConLeche.SetTheory.Derive.Graphs

@[expose] public section

/-! # Recursion on `ω` -/

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

noncomputable def natIter (z s : V) : Nat → V
  | 0 => z
  | k + 1 => app (app s (vnat k)) (natIter z s k)

open Classical in
noncomputable def natrec (z s n : V) : V :=
  if h : ∃ k, n = vnat k then natIter z s (Classical.choose h) else empty

theorem natrec_vnat (z s : V) (k : Nat) :
    natrec z s (vnat k) = natIter z s k := by
  unfold natrec
  rw [dite_eq_left ⟨k, rfl⟩]
  congr 1
  exact (vnat_inj (Classical.choose_spec (⟨k, rfl⟩ : ∃ k', (vnat k : V) = vnat k'))).symm

theorem natrec_empty (z s : V) : natrec z s empty = z := by
  have h : (empty : V) = vnat 0 := rfl
  rw [h, natrec_vnat]
  rfl

theorem natrec_vsucc (z s : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    natrec z s (vsucc n) = app (app s n) (natrec z s n) := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  have h : vsucc (vnat k : V) = vnat (k + 1) := rfl
  rw [h, natrec_vnat, natrec_vnat]
  rfl

theorem natrec_mem_vsucc {M z s n : V}
    (hz : z ∈ˢ app M empty)
    (hs : ∀ k, k ∈ˢ (omega : V) → ∀ ih, ih ∈ˢ app M k →
      app (app s k) ih ∈ˢ app M (vsucc k))
    (hn : n ∈ˢ (omega : V)) : natrec z s n ∈ˢ app M n := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  clear hn
  rw [natrec_vnat]
  induction k with
  | zero => exact hz
  | succ k ih =>
    exact hs (vnat k) (vnat_mem_omega k) (natIter z s k) ih

attribute [irreducible] natrec

end ConLeche.SetTheory
