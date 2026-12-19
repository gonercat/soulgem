module

public import ConLeche.SetModel.TupleTower

@[expose] public section

namespace ConLeche.SetTheory.Tower

universe u

variable {V : Type u} [SetTheory V]

open Classical in
noncomputable def natFibre (f : Nat → V) (k : V) : V :=
  if h : ∃ i, k = vnat i then f (Classical.choose h) else empty

theorem natFibre_vnat (f : Nat → V) (i : Nat) : natFibre f (vnat i) = f i := by
  unfold natFibre
  rw [dite_eq_left ⟨i, rfl⟩]
  congr 1
  exact (vnat_inj (Classical.choose_spec (⟨i, rfl⟩ : ∃ i', (vnat i : V) = vnat i'))).symm

theorem natFibre_of_mem (f : Nat → V) {k : V} (hk : k ∈ˢ (omega : V)) :
    ∃ i, k = vnat i ∧ natFibre f k = f i := by
  obtain ⟨i, rfl⟩ := mem_omega_iff.mp hk
  exact ⟨i, rfl, natFibre_vnat f i⟩

noncomputable def sumSet (w : Nat) (f : Nat → V) : V :=
  sigmaSet w omega (natFibre f)

noncomputable def inj (i : Nat) (a : V) : V := spair (vnat i) a

theorem inj_mem {w : Nat} (hw : w ≠ 0) {f : Nat → V} {i : Nat} {a : V}
    (ha : a ∈ˢ f i) : inj i a ∈ˢ sumSet w f := by
  unfold inj sumSet
  refine spair_mem hw (vnat_mem_omega i) ?_
  rw [natFibre_vnat]
  exact ha

theorem pt_mem_sumSet_zero {f : Nat → V} {i : Nat} {a : V} (ha : a ∈ˢ f i) :
    (pt : V) ∈ˢ sumSet 0 f := by
  unfold sumSet
  exact pt_mem_sigma (a := vnat i) (b := a) (vnat_mem_omega i)
    (by rw [natFibre_vnat]; exact ha)

theorem sumSet_elim {w : Nat} (hw : w ≠ 0) {f : Nat → V} {x : V}
    (hx : x ∈ˢ sumSet w f) : ∃ i a, a ∈ˢ f i ∧ x = inj i a := by
  unfold sumSet at hx
  obtain ⟨k, a, hk, ha, -, hpos⟩ := mem_sigma_elim hx
  obtain ⟨i, rfl, hfib⟩ := natFibre_of_mem f hk
  rw [hfib] at ha
  exact ⟨i, a, ha, hpos hw⟩

theorem sumSet_zero_elim {f : Nat → V} {x : V} (hx : x ∈ˢ sumSet 0 f) :
    x = pt ∧ ∃ i a, a ∈ˢ f i := by
  unfold sumSet at hx
  obtain ⟨k, a, hk, ha, hz, -⟩ := mem_sigma_elim hx
  obtain ⟨i, rfl, hfib⟩ := natFibre_of_mem f hk
  rw [hfib] at ha
  exact ⟨hz rfl, i, a, ha⟩

theorem inj_inj {i j : Nat} {a b : V} (h : inj i a = inj j b) : i = j ∧ a = b := by
  unfold inj at h
  have h1 := congrArg sfst h
  have h2 := congrArg ssnd h
  rw [sfst_spair, sfst_spair] at h1
  rw [ssnd_spair, ssnd_spair] at h2
  exact ⟨vnat_inj h1, h2⟩

theorem sumSet_mem_univ {w : Nat} (hw : w ≠ 0) {f : Nat → V}
    (hf : ∀ i, f i ∈ˢ (univ w : V)) : sumSet w f ∈ˢ (univ w : V) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hω : (omega : V) ∈ˢ univ (w' + 1) := omega_mem_univ_succ w'
  have h := sigma_mem_univ (u := w' + 1) (v := w' + 1) (B := natFibre f) hω (fun k hk => by
    obtain ⟨i, rfl, hfib⟩ := natFibre_of_mem f hk
    rw [hfib]
    exact hf i)
  rwa [show Nat.max (w' + 1) (w' + 1) = w' + 1 from Nat.max_self _] at h

theorem sumSet_zero_mem_univZero (f : Nat → V) : sumSet 0 f ∈ˢ (univZero : V) := by
  unfold sumSet
  rw [sigmaSet_zero]
  exact truthVal_mem_univZero _

example {w : Nat} (hw : w ≠ 0) {x : V} (hx : x ∈ˢ sumSet w (fun _ => (empty : V))) : False := by
  obtain ⟨i, a, ha, -⟩ := sumSet_elim hw hx
  exact not_mem_empty a ha

example (a b : V) : inj 0 a ≠ inj 1 b := fun h => by
  have := (inj_inj h).1
  omega

end ConLeche.SetTheory.Tower
