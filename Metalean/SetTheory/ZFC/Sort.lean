/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Level.Quot.Nat
public import Metalean.Order.Eventually
public import Metalean.SetTheory.ZFC.Universe

public section

universe u v

variable [Metalean.Universes.{u}]

namespace Metalean.ZFSet

/-- Denotation of `Type u` -/
@[expose] noncomputable def type (n : Nat) : ZFSet.{u} := Universes.seq n

@[inherit_doc] scoped notation "U_ " => type

variable {n m k : Nat} {x y : ZFSet.{u}}

theorem type_isUniverse (n : Nat) : IsUniverse (U_ n) := Universes.isUniverse n

theorem mem_type_of_mem (hx : x ∈ U_ n) (hy : y ∈ x) : y ∈ U_ n := (type_isUniverse n).trans hx hy

theorem mem_type_of_subset (hy : y ∈ U_ n) (h : x ⊆ y) : x ∈ U_ n := (type_isUniverse n).subset hy h

theorem powerset_mem_type (hx : x ∈ U_ n) : powerset x ∈ U_ n := (type_isUniverse n).powerset hx

theorem singleton_mem_type (hx : x ∈ U_ n) : {x} ∈ U_ n := (type_isUniverse n).singleton hx

theorem type_mono (h : m ≤ n) : U_ m ⊆ U_ n := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => Universes.subset _ (ih h)

theorem empty_mem_type : ∅ ∈ U_ n := (type_isUniverse n).empty

theorem Aczel.pi_mem_type {a : ZFSet.{u}} {b : ZFSet → ZFSet} (ha : a ∈ U_ n) (hb : ∀ x ∈ a, b x ∈ U_ n) :
    pi a b ∈ U_ n := (type_isUniverse n).pi ha hb

theorem truth_mem_type (n : Nat) : truth ∈ U_ n := (type_isUniverse n).truth

/-- Denotation of `Sort u` -/
@[expose] noncomputable def sort : Nat → ZFSet.{u}
  | 0 => truth
  | n + 1 => U_ n

@[inherit_doc] scoped notation "S_ " => sort

theorem sort_mem_succ (h : Universes.StrictBelow.{u} k) : ∀ {n : Nat}, n ≤ k → S_ n ∈ S_ (n + 1)
  | 0, _ => truth_mem_type 0
  | n + 1, hn => h n hn

theorem mem_type_of_mem_sort (h : n ≤ k + 1) (hx : x ∈ S_ n) : x ∈ U_ k := by
  cases n with
  | zero => exact mem_type_of_mem (truth_mem_type k) hx
  | succ _ => exact type_mono (Nat.le_of_succ_le_succ h) hx

theorem pi_mem_sort_imax {lA lB : Nat} {a : ZFSet.{u}} {b : ZFSet → ZFSet} (ha : a ∈ S_ lA)
    (hb : ∀ x ∈ a, b x ∈ S_ lB) : Aczel.pi a b ∈ S_ (Nat.imax lA lB) := by
  cases lB with
  | zero => exact Aczel.pi_mem_truth hb
  | succ m =>
    have hsucc : Nat.max lA (m + 1) = Nat.max lA (m + 1) - 1 + 1 :=
      (Nat.succ_pred_eq_of_pos (Nat.le_trans (Nat.le_add_left 1 m) (Nat.le_max_right _ _))).symm
    rw [Nat.imax_succ_right, hsucc]
    refine Aczel.pi_mem_type (mem_type_of_mem_sort ?_ ha) fun x hx => mem_type_of_mem_sort ?_ (hb x hx)
    · exact hsucc ▸ Nat.le_max_left lA (m + 1)
    · exact hsucc ▸ Nat.le_max_right lA (m + 1)

/-- What holds for all sets closed over some member of `U_ k`. -/
@[expose] def closed (k : Nat) : Filter ZFSet.{u} where
  holds P := ∃ S ∈ U_ k, ∀ W, Closed S W → P W
  of_forall h := ⟨∅, empty_mem_type, fun W _ => h W⟩
  mono h k := have ⟨S, hS, h⟩ := h; ⟨S, hS, fun W hW => k W (h W hW)⟩
  and h k := by
    have ⟨S, hS, h⟩ := h
    have ⟨T, hT, k⟩ := k
    exact ⟨S ∪ T, (type_isUniverse _).union hS hT, fun W hW =>
      ⟨h W (hW.mono fun _ hx => mem_union.mpr (.inl hx)), k W (hW.mono fun _ hx => mem_union.mpr (.inr hx))⟩⟩

theorem eventually_closed {S : ZFSet} (hS : S ∈ U_ k) : ∀ᶠ W in closed k, Closed S W := ⟨S, hS, fun _ h => h⟩

theorem exists_mem_type_of_eventually {P : ZFSet → Prop} (h : ∀ᶠ W in closed k, P W) : ∃ W ∈ U_ k, P W :=
  have ⟨_, hS, h⟩ := h
  have ⟨W, hW, hc⟩ := Closed.exists_mem (type_isUniverse k) hS
  ⟨W, hW, h W hc⟩

theorem eventually_all_of_small {T : Type v} {P : T → ZFSet.{u} → Prop} (hT : Small (U_ k) T)
    (h : ∀ t, ∀ᶠ W in closed k, P t W) : ∀ᶠ W in closed k, ∀ t, P t W := by
  have ⟨w, hw, he⟩ := hT.range (type_isUniverse k) (f := fun t => (h t).choose) fun t => (h t).choose_spec.1
  exact ⟨⋃₀ w, (type_isUniverse k).sUnion hw, fun W hW t => (h t).choose_spec.2 W
    (hW.mono fun _ hx => mem_sUnion.mpr ⟨_, (he _).mpr ⟨t, rfl⟩, hx⟩)⟩

end Metalean.ZFSet
