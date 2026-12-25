/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* mathlib, Mathlib/SetTheory/ZFC/Basic.lean
  Copyright (c) 2018 Mario Carneiro. Authors: Mario Carneiro. Apache 2.0.
* mathlib, Mathlib/SetTheory/ZFC/PSet.lean
  Copyright (c) 2018 Mario Carneiro. Authors: Mario Carneiro. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

@[expose] public noncomputable section

universe u

namespace Metalean

inductive PSet : Type (u + 1)
  | mk (α : Type u) (A : α → PSet)

namespace PSet

def Equiv : PSet.{u} → PSet.{u} → Prop
  | mk _ A, mk _ B => (∀ a, ∃ b, Equiv (A a) (B b)) ∧ ∀ b, ∃ a, Equiv (A a) (B b)

theorem Equiv.refl : ∀ x, Equiv x x
  | mk _ A => ⟨fun a => ⟨a, refl (A a)⟩, fun a => ⟨a, refl (A a)⟩⟩

theorem Equiv.symm : ∀ {x y}, Equiv x y → Equiv y x
  | mk _ _, mk _ _, ⟨h, k⟩ =>
    ⟨fun b => (k b).imp fun _ h => h.symm, fun a => (h a).imp fun _ h => h.symm⟩

theorem Equiv.trans : ∀ {x y z}, Equiv x y → Equiv y z → Equiv x z
  | mk _ _, mk _ _, mk _ _, ⟨h, k⟩, ⟨h', k'⟩ =>
    ⟨fun a => have ⟨b, e⟩ := h a; (h' b).imp fun _ e' => e.trans e',
      fun c => have ⟨b, e'⟩ := k' c; (k b).imp fun _ e => e.trans e'⟩

instance setoid : Setoid PSet := ⟨Equiv, Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- The same set, one Lean universe further up. -/
def lift : PSet.{u} → PSet.{u + 1}
  | mk α A => mk (ULift.{u + 1} α) fun a => (A a.down).lift

theorem lift_equiv : ∀ {x y : PSet.{u}}, x.lift.Equiv y.lift ↔ x.Equiv y
  | mk _ A, mk _ B => by
    have h a b := lift_equiv (x := A a) (y := B b)
    simp only [lift, Equiv, h]
    exact ⟨fun ⟨k, l⟩ => ⟨fun a => (k ⟨a⟩).elim fun b e => ⟨b.down, e⟩, fun b => (l ⟨b⟩).elim fun a e => ⟨a.down, e⟩⟩,
      fun ⟨k, l⟩ => ⟨fun a => (k a.down).elim fun b e => ⟨⟨b⟩, e⟩, fun b => (l b.down).elim fun a e => ⟨⟨a⟩, e⟩⟩⟩

end PSet

def ZFSet : Type (u + 1) := Quotient PSet.setoid.{u}

namespace ZFSet

def rep (x : ZFSet.{u}) : PSet.{u} := (Quotient.exists_rep x).choose

theorem mk_rep (x : ZFSet.{u}) : .mk _ x.rep = x := (Quotient.exists_rep x).choose_spec

theorem rep_equiv {x y : ZFSet.{u}} : x.rep.Equiv y.rep ↔ x = y :=
  ⟨fun h => (mk_rep x).symm.trans ((Quotient.sound h).trans (mk_rep y)), fun h => h ▸ .refl _⟩

def range {ι : Type u} (f : ι → ZFSet.{u}) : ZFSet.{u} := .mk _ (.mk ι fun i => (f i).rep)

theorem exists_range (x : ZFSet.{u}) : ∃ (ι : Type u) (f : ι → ZFSet.{u}), range f = x := by
  induction x using Quotient.ind with
  | _ x =>
    cases x with
    | mk α A =>
      have h (a) : PSet.Equiv (rep (.mk _ (A a))) (A a) := Quotient.exact (mk_rep _)
      exact ⟨α, fun a => .mk _ (A a), Quotient.sound ⟨fun a => ⟨a, h a⟩, fun a => ⟨a, h a⟩⟩⟩

def Index (x : ZFSet.{u}) : Type u := (exists_range x).choose

def elem (x : ZFSet.{u}) : x.Index → ZFSet.{u} := (exists_range x).choose_spec.choose

theorem range_elem (x : ZFSet.{u}) : range x.elem = x := (exists_range x).choose_spec.choose_spec

instance : Membership ZFSet ZFSet := ⟨fun x y => ∃ i, x.elem i = y⟩

variable {x y z a b : ZFSet.{u}}

theorem elem_mem (i : x.Index) : x.elem i ∈ x := ⟨i, rfl⟩

theorem range_eq {ι κ : Type u} {f : ι → ZFSet.{u}} {g : κ → ZFSet.{u}} :
    range f = range g ↔ (∀ i, ∃ j, f i = g j) ∧ ∀ j, ∃ i, f i = g j := by
  refine ⟨fun h => ?_, fun h => Quotient.sound ?_⟩
  · have h : PSet.Equiv _ _ := Quotient.exact h
    simpa only [PSet.Equiv, rep_equiv] using h
  · change PSet.Equiv _ _
    simpa only [PSet.Equiv, rep_equiv] using h

@[simp] theorem mem_range {ι : Type u} {f : ι → ZFSet.{u}} : x ∈ range f ↔ ∃ i, f i = x := by
  have h := range_eq.mp (range_elem (range f))
  constructor
  · rintro ⟨i, rfl⟩
    exact (h.1 i).imp fun _ => Eq.symm
  · rintro ⟨i, rfl⟩
    exact h.2 i

@[ext] theorem ext (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := by
  rw [← range_elem x, ← range_elem y, range_eq]
  exact ⟨fun i => ((h _).mp (elem_mem i)).imp fun _ => Eq.symm, fun j => (h _).mpr (elem_mem j)⟩

instance : CoeSort ZFSet.{u} (Type (u + 1)) := ⟨fun x => {y // y ∈ x}⟩

instance : HasSubset ZFSet := ⟨fun x y => ∀ ⦃z⦄, z ∈ x → z ∈ y⟩

@[refl] theorem Subset.refl (x : ZFSet.{u}) : x ⊆ x := fun _ h => h

theorem Subset.trans (h : x ⊆ y) (k : y ⊆ z) : x ⊆ z := fun _ hz => k (h hz)

def sep (p : ZFSet → Prop) (x : ZFSet.{u}) : ZFSet.{u} := range fun i : {i // p (x.elem i)} => x.elem i.val

@[simp] theorem mem_sep {p : ZFSet → Prop} : y ∈ x.sep p ↔ y ∈ x ∧ p y := by
  simp only [sep, mem_range]
  exact ⟨fun ⟨⟨i, h⟩, e⟩ => e ▸ ⟨elem_mem i, h⟩, fun ⟨⟨i, e⟩, h⟩ => ⟨⟨i, e ▸ h⟩, e⟩⟩

theorem sep_subset {p : ZFSet → Prop} : x.sep p ⊆ x := fun _ h => (mem_sep.mp h).1

def image (f : ZFSet.{u} → ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} := range fun i => f (x.elem i)

@[simp] theorem mem_image {f : ZFSet.{u} → ZFSet.{u}} : y ∈ image f x ↔ ∃ z ∈ x, f z = y := by
  simp only [image, mem_range]
  exact ⟨fun ⟨i, e⟩ => ⟨_, elem_mem i, e⟩, fun ⟨_, ⟨i, e⟩, h⟩ => ⟨i, e ▸ h⟩⟩

def powerset (x : ZFSet.{u}) : ZFSet.{u} :=
  range fun s : x.Index → Prop => range fun i : {i // s i} => x.elem i.val

@[simp] theorem mem_powerset : y ∈ powerset x ↔ y ⊆ x := by
  simp only [powerset, mem_range]
  constructor
  · rintro ⟨s, rfl⟩ z hz
    obtain ⟨i, rfl⟩ := mem_range.mp hz
    exact elem_mem _
  · intro h
    refine ⟨fun i => x.elem i ∈ y, ext fun z => mem_range.trans ⟨?_, fun hz => ?_⟩⟩
    · rintro ⟨i, rfl⟩
      exact i.property
    · obtain ⟨i, rfl⟩ := h hz
      exact ⟨⟨i, hz⟩, rfl⟩

def sUnion (x : ZFSet.{u}) : ZFSet.{u} := range fun p : (i : x.Index) × (x.elem i).Index => (x.elem p.1).elem p.2

@[inherit_doc] scoped prefix:110 "⋃₀ " => sUnion

@[simp] theorem mem_sUnion : y ∈ ⋃₀ x ↔ ∃ z ∈ x, y ∈ z := by
  simp only [sUnion, mem_range]
  constructor
  · exact fun ⟨⟨i, j⟩, e⟩ => ⟨_, elem_mem i, j, e⟩
  · rintro ⟨_, ⟨i, rfl⟩, j, e⟩
    exact ⟨⟨i, j⟩, e⟩

theorem mem_sUnion_image {f : ZFSet.{u} → ZFSet.{u}} : y ∈ ⋃₀ image f x ↔ ∃ z ∈ x, y ∈ f z := by
  simp only [mem_sUnion, mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, e⟩, h⟩ => ⟨z, hz, e ▸ h⟩, fun ⟨z, hz, h⟩ => ⟨_, ⟨z, hz, rfl⟩, h⟩⟩

instance : EmptyCollection ZFSet := ⟨range (ι := PEmpty) nofun⟩
instance : Inhabited ZFSet := ⟨∅⟩
instance : Singleton ZFSet ZFSet := ⟨fun x => range fun _ : PUnit => x⟩
instance : Union ZFSet.{u} := ⟨fun x y => range (Sum.elim x.elem y.elem)⟩
instance : Insert ZFSet.{u} ZFSet.{u} := ⟨fun x y => {x} ∪ y⟩

@[simp] theorem notMem_empty (x : ZFSet) : x ∉ (∅ : ZFSet) := fun h => (mem_range.mp h).elim nofun

@[simp] theorem mem_singleton : x ∈ ({y} : ZFSet) ↔ x = y :=
  mem_range.trans ⟨fun ⟨_, e⟩ => e.symm, fun e => ⟨⟨⟩, e.symm⟩⟩

@[simp] theorem mem_union : z ∈ x ∪ y ↔ z ∈ x ∨ z ∈ y := by
  refine mem_range.trans ⟨?_, ?_⟩
  · rintro ⟨i | i, rfl⟩
    · exact .inl (elem_mem i)
    · exact .inr (elem_mem i)
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩

@[simp] theorem mem_insert : z ∈ (insert x y : ZFSet) ↔ z = x ∨ z ∈ y := mem_union.trans (or_congr_left mem_singleton)

theorem eq_empty : x = ∅ ↔ ∀ y, y ∉ x :=
  ⟨fun h => h ▸ notMem_empty, fun h => ext fun y => ⟨fun k => (h y k).elim, fun k => (notMem_empty y k).elim⟩⟩

theorem empty_subset (x : ZFSet) : ∅ ⊆ x := fun y h => (notMem_empty y h).elim

theorem singleton_inj : ({x} : ZFSet) = {y} ↔ x = y :=
  ⟨fun h => mem_singleton.mp (h ▸ mem_singleton.mpr rfl), fun h => h ▸ rfl⟩

def pair (x y : ZFSet.{u}) : ZFSet.{u} := {{x}, {x, y}}

theorem mem_pair : z ∈ pair x y ↔ z = {x} ∨ z = {x, y} := mem_insert.trans (or_congr_right mem_singleton)

@[simp] theorem pair_inj : pair x y = pair a b ↔ x = a ∧ y = b := by
  refine ⟨fun h => ?_, fun ⟨h, k⟩ => h ▸ k ▸ rfl⟩
  have e (w : ZFSet) : (w = {x} ∨ w = {x, y}) ↔ (w = {a} ∨ w = {a, b}) := by
    rw [← mem_pair, ← mem_pair, h]
  have s {p q r : ZFSet} (h : ({p, q} : ZFSet) = {r}) : p = r ∧ q = r := by
    constructor <;> refine mem_singleton.mp (h ▸ ?_) <;> simp
  have hx : x = a := by
    rcases (e {x}).mp (.inl rfl) with h | h
    · exact singleton_inj.mp h
    · exact (s h.symm).1.symm
  subst hx
  refine ⟨rfl, ?_⟩
  have hy : y ∈ ({x, b} : ZFSet) ∨ y = x := by
    rcases (e {x, y}).mp (.inr rfl) with h | h
    · exact .inr (s h).2
    · exact .inl (h ▸ by simp)
  have hb : b ∈ ({x, y} : ZFSet) ∨ b = x := by
    rcases (e {x, b}).mpr (.inr rfl) with h | h
    · exact .inr (s h).2
    · exact .inl (h ▸ by simp)
  simp only [mem_insert, mem_singleton] at hy hb
  grind

def lift : ZFSet.{u} → ZFSet.{u + 1} :=
  Quotient.lift (fun x => .mk _ x.lift) fun _ _ h => Quotient.sound (PSet.lift_equiv.mpr h)

theorem lift_inj : lift x = lift y ↔ x = y := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  refine ⟨fun h => Quotient.sound (PSet.lift_equiv.mp ?_), congrArg lift⟩
  exact Quotient.exact h

theorem lift_range {ι : Type u} (f : ι → ZFSet.{u}) : lift (range f) = range fun i : ULift.{u + 1} ι => lift (f i.down) := by
  refine Quotient.sound ?_
  have h (i) : PSet.Equiv (f i).rep.lift (lift (f i)).rep :=
    Quotient.exact ((congrArg lift (mk_rep (f i))).trans (mk_rep _).symm)
  exact ⟨fun i => ⟨i, h _⟩, fun i => ⟨i, h _⟩⟩

theorem mem_lift {w : ZFSet.{u + 1}} : w ∈ lift x ↔ ∃ z ∈ x, lift z = w := by
  rw [← range_elem x, lift_range, mem_range]
  simp only [mem_range]
  exact ⟨fun ⟨i, e⟩ => ⟨_, ⟨i.down, rfl⟩, e⟩, fun ⟨_, ⟨i, rfl⟩, e⟩ => ⟨⟨i⟩, e⟩⟩

end ZFSet

end Metalean
