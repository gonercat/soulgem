/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/SetTheory/ZFC/Closure.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.SetTheory.ZFC.Aczel
public import Metalean.SetTheory.ZFC.Coding

@[expose] public section

universe u v

namespace Metalean

namespace ZFSet

noncomputable def omega : ZFSet.{u} := range fun n : ULift.{u} Nat => numeral n.down

theorem numeral_mem_omega (n : Nat) : numeral n ∈ omega := mem_range.mpr ⟨⟨n⟩, rfl⟩

structure IsUniverse (U : ZFSet.{u}) : Prop where
  omega : omega ∈ U
  trans : ∀ {x y}, x ∈ U → y ∈ x → y ∈ U
  powerset : ∀ {x}, x ∈ U → powerset x ∈ U
  sUnion : ∀ {x}, x ∈ U → ⋃₀ x ∈ U
  image : ∀ {x} {f : ZFSet → ZFSet}, x ∈ U → (∀ y ∈ x, f y ∈ U) → image f x ∈ U

namespace IsUniverse

variable {U x y : ZFSet.{u}} (h : IsUniverse U)
include h

theorem numeral (n : Nat) : numeral n ∈ U := h.trans h.omega (numeral_mem_omega n)

theorem empty : ∅ ∈ U := numeral_zero ▸ h.numeral 0

theorem subset (hy : y ∈ U) (hx : x ⊆ y) : x ∈ U := h.trans (h.powerset hy) (mem_powerset.mpr hx)

theorem truth : truth ∈ U := by
  have := h.powerset (h.numeral 1)
  rwa [show ZFSet.numeral 1 = {ZFSet.numeral 0} from rfl, numeral_zero] at this

theorem pairing (hx : x ∈ U) (hy : y ∈ U) : {x, y} ∈ U := by
  classical
  have h' := h.image (f := fun z => if z = falsum then x else y) h.truth fun z _ => by split <;> assumption
  refine h.subset h' fun z hz => mem_image.mpr ?_
  rcases mem_insert.mp hz with rfl | hz
  · exact ⟨falsum, falsum_mem_truth, ite_eq_left rfl⟩
  · exact ⟨verum, mem_truth.mpr (.inr rfl), (ite_eq_right fun e => notMem_empty _ (e ▸ proof_mem_verum)).trans
      (mem_singleton.mp hz).symm⟩

theorem singleton (hx : x ∈ U) : {x} ∈ U :=
  h.subset (h.pairing hx hx) fun _ hz => mem_insert.mpr (.inr hz)

theorem pair (hx : x ∈ U) (hy : y ∈ U) : pair x y ∈ U :=
  h.pairing (h.singleton hx) (h.pairing hx hy)

theorem union (hx : x ∈ U) (hy : y ∈ U) : x ∪ y ∈ U := by
  refine h.subset (h.sUnion (h.pairing hx hy)) fun z hz => mem_sUnion.mpr ?_
  rcases mem_union.mp hz with hz | hz
  · exact ⟨x, by simp, hz⟩
  · exact ⟨y, by simp, hz⟩

theorem lam {a : ZFSet.{u}} {f : ZFSet → ZFSet} (ha : a ∈ U) (hf : ∀ x ∈ a, f x ∈ U) : Aczel.lam a f ∈ U :=
  h.sUnion <| h.image ha fun x hx => h.image (hf x hx) fun _ hy => h.pair (h.trans ha hx) (h.trans (hf x hx) hy)

theorem pi {a : ZFSet.{u}} {b : ZFSet → ZFSet} (ha : a ∈ U) (hb : ∀ x ∈ a, b x ∈ U) : Aczel.pi a b ∈ U :=
  h.subset (h.powerset (h.lam ha fun x hx => h.sUnion (hb x hx))) (Aczel.pi_subset a b)

theorem encode {n : Nat} {xs : Fin n → ZFSet} (hx : ∀ i, xs i ∈ U) : encode xs ∈ U := by
  induction n with
  | zero => exact h.empty
  | succ n ih => exact h.pair (ih (xs := Fin.init xs) fun i => hx i.castSucc) (hx (Fin.last n))

end IsUniverse

/-- `T` has at most as many elements as some member of `U`. -/
def Small (U : ZFSet.{u}) (T : Type v) : Prop :=
  ∃ a ∈ U, ∃ r : T → ZFSet.{u}, (∀ t, r t ∈ a) ∧ Function.Injective r

namespace Small

variable {U : ZFSet.{u}} {T : Type v}

theorem of_mem {a : ZFSet.{u}} (ha : a ∈ U) : Small U a := ⟨a, ha, Subtype.val, Subtype.property, fun _ _ => Subtype.ext⟩

theorem of_injective {T' : Type _} (hT : Small U T) (f : T' → T) (hf : Function.Injective f) : Small U T' :=
  have ⟨a, ha, r, hr, hi⟩ := hT
  ⟨a, ha, fun t => r (f t), fun t => hr (f t), fun _ _ e => hf (hi e)⟩

variable (h : IsUniverse U)
include h

theorem nat : Small U Nat := ⟨omega, h.omega, ZFSet.numeral, numeral_mem_omega, fun _ _ => numeral_injective⟩

/-- The values of a small family in `U` form a member of `U`. -/
theorem range (hT : Small U T) {f : T → ZFSet.{u}} (hf : ∀ t, f t ∈ U) : ∃ w ∈ U, ∀ z, z ∈ w ↔ ∃ t, f t = z := by
  classical
  have ⟨a, ha, r, hr, hi⟩ := hT
  let g (x : ZFSet.{u}) : ZFSet.{u} := if h : ∃ t, r t = x then f h.choose else ∅
  have hg (t) : g (r t) = f t := by
    have h : ∃ t', r t' = r t := ⟨t, rfl⟩
    exact (dite_eq_left h).trans (congrArg f (hi h.choose_spec))
  refine ⟨image g (a.sep fun x => ∃ t, r t = x),
    h.image (h.subset ha sep_subset) fun x hx => ?_, fun z => mem_image.trans ⟨?_, ?_⟩⟩
  · obtain ⟨_, t, rfl⟩ := mem_sep.mp hx
    exact hg t ▸ hf t
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨_, t, rfl⟩ := mem_sep.mp hx
    exact ⟨t, (hg t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨r t, mem_sep.mpr ⟨hr t, t, rfl⟩, hg t⟩

theorem sigma (hT : Small U T) {A : T → Type _} (hA : ∀ t, Small U (A t)) : Small U (Sigma A) := by
  have ⟨a, ha, r, hr, hi⟩ := hT
  let b t := (hA t).choose
  have hb t : b t ∈ U := (hA t).choose_spec.1
  let s t := (hA t).choose_spec.2.choose
  have hs t : (∀ x, s t x ∈ b t) ∧ Function.Injective (s t) := (hA t).choose_spec.2.choose_spec
  have ⟨w, hw, he⟩ := hT.range h fun t => h.image (hb t) fun _ hy => h.pair (h.trans ha (hr t)) (h.trans (hb t) hy)
  refine ⟨⋃₀ w, h.sUnion hw, fun p => ZFSet.pair (r p.1) (s p.1 p.2), fun p => ?_, fun ⟨t, x⟩ ⟨t', x'⟩ e => ?_⟩
  · exact mem_sUnion.mpr ⟨_, (he _).mpr ⟨p.1, rfl⟩, mem_image.mpr ⟨_, (hs p.1).1 p.2, rfl⟩⟩
  · have ⟨e₁, e₂⟩ := pair_inj.mp e
    cases hi e₁
    cases (hs t).2 e₂
    rfl

theorem pred (hT : Small U T) : Small U (T → Prop) := by
  have ⟨a, ha, r, hr, hi⟩ := hT
  refine ⟨powerset a, h.powerset ha, fun s => a.sep fun x => ∃ t, s t ∧ r t = x,
    fun s => mem_powerset.mpr sep_subset, fun s s' e => funext fun t => propext ?_⟩
  have k (s : T → Prop) : s t ↔ r t ∈ a.sep fun x => ∃ t, s t ∧ r t = x :=
    ⟨fun hs => mem_sep.mpr ⟨hr t, t, hs, rfl⟩, fun hs => have ⟨_, _, hs, e⟩ := mem_sep.mp hs; hi e ▸ hs⟩
  rw [k s, k s']
  exact iff_of_eq (congrArg (r t ∈ ·) e)

theorem list (hT : Small U T) : Small U (List T) := by
  have ⟨a, ha, r, hr, hi⟩ := hT
  let code (l : List T) : ZFSet.{u} := l.foldr (fun t c => ZFSet.pair (r t) c) ∅
  let words (n : Nat) : ZFSet.{u} := n.rec {∅} fun _ w => Aczel.lam a fun _ => w
  have hw (n) : words n ∈ U := by
    induction n with
    | zero => exact h.singleton h.empty
    | succ n ih => exact h.lam ha fun _ _ => ih
  have ⟨w, hwU, he⟩ := (nat h).range h hw
  refine ⟨⋃₀ w, h.sUnion hwU, code, fun l => mem_sUnion.mpr ⟨_, (he _).mpr ⟨l.length, rfl⟩, ?_⟩, fun l l' e => ?_⟩
  · induction l with
    | nil => exact mem_singleton.mpr rfl
    | cons t l ih => exact Aczel.mem_lam.mpr ⟨_, hr t, _, ih, rfl⟩
  · induction l generalizing l' with
    | nil =>
      cases l' with
      | nil => rfl
      | cons => exact (pair_ne_empty _ _ e.symm).elim
    | cons t l ih =>
      cases l' with
      | nil => exact (pair_ne_empty _ _ e).elim
      | cons t' l' =>
        have ⟨e₁, e₂⟩ := pair_inj.mp e
        rw [hi e₁, ih _ e₂]

end Small

section Closure

variable {L P : Type v} (node : L → (P → ZFSet.{u}) → ZFSet.{u})

/-- `t` lists the labels along each path of a well-founded tree with value `x`. -/
inductive Code : (List P × L → Prop) → ZFSet.{u} → Prop
  | none {t} : (∀ a, ¬ t ([], a)) → Code t ∅
  | node {t a xs} : (∀ b, t ([], b) ↔ b = a) → (∀ p, Code (fun q => t (p :: q.1, q.2)) (xs p)) → Code t (node a xs)

variable {node}

theorem Code.unique {t x y} (h : Code node t x) (k : Code node t y) : x = y := by
  induction h generalizing y with
  | none h =>
    cases k with
    | none => rfl
    | node k => exact (h _ ((k _).mpr rfl)).elim
  | node h _ ih =>
    cases k with
    | none k => exact (k _ ((h _).mpr rfl)).elim
    | node k hk =>
      cases (k _).mp ((h _).mpr rfl)
      exact congrArg (node _) (funext fun p => ih p (hk p))

/-- A universe has a member that is closed under a small family of small operations. -/
theorem IsUniverse.exists_closed {U : ZFSet.{u}} (h : IsUniverse U) (hL : Small U L) (hP : Small U P)
    (hn : ∀ a xs, (∀ p, xs p ∈ U) → node a xs ∈ U) :
    ∃ W ∈ U, ∅ ∈ W ∧ ∀ a xs, (∀ p, xs p ∈ W) → node a xs ∈ W := by
  classical
  let value (t : List P × L → Prop) : ZFSet.{u} := if h : ∃ x, Code node t x then h.choose else ∅
  have hv {t x} (h : Code node t x) : value t = x := by
    have h' : ∃ x, Code node t x := ⟨x, h⟩
    exact (dite_eq_left h').trans (h'.choose_spec.unique h)
  have hU {t x} (hx : Code node t x) : x ∈ U := by
    induction hx with
    | none => exact h.empty
    | node _ _ ih => exact hn _ _ ih
  have hT : Small U (List P × L → Prop) :=
    (((hP.list h).sigma h fun _ => hL).of_injective (fun p => ⟨p.1, p.2⟩) fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; rfl).pred h
  have ⟨W, hW, he⟩ := hT.range h (f := value) fun t => by
    by_cases ht : ∃ x, Code node t x
    · have ⟨x, hx⟩ := ht
      exact hv hx ▸ hU hx
    · rw [show value t = ∅ from dite_eq_right ht]
      exact h.empty
  have hW' {x} (hx : x ∈ W) : ∃ t, Code node t x := by
    obtain ⟨t, rfl⟩ := (he x).mp hx
    by_cases ht : ∃ x, Code node t x
    · have ⟨x, hx⟩ := ht
      exact ⟨t, hv hx ▸ hx⟩
    · rw [show value t = ∅ from dite_eq_right ht]
      exact ⟨fun _ => False, .none fun _ => id⟩
  refine ⟨W, hW, (he _).mpr ⟨fun _ => False, hv (.none fun _ => id)⟩, fun a xs hx => ?_⟩
  have ht p := hW' (hx p)
  exact (he _).mpr ⟨fun
    | ([], b) => b = a
    | (p :: l, b) => (ht p).choose (l, b), hv (.node (fun _ => .rfl) fun p => (ht p).choose_spec)⟩

end Closure

/-- `S` lies in `W`, and `W` is closed under numerals, pairs and functions on members of `S`. -/
structure Closed (S W : ZFSet.{u}) : Prop where
  subset : S ⊆ W
  numeral : ∀ n, ZFSet.numeral n ∈ W
  pair : ∀ {x y}, x ∈ W → y ∈ W → ZFSet.pair x y ∈ W
  lam : ∀ {A f}, A ∈ S → (∀ x ∈ A, f x ∈ W) → Aczel.lam A f ∈ W

namespace Closed

variable {S T W : ZFSet.{u}}

theorem mono (h : Closed T W) (hS : S ⊆ T) : Closed S W :=
  ⟨fun _ hx => h.subset (hS hx), h.numeral, h.pair, fun ha => h.lam (hS ha)⟩

theorem empty (h : Closed S W) : ∅ ∈ W := numeral_zero ▸ h.numeral 0

theorem encode (h : Closed S W) {n : Nat} {xs : Fin n → ZFSet} (hx : ∀ i, xs i ∈ W) : ZFSet.encode xs ∈ W := by
  induction n with
  | zero => exact h.empty
  | succ n ih => exact h.pair (ih (xs := Fin.init xs) fun i => hx i.castSucc) (hx (Fin.last n))

theorem exists_mem {U : ZFSet.{u}} (h : IsUniverse U) (hS : S ∈ U) : ∃ W ∈ U, Closed S W := by
  classical
  let C := S ∪ omega
  let P := ⋃₀ S ∪ truth
  have hC : C ∈ U := h.union hS h.omega
  have hP : P ∈ U := h.union (h.sUnion hS) h.truth
  let node (a : (_ : Nat) × C) (xs : P → ZFSet.{u}) : ZFSet.{u} :=
    let f x := if h : x ∈ P then xs ⟨x, h⟩ else ∅
    match a with
    | ⟨0, x⟩ => x.val
    | ⟨1, _⟩ => ZFSet.pair (f falsum) (f verum)
    | ⟨_, A⟩ => Aczel.lam A.val f
  have hf {xs : P → ZFSet.{u}} (hx : ∀ p, xs p ∈ U) (x) : (if h : x ∈ P then xs ⟨x, h⟩ else ∅) ∈ U := by
    split
    · exact hx _
    · exact h.empty
  have ⟨W, hW, he, hc⟩ := h.exists_closed (node := node) ((Small.nat h).sigma h fun _ => .of_mem hC) (.of_mem hP)
    fun
      | ⟨0, x⟩, _, _ => h.trans hC x.property
      | ⟨1, _⟩, _, hx => h.pair (hf hx _) (hf hx _)
      | ⟨_ + 2, A⟩, _, hx => h.lam (h.trans hC A.property) fun _ _ => hf hx _
  have hs {x} (hx : x ∈ C) : x ∈ W := hc ⟨0, x, hx⟩ (fun _ => ∅) fun _ => he
  have hn (n) : ZFSet.numeral n ∈ C := mem_union.mpr (.inr (numeral_mem_omega n))
  refine ⟨W, hW, fun x hx => hs (mem_union.mpr (.inl hx)), fun n => hs (hn n), fun {x y} hx hy => ?_, fun {A f} hA hf => ?_⟩
  · have h := hc ⟨1, _, hn 0⟩ (fun p => if p.val = falsum then x else y) fun p => by split <;> assumption
    have e : ¬ (verum : ZFSet.{u}) = falsum := fun e => notMem_empty _ (e ▸ proof_mem_verum)
    have hv : verum ∈ P := mem_union.mpr (.inr (mem_truth.mpr (.inr rfl)))
    have hf : falsum ∈ P := mem_union.mpr (.inr falsum_mem_truth)
    simpa only [node, dite_eq_left hv, dite_eq_left hf, ite_eq_left, ite_eq_right e] using h
  · have h := hc ⟨2, A, mem_union.mpr (.inl hA)⟩ (fun p => if p.val ∈ A then f p.val else ∅) fun p => by
      split
      · exact hf _ ‹_›
      · exact he
    refine Aczel.lam_congr (fun x hx => ?_) ▸ h
    have hp : x ∈ P := mem_union.mpr (.inl (mem_sUnion.mpr ⟨A, hA, hx⟩))
    exact (dite_eq_left hp).trans (ite_eq_left hx)

end Closed

/-- A set of lifts is a universe if the class of the lifted sets is closed. -/
theorem IsUniverse.of_lift {C : ZFSet.{u} → Prop} {V : ZFSet.{u + 1}} (hV : ∀ z, z ∈ V ↔ ∃ x, C x ∧ lift x = z)
    (omega : C ZFSet.omega) (trans : ∀ {x y}, C x → y ∈ x → C y) (powerset : ∀ {x}, C x → C x.powerset)
    (sUnion : ∀ {x}, C x → C (⋃₀ x))
    (image : ∀ {x} {f : ZFSet → ZFSet}, C x → (∀ y ∈ x, C (f y)) → C (x.image f)) : IsUniverse V where
  omega := by
    have hn (n) : lift (ZFSet.numeral n) = ZFSet.numeral n := by
      induction n with
      | zero => ext; simp [mem_lift]
      | succ n ih =>
        ext z
        rw [mem_lift, show ZFSet.numeral (n + 1) = {ZFSet.numeral n} from rfl, show ZFSet.numeral (n + 1) = {ZFSet.numeral n} from rfl]
        simp [ih, eq_comm]
    refine (hV _).mpr ⟨_, omega, ?_⟩
    ext z
    rw [ZFSet.omega, lift_range, mem_range, ZFSet.omega, mem_range]
    exact ⟨fun ⟨n, e⟩ => ⟨⟨n.down.down⟩, (hn _).symm.trans e⟩, fun ⟨n, e⟩ => ⟨⟨⟨n.down⟩⟩, (hn _).trans e⟩⟩
  trans := by
    simp only [hV]
    rintro _ _ ⟨x, hx, rfl⟩ hy
    obtain ⟨y, hy', rfl⟩ := mem_lift.mp hy
    exact ⟨y, trans hx hy', rfl⟩
  powerset := by
    simp only [hV]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, powerset hx, ext fun z => mem_lift.trans (.trans ⟨?_, fun hz => ?_⟩ mem_powerset.symm)⟩
    · rintro ⟨y, hy, rfl⟩ _ hz
      obtain ⟨z, hz', rfl⟩ := mem_lift.mp hz
      exact mem_lift.mpr ⟨z, mem_powerset.mp hy hz', rfl⟩
    · refine ⟨x.sep fun y => lift y ∈ z, mem_powerset.mpr sep_subset, ext fun w => mem_lift.trans ⟨?_, fun hw => ?_⟩⟩
      · rintro ⟨y, hy, rfl⟩
        exact (mem_sep.mp hy).2
      · obtain ⟨y, hy, rfl⟩ := mem_lift.mp (hz hw)
        exact ⟨y, mem_sep.mpr ⟨hy, hw⟩, rfl⟩
  sUnion := by
    simp only [hV]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, sUnion hx, ext fun z => mem_lift.trans (.trans ⟨?_, ?_⟩ mem_sUnion.symm)⟩
    · rintro ⟨y, hy, rfl⟩
      have ⟨w, hw, hy⟩ := mem_sUnion.mp hy
      exact ⟨lift w, mem_lift.mpr ⟨w, hw, rfl⟩, mem_lift.mpr ⟨y, hy, rfl⟩⟩
    · rintro ⟨w, hw, hz⟩
      obtain ⟨w, hw', rfl⟩ := mem_lift.mp hw
      obtain ⟨y, hy, rfl⟩ := mem_lift.mp hz
      exact ⟨y, mem_sUnion.mpr ⟨w, hw', hy⟩, rfl⟩
  image := by
    intro x f hx hf
    obtain ⟨x, hx', rfl⟩ := (hV _).mp hx
    let g (y : ZFSet.{u}) : ZFSet.{u} := Classical.epsilon fun z => C z ∧ lift z = f (lift y)
    have hg y (hy : y ∈ x) : C (g y) ∧ lift (g y) = f (lift y) :=
      Classical.epsilon_spec ((hV _).mp (hf _ (mem_lift.mpr ⟨y, hy, rfl⟩)))
    refine (hV _).mpr ⟨x.image g, image hx' fun y hy => (hg y hy).1, ext fun z => ?_⟩
    simp only [mem_lift, mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (hg y hy).2.symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (hg y hy).2⟩

end ZFSet

open ZFSet

/-- Universes `U 0 ⊆ U 1 ⊆ ...`, the first `n` of them each a member of the next. -/
def UniverseChain (n : Nat) : Prop :=
  ∃ U : Nat → ZFSet.{u}, (∀ i, IsUniverse (U i)) ∧ (∀ i, U i ⊆ U (i + 1)) ∧ ∀ i < n, U i ∈ U (i + 1)

theorem isUniverse_range_lift : IsUniverse (range lift.{u}) :=
  .of_lift (C := fun _ => True) (fun _ => by simp) trivial (fun _ _ => trivial) (fun _ => trivial) (fun _ => trivial)
    fun _ _ => trivial

theorem UniverseChain.zero : UniverseChain.{u + 1} 0 :=
  ⟨fun _ => range lift, fun _ => isUniverse_range_lift, fun _ _ h => h, nofun⟩

/-- One Lean universe further up there is one more universe. -/
theorem UniverseChain.succ {n : Nat} : UniverseChain.{u} n → UniverseChain.{u + 1} (n + 1) := by
  intro ⟨U, hU, hs, hm⟩
  have hl (x : ZFSet.{u}) : lift x ∈ range lift := mem_range.mpr ⟨x, rfl⟩
  refine ⟨fun i => if i ≤ n then lift (U i) else range lift, fun i => ?_, fun i => ?_, fun i hi => ?_⟩ <;> dsimp only
  · split
    · exact .of_lift (fun _ => mem_lift) (hU i).omega (hU i).trans (hU i).powerset (hU i).sUnion (hU i).image
    · exact isUniverse_range_lift
  · split <;> split
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_lift.mp hz
      exact mem_lift.mpr ⟨x, hs i hx, rfl⟩
    · intro z hz
      obtain ⟨x, _, rfl⟩ := mem_lift.mp hz
      exact hl x
    · omega
    · exact fun _ h => h
  · rw [ite_eq_left (Nat.le_of_lt_succ hi)]
    split
    · exact mem_lift.mpr ⟨_, hm i (by omega), rfl⟩
    · exact hl _

/-- The universes that interpret the sorts `Type 0`, `Type 1`, ... -/
class Universes where
  seq : Nat → ZFSet.{u}
  isUniverse : ∀ n, IsUniverse (seq n)
  subset : ∀ n, seq n ⊆ seq (n + 1)

/-- The first `n + 1` universes are each a member of the next. -/
def Universes.StrictBelow [Universes.{u}] (n : Nat) : Prop := ∀ i < n, seq.{u} i ∈ seq (i + 1)

theorem Universes.StrictBelow.mono [Universes.{u}] {m n : Nat} (h : StrictBelow.{u} n) (hmn : m ≤ n) :
    StrictBelow.{u} m := fun i hi => h i (Nat.lt_of_lt_of_le hi hmn)

theorem UniverseChain.exists_universes {n : Nat} : UniverseChain.{u} n → ∃ _ : Universes.{u}, Universes.StrictBelow.{u} n :=
  fun ⟨U, hU, hs, hm⟩ => ⟨⟨U, hU, hs⟩, hm⟩

end Metalean
