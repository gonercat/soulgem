/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* mathlib, Mathlib/Order/OmegaCompletePartialOrder.lean
  Copyright (c) 2020 Simon Hudon. Authors: Simon Hudon, Ira Fesefeldt. Apache 2.0.
* mathlib, Mathlib/Topology/MetricSpace/Dilation.lean
  Copyright (c) 2022 Hanting Zhang. Authors: Hanting Zhang. Apache 2.0.
-/
/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Data.Fin
public meta import Metalean.Order.Attr
public import Metalean.Order.Basic

@[expose] public section

/-! Orders with suprema of increasing sequences, and the maps that keep these. -/

universe u v w

namespace Metalean

/-- Increasing sequences. -/
abbrev Chain (α : Type u) [LE α] := Nat →o α

def Chain.map {α : Type u} {β : Type v} [LE α] [LE β] (c : Chain α) (f : α →o β) : Chain β :=
  ⟨fun i => f (c i), fun _ _ h => f.monotone (c.monotone h)⟩

class OmegaCompletePartialOrder (α : Type u) extends PartialOrder α where
  ωSup : Chain α → α
  le_ωSup : ∀ (c : Chain α) i, c i ≤ ωSup c
  ωSup_le : ∀ (c : Chain α) x, (∀ i, c i ≤ x) → ωSup c ≤ x

namespace OmegaCompletePartialOrder

/-- `x` is the supremum of the sequence `c`. -/
def IsLUB {X : Type u} [LE X] (c : Nat → X) (x : X) : Prop := (∀ i, c i ≤ x) ∧ ∀ y, (∀ i, c i ≤ y) → x ≤ y

variable {ι : Type _} {α : ι → Type _} {W X Y Z : Type _} [∀ i, OmegaCompletePartialOrder (α i)]
  [OmegaCompletePartialOrder W] [OmegaCompletePartialOrder X]
  [OmegaCompletePartialOrder Y] [OmegaCompletePartialOrder Z]

theorem ωSup_le_iff {c : Chain X} {x : X} : ωSup c ≤ x ↔ ∀ i, c i ≤ x :=
  ⟨fun h i => le_trans (le_ωSup c i) h, ωSup_le c x⟩

theorem ωSup_eq {c : Chain X} {x : X} (h : ∀ i, c i ≤ x) (k : ∀ y, (∀ i, c i ≤ y) → x ≤ y) : ωSup c = x :=
  le_antisymm (ωSup_le c x h) (k _ (le_ωSup c))

theorem IsLUB.ωSup_eq {c : Chain X} {x : X} (h : IsLUB c x) : ωSup c = x := OmegaCompletePartialOrder.ωSup_eq h.1 h.2

theorem isLUB_ωSup (c : Chain X) : IsLUB c (ωSup c) := ⟨le_ωSup c, ωSup_le c⟩

instance : OmegaCompletePartialOrder (∀ i, α i) where
  ωSup c i := ωSup (c.map ⟨fun f => f i, fun _ _ h => h i⟩)
  le_ωSup c n i := le_ωSup (c.map ⟨fun f => f i, fun _ _ h => h i⟩) n
  ωSup_le c x h i := ωSup_le (c.map ⟨fun f => f i, fun _ _ h => h i⟩) (x i) fun n => h n i

instance : OmegaCompletePartialOrder (X × Y) where
  ωSup c := (ωSup (c.map ⟨Prod.fst, fun _ _ h => h.1⟩), ωSup (c.map ⟨Prod.snd, fun _ _ h => h.2⟩))
  le_ωSup c n := ⟨le_ωSup (c.map ⟨Prod.fst, fun _ _ h => h.1⟩) n, le_ωSup (c.map ⟨Prod.snd, fun _ _ h => h.2⟩) n⟩
  ωSup_le c _ h := ⟨ωSup_le (c.map ⟨Prod.fst, fun _ _ h => h.1⟩) _ fun n => (h n).1,
    ωSup_le (c.map ⟨Prod.snd, fun _ _ h => h.2⟩) _ fun n => (h n).2⟩

instance : OmegaCompletePartialOrder PUnit.{u + 1} := ⟨fun _ => ⟨⟩, fun _ _ => trivial, fun _ _ _ => trivial⟩

@[implicit_reducible] def subtype (p : X → Prop) (h : ∀ c : Chain X, (∀ i, p (c i)) → p (ωSup c)) :
    OmegaCompletePartialOrder {x // p x} where
  ωSup c := ⟨ωSup (c.map ⟨Subtype.val, fun _ _ h => h⟩), h _ fun i => (c i).property⟩
  le_ωSup c i := le_ωSup (c.map ⟨Subtype.val, fun _ _ h => h⟩) i
  ωSup_le c x h := ωSup_le (c.map ⟨Subtype.val, fun _ _ h => h⟩) x.val h

/-- Monotone, and keeps the suprema of increasing sequences. -/
def ωScottContinuous (f : X → Y) : Prop :=
  ∃ hf : Monotone f, ∀ c : Chain X, f (ωSup c) = ωSup (c.map ⟨f, hf⟩)

namespace ωScottContinuous

theorem monotone {f : X → Y} (h : ωScottContinuous f) : Monotone f := h.1

theorem map_ωSup {f : X → Y} (h : ωScottContinuous f) (c : Chain X) : f (ωSup c) = ωSup (c.map ⟨f, h.monotone⟩) :=
  h.2 c

theorem isLUB {f : X → Y} (h : ωScottContinuous f) (c : Chain X) : IsLUB (fun i => f (c i)) (f (ωSup c)) :=
  h.map_ωSup c ▸ isLUB_ωSup (c.map ⟨f, h.monotone⟩)

theorem id : ωScottContinuous fun x : X => x := ⟨fun _ _ h => h, fun _ => rfl⟩

theorem const {y : Y} : ωScottContinuous fun _ : X => y :=
  ⟨fun _ _ _ => le_rfl, fun c => (ωSup_eq (c := c.map ⟨fun _ => y, fun _ _ _ => le_rfl⟩) (fun _ => le_rfl) fun _ h => h 0).symm⟩

theorem comp {g : Y → Z} {f : X → Y} (hg : ωScottContinuous g) (hf : ωScottContinuous f) :
    ωScottContinuous fun x => g (f x) :=
  ⟨fun _ _ h => hg.monotone (hf.monotone h), fun c => (congrArg g (hf.map_ωSup c)).trans (hg.map_ωSup _)⟩

theorem of_apply₂ {f : X → ∀ i, α i} (h : ∀ i, ωScottContinuous fun x => f x i) : ωScottContinuous f :=
  ⟨fun _ _ e i => (h i).monotone e, fun c => funext fun i => (h i).map_ωSup c⟩

theorem apply₂ {f : X → ∀ i, α i} (h : ωScottContinuous f) (i : ι) : ωScottContinuous fun x => f x i :=
  ⟨fun _ _ e => h.monotone e i, fun c => congrFun (h.map_ωSup c) i⟩

@[scott_rule] theorem prodMk {f : X → Y} {g : X → Z} (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous fun x => (f x, g x) :=
  ⟨fun _ _ h => ⟨hf.monotone h, hg.monotone h⟩, fun c => Prod.ext (hf.map_ωSup c) (hg.map_ωSup c)⟩

@[scott_rule] theorem fst {f : X → Y × Z} (h : ωScottContinuous f) : ωScottContinuous fun x => (f x).1 :=
  ⟨fun _ _ e => (h.monotone e).1, fun c => congrArg Prod.fst (h.map_ωSup c)⟩

@[scott_rule] theorem snd {f : X → Y × Z} (h : ωScottContinuous f) : ωScottContinuous fun x => (f x).2 :=
  ⟨fun _ _ e => (h.monotone e).2, fun c => congrArg Prod.snd (h.map_ωSup c)⟩

/-- A function that is continuous in each of two arguments. -/
theorem fromProd {f : X × Y → Z} (h₁ : ∀ x, ωScottContinuous fun y => f (x, y))
    (h₂ : ∀ y, ωScottContinuous fun x => f (x, y)) : ωScottContinuous f := by
  have hm : Monotone f := fun p q h => le_trans ((h₁ p.1).monotone h.2) ((h₂ q.2).monotone h.1)
  refine ⟨hm, fun c => (ωSup_eq (fun i => hm (le_ωSup c i)) fun y hy => ?_).symm⟩
  refine le_trans (le_of_eq ((h₁ _).map_ωSup _)) (ωSup_le _ _ fun i => ?_)
  refine le_trans (le_of_eq ((h₂ _).map_ωSup _)) (ωSup_le _ _ fun j => ?_)
  exact le_trans (hm ⟨(c.monotone (Nat.le_max_right i j)).1, (c.monotone (Nat.le_max_left i j)).2⟩) (hy (max i j))

end ωScottContinuous

/-- Continuous maps. -/
structure ContinuousHom (X : Type u) (Y : Type v) [OmegaCompletePartialOrder X] [OmegaCompletePartialOrder Y] where
  toFun : X → Y
  continuous' : ωScottContinuous toFun

@[inherit_doc] infixr:25 " →𝒄 " => ContinuousHom

instance : CoeFun (X →𝒄 Y) fun _ => X → Y := ⟨ContinuousHom.toFun⟩

namespace ContinuousHom

@[ext] theorem ext {f g : X →𝒄 Y} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

theorem ωScottContinuous (f : X →𝒄 Y) : ωScottContinuous f := f.continuous'

theorem monotone (f : X →𝒄 Y) : Monotone f := f.continuous'.monotone

abbrev toOrderHom (f : X →𝒄 Y) : X →o Y := ⟨f, f.monotone⟩

theorem continuous (f : X →𝒄 Y) (c : Chain X) : f (ωSup c) = ωSup (c.map f.toOrderHom) := f.continuous'.map_ωSup c

abbrev ofFun (f : X → Y) (h : OmegaCompletePartialOrder.ωScottContinuous f := by scott) : X →𝒄 Y := ⟨f, h⟩

@[simp] theorem ofFun_apply (f : X → Y) (h : OmegaCompletePartialOrder.ωScottContinuous f) (x : X) :
    (ofFun f h) x = f x := rfl

def const (y : Y) : X →𝒄 Y := ⟨fun _ => y, .const⟩

def id : X →𝒄 X := ⟨fun x => x, .id⟩

def comp (g : Y →𝒄 Z) (f : X →𝒄 Y) : X →𝒄 Z := ⟨fun x => g (f x), g.continuous'.comp f.continuous'⟩

@[simp] theorem id_apply (x : X) : (id : X →𝒄 X) x = x := rfl

@[simp] theorem comp_apply (g : Y →𝒄 Z) (f : X →𝒄 Y) (x : X) : (g.comp f) x = g (f x) := rfl

instance : PartialOrder (X →𝒄 Y) where
  le f g := ∀ x, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k x := le_trans (h x) (k x)
  le_antisymm _ _ h k := ext fun x => le_antisymm (h x) (k x)

/-- The values at `x` of an increasing sequence. -/
abbrev _root_.Metalean.Chain.apply (c : Chain (X →𝒄 Y)) (x : X) : Chain Y := ⟨fun i => c i x, fun _ _ h => c.monotone h x⟩

instance : OmegaCompletePartialOrder (X →𝒄 Y) where
  ωSup c := ⟨fun x => ωSup (c.apply x), fun _ _ h => ωSup_le _ _ fun i =>
      le_trans ((c i).monotone h) (le_ωSup (c.apply _) i), fun d => by
    refine ωSup_eq (fun i => ?_) fun y hy => ωSup_le _ _ fun j => ?_
    · refine le_trans (le_of_eq ((c i).continuous d)) (ωSup_le _ _ fun j => ?_)
      exact le_trans (le_ωSup (c.apply (d j)) i) (le_ωSup (d.map ⟨fun x => ωSup (c.apply x), _⟩) j)
    · refine ωSup_le _ _ fun i => le_trans ((c i).monotone (le_ωSup d j)) (hy i)⟩
  le_ωSup c i x := le_ωSup (c.apply x) i
  ωSup_le c f h x := ωSup_le (c.apply x) (f x) fun i => h i x

instance [OrderBot Y] : OrderBot (X →𝒄 Y) := ⟨.const ⊥, fun _ _ => bot_le⟩

@[scott_rule] theorem ωScottContinuous_apply {f : X → Y →𝒄 Z} {g : X → Y} (hf : OmegaCompletePartialOrder.ωScottContinuous f)
    (hg : OmegaCompletePartialOrder.ωScottContinuous g) : OmegaCompletePartialOrder.ωScottContinuous fun x => f x (g x) :=
  (ωScottContinuous.fromProd (f := fun p : (Y →𝒄 Z) × Y => p.1 p.2) (fun f => f.continuous') fun y =>
    ⟨fun _ _ (h : ∀ _, _) => h y, fun _ => rfl⟩).comp (hf.prodMk hg)

theorem ωScottContinuous_of_apply₂ {f : X → Y →𝒄 Z} (h : ∀ y, OmegaCompletePartialOrder.ωScottContinuous (f · y)) :
    OmegaCompletePartialOrder.ωScottContinuous f :=
  ⟨fun _ _ e y => (h y).monotone e, fun c => ext fun y => (h y).map_ωSup c⟩

@[scott_rule] theorem ωScottContinuous_const {f : X → Y} (h : OmegaCompletePartialOrder.ωScottContinuous f) :
    OmegaCompletePartialOrder.ωScottContinuous fun x => (const (f x) : Z →𝒄 Y) := ωScottContinuous_of_apply₂ fun _ => h

@[scott_rule] theorem ωScottContinuous_ofFun {f : X → Y → Z} {hf : ∀ x, OmegaCompletePartialOrder.ωScottContinuous (f x)}
    (h : ∀ y, OmegaCompletePartialOrder.ωScottContinuous fun x => f x y) :
    OmegaCompletePartialOrder.ωScottContinuous fun x => ofFun (f x) (hf x) := ωScottContinuous_of_apply₂ h

@[scott_rule] theorem ωScottContinuous_comp {f : W → Y →𝒄 Z} {g : W → X →𝒄 Y} (hf : OmegaCompletePartialOrder.ωScottContinuous f)
    (hg : OmegaCompletePartialOrder.ωScottContinuous g) : OmegaCompletePartialOrder.ωScottContinuous fun w => (f w).comp (g w) :=
  ωScottContinuous_of_apply₂ fun _ => ωScottContinuous_apply (f := f) hf (ωScottContinuous_apply (f := g) hg .const)

theorem eq_ωSup {f g : X →𝒄 Y} (c : Chain X) (h : ∀ i, f (c i) = g (c i)) : f (ωSup c) = g (ωSup c) := by
  have e : c.map f.toOrderHom = c.map g.toOrderHom := by
    simp only [Chain.map, h]
  rw [f.continuous, g.continuous, e]

section

variable [OrderBot X]

def iterate (i : Nat) : (X →𝒄 X) →𝒄 X :=
  i.rec ⊥ fun _ h => ⟨fun f => f (h f), ωScottContinuous_apply .id h.continuous'⟩

def iterates : Chain ((X →𝒄 X) →𝒄 X) :=
  ⟨iterate, monotone_nat_of_le_succ fun i f => by
    induction i with
    | zero => exact bot_le
    | succ i ih => exact f.monotone ih⟩

def leastFix : (X →𝒄 X) →𝒄 X := ωSup iterates

theorem leastFix_induction (f : X →𝒄 X) {P : X → Prop} (hb : P ⊥) (hs : ∀ x, P x → P (f x))
    (hc : ∀ c : Chain X, (∀ i, P (c i)) → P (ωSup c)) : P (leastFix f) :=
  hc _ fun i => i.rec hb fun _ => hs _

theorem leastFix_eq (f : X →𝒄 X) : leastFix f = f (leastFix f) := by
  refine .trans ?_ (f.continuous _).symm
  refine ωSup_eq (fun i => ?_) fun y hy => ωSup_le _ _ fun i => hy (i + 1)
  exact le_trans (iterates.monotone (Nat.le_succ i) f) (le_ωSup ((iterates.apply f).map f.toOrderHom) i)

theorem leastFix_induction_le (f : X →𝒄 X) {P : X → Prop}
    (hb : P ⊥) (hs : ∀ x, x ≤ f x → x ≤ leastFix f → P x → P (f x))
    (hc : ∀ c : Chain X, (∀ i, P (c i)) → P (ωSup c)) : P (leastFix f) :=
  hc _ fun i => i.rec hb fun i => hs _ (iterates.monotone (Nat.le_succ i) f) (le_ωSup (iterates.apply f) i)

end

end ContinuousHom

variable {m k : Nat}

@[scott_rule] theorem ωScottContinuous_snoc {f : X → Fin m → Y} {g : X → Y} (hf : ωScottContinuous f)
    (hg : ωScottContinuous g) : ωScottContinuous fun x => Fin.snoc (f x) (g x) := by
  apply ωScottContinuous.of_apply₂
  intro i
  cases i using Fin.lastCases <;> simp [hg, hf.apply₂]

@[scott_rule] theorem ωScottContinuous_init {f : X → Fin (m + 1) → Y} (hf : ωScottContinuous f) :
    ωScottContinuous fun x => Fin.init (f x) := .of_apply₂ fun i => hf.apply₂ i.castSucc

@[scott_rule] theorem ωScottContinuous_append {f : X → Fin m → Y} {g : X → Fin k → Y} (hf : ωScottContinuous f)
    (hg : ωScottContinuous g) : ωScottContinuous fun x => Fin.append (f x) (g x) := by
  apply ωScottContinuous.of_apply₂
  intro i
  cases i using Fin.addCases <;> simp [hg.apply₂, hf.apply₂]

open scoped Classical in
theorem ωScottContinuous.strict [OrderBot X] [OrderBot Y] {f : X → Y} (hf : ωScottContinuous f) :
    ωScottContinuous fun x => if x = ⊥ then ⊥ else f x := by
  have hm : Monotone fun x => if x = ⊥ then ⊥ else f x := by
    intro x y h
    dsimp only
    split
    · exact bot_le
    · rename_i hx
      rw [ite_eq_right fun e : y = ⊥ => hx (le_bot_iff.mp (e ▸ h))]
      exact hf.monotone h
  refine ⟨hm, fun c => le_antisymm ?_ (ωSup_le _ _ fun i => hm (le_ωSup c i))⟩
  dsimp only
  split
  · exact bot_le
  · rename_i h
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ ⊥ := Classical.byContradiction fun e =>
      h (le_bot_iff.mp (ωSup_le _ _ fun i => le_of_eq (Classical.byContradiction fun h => e ⟨i, h⟩)))
    rw [hf.map_ωSup]
    refine ωSup_le _ _ fun j => ?_
    have e : c (max i j) ≠ ⊥ := fun a => hi (le_bot_iff.mp (a ▸ c.monotone (Nat.le_max_left i j)))
    refine le_trans (hf.monotone (c.monotone (Nat.le_max_right i j))) (le_trans (le_of_eq ?_) (le_ωSup (c.map ⟨_, hm⟩) (max i j)))
    exact (ite_eq_right e).symm

end OmegaCompletePartialOrder

end Metalean
