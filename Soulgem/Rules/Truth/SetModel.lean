module

public import Soulgem.Rules.Truth.Sets

/-! A model with two nested universes, built from the universes of Lean. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

universe i w

inductive PSet : Type (w + 1)
  | mk (α : Type w) (f : α → PSet)

namespace PSet

def Equiv : PSet.{i} → PSet.{w} → Prop
  | mk _ f, mk _ g => (∀ a, ∃ b, Equiv (f a) (g b)) ∧ ∀ b, ∃ a, Equiv (f a) (g b)

theorem Equiv.refl : (x : PSet.{w}) → Equiv x x
  | mk _ f => ⟨fun a => ⟨a, refl (f a)⟩, fun a => ⟨a, refl (f a)⟩⟩

theorem Equiv.symm : {x : PSet.{i}} → {y : PSet.{w}} → Equiv x y → Equiv y x
  | mk _ _, mk _ _, ⟨h, h'⟩ => ⟨fun b => let ⟨a, e⟩ := h' b; ⟨a, e.symm⟩, fun a => let ⟨b, e⟩ := h a; ⟨b, e.symm⟩⟩

theorem Equiv.trans.{k} : {x : PSet.{i}} → {y : PSet.{w}} → {z : PSet.{k}} → Equiv x y → Equiv y z → Equiv x z
  | mk _ _, mk _ _, mk _ _, ⟨h, h'⟩, ⟨g, g'⟩ =>
    ⟨fun a => let ⟨b, e⟩ := h a; let ⟨c, e'⟩ := g b; ⟨c, e.trans e'⟩,
     fun c => let ⟨b, e'⟩ := g' c; let ⟨a, e⟩ := h' b; ⟨a, e.trans e'⟩⟩

instance setoid : Setoid PSet.{w} := ⟨Equiv, Equiv.refl, Equiv.symm, Equiv.trans⟩

def Mem (x : PSet.{w}) : PSet.{w} → Prop
  | mk _ f => ∃ a, Equiv x (f a)

theorem Mem.congr {x x' y y' : PSet.{w}} (h : Equiv x x') (h' : Equiv y y') : Mem x y → Mem x' y' := by
  obtain ⟨α, f⟩ := y; obtain ⟨β, g⟩ := y'
  exact fun ⟨a, e⟩ => let ⟨b, e'⟩ := h'.1 a; ⟨b, h.symm.trans (e.trans e')⟩
end PSet

def ZSet : Type (w + 1) := Quotient PSet.setoid.{w}

namespace ZSet
open PSet

def Mem (x y : ZSet.{w}) : Prop := Quotient.liftOn₂ x y PSet.Mem fun _ _ _ _ h h' =>
  propext ⟨PSet.Mem.congr h h', PSet.Mem.congr h.symm h'.symm⟩

theorem ext {x y : ZSet.{w}} (h : ∀ z, Mem z x ↔ Mem z y) : x = y := by
  induction x using Quotient.inductionOn with | _ x => ?_
  induction y using Quotient.inductionOn with | _ y => ?_
  obtain ⟨α, f⟩ := x; obtain ⟨β, g⟩ := y
  refine Quotient.sound ⟨fun a => (h (Quotient.mk _ (f a))).1 ⟨a, .refl _⟩, fun b => ?_⟩
  obtain ⟨a, e⟩ := (h (Quotient.mk _ (g b))).2 ⟨b, .refl _⟩
  exact ⟨a, e.symm⟩

theorem found (z : ZSet.{i}) : Acc Mem z := by
  induction z using Quotient.inductionOn with | _ z => ?_
  induction z with
  | mk α f ih =>
    refine .intro _ fun y hy => ?_
    induction y using Quotient.inductionOn with | _ y => ?_
    obtain ⟨a, e⟩ := hy
    exact (Quotient.sound e : (Quotient.mk _ y : ZSet) = Quotient.mk _ (f a)) ▸ ih a
end ZSet

end OwnTheory

