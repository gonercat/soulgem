/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* mathlib, Mathlib/Order/Hom/Basic.lean
  Copyright (c) 2020 Johan Commelin. Authors: Johan Commelin. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

@[expose] public section

universe u v w

namespace Metalean

class PartialOrder (α : Type u) extends LE α where
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : α, a ≤ b → b ≤ a → a = b

section

variable {α : Type u} [PartialOrder α] {a b c : α}

@[refl, simp] theorem le_rfl : a ≤ a := PartialOrder.le_refl a

theorem le_of_eq (h : a = b) : a ≤ b := h ▸ le_rfl

theorem le_trans (h : a ≤ b) (k : b ≤ c) : a ≤ c := PartialOrder.le_trans a b c h k

theorem le_antisymm (h : a ≤ b) (k : b ≤ a) : a = b := PartialOrder.le_antisymm a b h k

instance : Trans (α := α) LE.le LE.le LE.le := ⟨le_trans⟩

end

instance : PartialOrder Nat := ⟨Nat.le_refl, fun _ _ _ => Nat.le_trans, fun _ _ => Nat.le_antisymm⟩

instance {n : Nat} : PartialOrder (Fin n) := ⟨fun _ => Nat.le_refl _, fun _ _ _ => Nat.le_trans, fun _ _ h k => Fin.ext (Nat.le_antisymm h k)⟩

instance {ι : Type u} {α : ι → Type v} [∀ i, PartialOrder (α i)] : PartialOrder (∀ i, α i) where
  le f g := ∀ i, f i ≤ g i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k i := le_trans (h i) (k i)
  le_antisymm _ _ h k := funext fun i => le_antisymm (h i) (k i)

instance {α : Type u} {β : Type v} [PartialOrder α] [PartialOrder β] : PartialOrder (α × β) where
  le p q := p.1 ≤ q.1 ∧ p.2 ≤ q.2
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨le_trans h.1 k.1, le_trans h.2 k.2⟩
  le_antisymm _ _ h k := Prod.ext (le_antisymm h.1 k.1) (le_antisymm h.2 k.2)

theorem pair_le_pair {α : Type u} {β : Type v} [PartialOrder α] [PartialOrder β] {a a' : α} {b b' : β} (h : a ≤ a')
    (k : b ≤ b') : (a, b) ≤ (a', b') := ⟨h, k⟩

instance {α : Type u} [PartialOrder α] {p : α → Prop} : PartialOrder {a // p a} where
  le a b := a.val ≤ b.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := Subtype.ext (le_antisymm h k)

instance : PartialOrder PUnit.{u + 1} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  le_antisymm _ _ _ _ := rfl

class OrderBot (α : Type u) [LE α] where
  bot : α
  bot_le : ∀ a, bot ≤ a

notation "⊥" => OrderBot.bot

theorem bot_le {α : Type u} [LE α] [OrderBot α] {a : α} : ⊥ ≤ a := OrderBot.bot_le a

theorem le_bot_iff {α : Type u} [PartialOrder α] [OrderBot α] {a : α} : a ≤ ⊥ ↔ a = ⊥ :=
  ⟨fun h => le_antisymm h bot_le, le_of_eq⟩

instance {ι : Type u} {α : ι → Type v} [∀ i, PartialOrder (α i)] [∀ i, OrderBot (α i)] : OrderBot (∀ i, α i) :=
  ⟨fun _ => ⊥, fun _ _ => bot_le⟩

def Monotone {α : Type u} {β : Type v} [LE α] [LE β] (f : α → β) : Prop := ∀ ⦃a b⦄, a ≤ b → f a ≤ f b

theorem monotone_nat_of_le_succ {α : Type u} [PartialOrder α] {f : Nat → α} (h : ∀ n, f n ≤ f (n + 1)) :
    Monotone f := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (h _)

structure OrderHom (α : Type u) (β : Type v) [LE α] [LE β] where
  toFun : α → β
  monotone' : Monotone toFun

infixr:25 " →o " => OrderHom

instance {α : Type u} {β : Type v} [LE α] [LE β] : CoeFun (α →o β) fun _ => α → β := ⟨OrderHom.toFun⟩

@[ext] theorem OrderHom.ext {α : Type u} {β : Type v} [LE α] [LE β] {f g : α →o β} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

theorem OrderHom.monotone {α : Type u} {β : Type v} [LE α] [LE β] (f : α →o β) : Monotone f := f.monotone'

end Metalean
