/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* mathlib, Mathlib/Logic/Relation.lean
  Copyright (c) 2018 Johannes Hölzl. Authors: Johannes Hölzl. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

@[expose] public section

/-! Closures of relations. -/

universe u v

namespace Metalean

variable {α : Type u} {β : Type v} {r : α → α → Prop} {a b c : α}

/-- The reflexive and transitive closure of `r`. -/
inductive ReflTransGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflTransGen r a a
  | tail {b c : α} : ReflTransGen r a b → r b c → ReflTransGen r a c

theorem ReflTransGen.lift {p : β → β → Prop} (f : α → β) (h : ∀ a b, r a b → p (f a) (f b))
    (hab : ReflTransGen r a b) : ReflTransGen p (f a) (f b) := by
  induction hab with
  | refl => exact .refl
  | tail _ k ih => exact ih.tail (h _ _ k)

namespace Relation.TransGen

theorem lift {p : β → β → Prop} (f : α → β) (h : ∀ a b, r a b → p (f a) (f b)) (a b : α)
    (hab : Relation.TransGen r a b) : Relation.TransGen p (f a) (f b) := by
  induction hab with
  | single k => exact .single (h _ _ k)
  | tail _ k ih => exact ih.tail (h _ _ k)

theorem mono {p : α → α → Prop} (h : ∀ a b, r a b → p a b) (a b : α) :
    Relation.TransGen r a b → Relation.TransGen p a b := lift id h a b

theorem swap (a b : α) (h : Relation.TransGen r b a) : Relation.TransGen (fun a b => r b a) a b := by
  induction h with
  | single k => exact .single k
  | tail _ k ih => exact .trans (.single k) ih

@[elab_as_elim]
theorem trans_induction_on {P : ∀ {a b : α}, Relation.TransGen r a b → Prop} {a b : α}
    (h : Relation.TransGen r a b) (single : ∀ {a b} (h : r a b), P (.single h))
    (trans : ∀ {a b c} (h₁ : Relation.TransGen r a b) (h₂ : Relation.TransGen r b c), P h₁ → P h₂ → P (h₁.trans h₂)) :
    P h := by
  induction h with
  | single k => exact single k
  | tail h k ih => exact trans h (.single k) ih (single k)

@[elab_as_elim]
theorem head_induction_on {b : α} {P : ∀ a, Relation.TransGen r a b → Prop} {a : α}
    (h : Relation.TransGen r a b) (single : ∀ {a} (h : r a b), P a (.single h))
    (head : ∀ {a c} (h' : r a c) (h : Relation.TransGen r c b), P c h → P a (.trans (.single h') h)) : P a h := by
  induction h with
  | single k => exact single k
  | tail h k ih => exact ih (P := fun _ h => P _ (h.tail k)) (fun h => head h (.single k) (single k)) fun h h' => head h (h'.tail k)

theorem exists_head {a b : α} (h : Relation.TransGen r a b) : ∃ c, r a c := by
  induction h with
  | single k => exact ⟨_, k⟩
  | tail _ _ ih => exact ih

end Relation.TransGen

end Metalean
