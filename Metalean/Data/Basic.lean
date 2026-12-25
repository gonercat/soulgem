/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

@[expose] public section

universe u v w

theorem Nat.le.trans {a b c : Nat} (h : Nat.le a b) (k : b ≤ c) : a ≤ c := Nat.le_trans h k

theorem Nat.le.trans_le {a b c : Nat} (h : Nat.le (a + 1) b) (k : b ≤ c) : a < c := Nat.le_trans h k

theorem Nat.le.le {a b : Nat} (h : Nat.le (a + 1) b) : a ≤ b := Nat.le_of_lt h

theorem Nat.le.ne {a b : Nat} (h : Nat.le (a + 1) b) : a ≠ b := Nat.ne_of_lt h

namespace Metalean

theorem congrArg₂ {α : Sort u} {β : Sort v} {γ : Sort w} (f : α → β → γ) {a a' : α} {b b' : β}
    (h : a = a') (k : b = b') : f a b = f a' b' := h ▸ k ▸ rfl

instance {α : Type u} {P : Option α → Prop} [Decidable (P none)] [Decidable (∀ a, P (some a))] : Decidable (∀ x, P x) :=
  decidable_of_iff (P none ∧ ∀ a, P (some a)) ⟨fun h => fun | none => h.1 | some a => h.2 a, fun h => ⟨h _, fun _ => h _⟩⟩

instance {α : Type u} {β : α → Type v} {P : (a : α) × β a → Prop} [Decidable (∀ a b, P ⟨a, b⟩)] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ a b, P ⟨a, b⟩) ⟨fun h x => h x.1 x.2, fun h a b => h ⟨a, b⟩⟩

end Metalean
