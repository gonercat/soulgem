module

/-! Lists related place by place, chains of a relation, and short forms for the order of `Nat`. -/

@[expose] public section

set_option autoImplicit false

universe u v w

theorem Nat.le.trans {a b c : Nat} (h : Nat.le a b) (h' : b ≤ c) : a ≤ c := Nat.le_trans h h'
theorem Nat.le.le {a b : Nat} (h : Nat.le (a + 1) b) : a ≤ b := Nat.le_of_lt h

namespace Soulgem

theorem congrArg₂ {α : Sort u} {β : Sort v} {γ : Sort w} (f : α → β → γ) {a a' : α} {b b' : β} : a = a' → b = b' → f a b = f a' b'
  | rfl, rfl => rfl

/-- The lists have one length, and entries at one place are related. -/
inductive List.Forall₂ {α : Type u} {β : Type v} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} (head : R a b) (tail : Forall₂ R as bs) : Forall₂ R (a :: as) (b :: bs)

/-- `b` is reached from `a` by steps of `r`, none included. -/
inductive Reach {α : Type u} (r : α → α → Prop) : α → α → Prop
  | refl {a : α} : Reach r a a
  | head {a b c : α} (step : r a b) (rest : Reach r b c) : Reach r a c

theorem Reach.trans {α : Type u} {r : α → α → Prop} {a b c : α} (h : Reach r a b) (k : Reach r b c) : Reach r a c := by
  induction h with
  | refl => exact k
  | head s _ ih => exact .head s (ih k)

theorem Reach.keeps {α : Type u} {r : α → α → Prop} {P : α → Prop} (k : ∀ x y, P x → r x y → P y) {a b : α} (h : Reach r a b) : P a → P b := by
  induction h with
  | refl => exact id
  | head s _ ih => exact fun e => ih (k _ _ e s)

end Soulgem
