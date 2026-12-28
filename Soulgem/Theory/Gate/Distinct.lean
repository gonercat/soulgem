module

public import Std.Data.HashSet

@[expose] public section

namespace Soulgem

def distinct : List Lean.Name → Std.HashSet Lean.Name → Bool
  | [], _ => true
  | a :: l, s => !s.contains a && distinct l (s.insert a)

theorem distinct_iff (l : List Lean.Name) (s : Std.HashSet Lean.Name) :
    distinct l s = true ↔ l.Nodup ∧ ∀ a ∈ l, a ∉ s := by
  induction l generalizing s <;> grind [distinct]

instance (priority := high) (l : List Lean.Name) : Decidable l.Nodup :=
  decidable_of_iff (distinct l ∅ = true) (by simp [distinct_iff])

end Soulgem
