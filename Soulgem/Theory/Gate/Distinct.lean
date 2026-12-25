module

public import Std.Data.HashSet

@[expose] public section

namespace Soulgem

def distinct : List Lean.Name → Std.HashSet Lean.Name → Bool
  | [], _ => true
  | a :: l, s => !s.contains a && distinct l (s.insert a)

theorem distinct_iff (l : List Lean.Name) (s : Std.HashSet Lean.Name) :
    distinct l s = true ↔ l.Nodup ∧ ∀ a ∈ l, a ∉ s := by
  induction l generalizing s with
  | nil => simp [distinct]
  | cons a l ih =>
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, ih,
      Std.HashSet.mem_insert, List.nodup_cons, List.mem_cons, forall_eq_or_imp, beq_iff_eq, not_or,
      Std.HashSet.contains_eq_false_iff_not_mem]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun h => (h3 a h).1 rfl, h2⟩, h1, fun b hb => (h3 b hb).2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h3, h2, fun b hb => ⟨fun h => h1 (h ▸ hb), h4 b hb⟩⟩

instance (priority := high) (l : List Lean.Name) : Decidable l.Nodup :=
  decidable_of_iff (distinct l ∅ = true) (by simp [distinct_iff])

end Soulgem
