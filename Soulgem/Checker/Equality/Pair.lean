module

public import Soulgem.Checker.Equality.Spec
public import Soulgem.Checker.Infer.App

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {m : Mem} {G : Ghost} {a b v r : Nat}

theorem EqV.pairOk (h : EqV m G B a b) : PairOk m G B a b := fun W n T' f s _ hT =>
  ⟨fun T f' s' _ hT' _ => (h W _ _ (.inl ⟨T, f', s', rfl⟩) (.inl ⟨T', f, s, rfl⟩)).types hT' hT,
    fun ka t f' s' _ ⟨_, ht⟩ => conv ht ((h W _ _ (.inr ⟨ka, t, f', s', ht⟩) (.inl ⟨T', f, s, rfl⟩)).types (regular ht) hT)⟩

theorem TypeOfOk.tyV (h : TypeOfOk m G B v r) : TyV m G B v r := by
  intro W t f g
  obtain ⟨n, hn⟩ := t.atoms_bound
  rcases h W n t f g hn with ⟨T, f', s, -, x⟩ | ⟨k, s, f', st, -, T, h1, h2⟩
  · exact ⟨_, .inl ⟨T, f', s, rfl⟩, x⟩
  · exact ⟨T, .inr ⟨k, s, f', st, h2⟩, h1⟩

end Soulgem.R
