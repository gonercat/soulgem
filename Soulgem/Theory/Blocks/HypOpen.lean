module

public import Soulgem.Theory.Blocks.Opening
public import Soulgem.Checker.Blocks.InGroup

/-! The generated hypothesis of a field, opened, is the hypothesis of its form. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

abbrev selfLevels (ps : List Name) : List RawLevel := ps.map .param

theorem RawLevel.subst_self (ps : List Name) (l : RawLevel) : l.subst ps (selfLevels ps) = l := by
  induction l <;> grind [subst]

namespace Tree

variable {ρ : Nat → Tree} {ps : List Name} {ls : List RawLevel}

theorem instL_self (ps : List Name) (t : Tree) : t.instL ps (selfLevels ps) = t := by
  induction t <;> simp_all [instL, RawLevel.subst_self]

end Tree

def DForm.ReadsIn (P : Nat → Prop) : Nat → DForm → Prop
  | _, .const => True
  | e, .pi A φ => A.atoms = ∅ ∧ (∀ i, A.reads i → i < e ∨ P (i - e)) ∧ φ.ReadsIn P (e + 1)
  | e, .recur _ is => ∀ t ∈ is, t.atoms = ∅ ∧ ∀ i, t.reads i → i < e ∨ P (i - e)

def DForm.ClassIn (U : Nat × Nat → Prop) : DForm → Prop
  | .const => True
  | .pi _ φ => φ.ClassIn U
  | .recur k _ => U k

end Soulgem
