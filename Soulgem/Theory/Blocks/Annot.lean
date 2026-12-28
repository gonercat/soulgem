module

public import Soulgem.Theory.Blocks.At

/-! Annotations are the definitions `fun a => a` and `fun a _ => a` of the table. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

/-- `c` is the identity (1) or the first of two arguments (2). -/
inductive Annot (Φ : Table) : Name → Nat → Prop
  | one {c ps A X} : Φ.decl c = some (.def ps A (.lam X (.bvar 0))) → Annot Φ c 1
  | two {c ps A X Y} : Φ.decl c = some (.def ps A (.lam X (.lam Y (.bvar 1)))) → Annot Φ c 2

variable {pl : Place}

end Soulgem
