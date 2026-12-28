module

public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts

/-! Consistency, for a theorem of the file. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

def IsAxiom (Φ : Table) (c : Name) : Prop := ∃ ps A, Φ.decl c = some (.axiom ps A)

end Soulgem
