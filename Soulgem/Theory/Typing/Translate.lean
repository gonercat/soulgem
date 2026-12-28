module

public import Soulgem.Theory.Typing.Raw

/-! The translation of raw terms to the theory. A constant becomes a closed term. -/

@[expose] public section

namespace Soulgem

abbrev Place := Name → Option Nat

variable {Φ : Table}

end Soulgem
