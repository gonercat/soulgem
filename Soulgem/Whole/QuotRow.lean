module

public import Soulgem.Theory.Gate.Own

@[expose] public section

namespace Soulgem

variable {f : File} {Φ : Table}

theorem Passed.eq_line (h : Passed f Φ) {q : Name} (hd : Φ.decl q = some .quot) : Φ.decl `Eq = Φ.fixed `Eq :=
  h.eq (h.quot_line (Φ.mem_of_decl hd)).2

end Soulgem
