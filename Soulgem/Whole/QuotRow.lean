module

public import Soulgem.Checker.Records.Law
public import Soulgem.Theory.Gate.Own
public import Soulgem.Theory.Blocks.Proper

@[expose] public section

namespace Soulgem

variable {f : File} {Φ : Table}

theorem Passed.quot_checked (h : Passed f Φ) {q : Name} (hd : Φ.decl q = some .quot) : Checked (theBlocks Φ) q none :=
  Soulgem.quot_checked theBlocks_std hd ((h.eq (h.quot_line (Φ.mem_of_decl hd)).2).trans (by simp [Table.fixed, fixedRecord]))

end Soulgem
