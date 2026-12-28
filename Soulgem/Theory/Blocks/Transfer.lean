module

public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Blocks.Reads

/-! A term of a record read before its block is there, and the same term afterwards at parameters and levels. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

theorem map_param_subst {ps : List Name} (hn : ps.Nodup) {ls : List RawLevel} (hl : ls.length = ps.length) :
    (ps.map RawLevel.param).map (·.subst ps ls) = ls := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  have hi : i < ps.length := by simpa using h1
  simp [RawLevel.subst, List.Nodup.idxOf_getElem hn, h2]

end Soulgem
