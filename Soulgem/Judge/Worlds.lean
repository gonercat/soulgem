module

public import Soulgem.Judge.Laws

/-! The worlds in which the facts about one declaration are read. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

structure Worlds (Φ : Table) where
  judge : Judge Φ
  At : World judge → Prop

end Soulgem
