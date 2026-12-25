module

public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.QuotType
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Truth.StdBlocks

/-! What the proofs need from the translation of blocks. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table}

structure Blocks.Laws (B : Blocks Φ) : Prop where
  lawful : B.Lawful
  std : B.Std
  eqTerm : EqTerm B
  types : ConstTypeLaw B fun d => ∃ b, d = .block b
  proj : ProjLaw B
  iota : IotaLaw B

end Soulgem
