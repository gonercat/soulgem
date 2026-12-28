module

public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Soulgem.Theory.Typing.Basics
public import Soulgem.Theory.Blocks.Scope
public import Soulgem.Checker.Blocks.BlockTerm
public import Soulgem.Theory.Blocks.Skeleton
public import Soulgem.Theory.Blocks.Placed

/-! The stored right side of a rule matches the one that the block gives. -/

@[expose] public section

namespace Soulgem

variable {R R' : Tree} {xP xC xM : List (Nat × Tree)}

end Soulgem
