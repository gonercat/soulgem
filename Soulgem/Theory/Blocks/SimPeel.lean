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
public import Soulgem.Theory.Blocks.RuleTerm

/-! Terms up to annotations have the same binders and the same spines. -/

@[expose] public section

namespace Soulgem

variable {A : Name → Nat → Prop}

def Tree.headName : Tree → Option Name
  | const c _ => some c
  | app f _ => f.headName
  | _ => none

end Soulgem
