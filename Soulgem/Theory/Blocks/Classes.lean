module

public import Soulgem.Theory.Blocks.RuleTerm
public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Soulgem.Theory.Typing.Basics
public import Soulgem.Theory.Blocks.RawTerms
public import Soulgem.Checker.Blocks.BlockTerm
public import Soulgem.Theory.Blocks.Skeleton
public import Soulgem.Theory.Blocks.Placed
public import Soulgem.Theory.Blocks.Transfer
public import Soulgem.Theory.Blocks.Scope

/-! Every class of a block, its own types and its containers, read at levels and parameters. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

structure GroupAt where
  block : RawBlock
  levels : List RawLevel
  params : List Tree

def recordOf (Φ : Table) (b : RawBlock) (c : Name) : RawBlock :=
  match Φ.decl c with
  | some (.block b') => b'
  | _ => b

end Soulgem
