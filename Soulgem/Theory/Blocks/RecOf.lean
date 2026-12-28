module

public import Soulgem.Theory.Blocks.Classes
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
public import Soulgem.Theory.Blocks.SimPeel
public import Soulgem.Theory.Blocks.RawTerms
public import Soulgem.Theory.Blocks.Transfer

/-! The stored type of a recursor from the skeleton and raw conditions. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

def recRaw (nl : Nat) (ps : List Name) : Option (List RawLevel × RawLevel) :=
  if ps.length = nl + 1 then some (ps.tail.map .param, .param (ps.headD .anonymous))
  else if ps.length = nl then some (ps.map .param, .zero) else none

variable {S : Skel} {pl₀ : Place} {pl : Place} {b : RawBlock}

end Soulgem
