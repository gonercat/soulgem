module

public import Soulgem.Checker.Blocks.InCxt
public import Soulgem.Checker.Blocks.InVars
public import Soulgem.Theory.Blocks.Scope
public import Soulgem.Checker.Blocks.BlockTerm
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Blocks.Skeleton
public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Soulgem.Theory.Blocks.Placed
public import Soulgem.Theory.Typing.Basics

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ps : List Name} {ls : List RawLevel} {r : Nat → Nat} {ρ : Nat → Tree}

namespace Tree

theorem put_instL (W : Nat → Tree) (t : Tree) (d : Nat) : (t.put W d).instL ps ls = (t.instL ps ls).put (fun i => (W i).instL ps ls) d := by
  induction t generalizing d with
  | bvar i =>
    simp only [put, instL]
    split
    · rfl
    · exact lift_instL _ _ _
  | _ => simp_all [put, instL]

theorem lift_zero (t : Tree) (c : Nat) : t.lift 0 c = t := by
  induction t generalizing c <;> simp_all [lift]

end Tree

end Soulgem
