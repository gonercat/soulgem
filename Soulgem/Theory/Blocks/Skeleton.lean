module

public import Soulgem.Theory.Typing.Raw

@[expose] public section

namespace Soulgem

/-- Class `(0, s)` is the own type `s`, `(g + 1, s)` is type `s` of the instance `g`. -/
inductive RForm where
  | const
  | pi (x : Nat × Tree) (φ : RForm)
  | recur (k : Nat × Nat) (is : List Tree)

def RForm.Rec : RForm → Prop
  | .const => False
  | .pi _ φ => φ.Rec
  | .recur .. => True

structure RCtor where
  fields : List ((Nat × Tree) × RawLevel)
  targets : List Tree
  forms : List RForm

structure RType where
  indices : List ((Nat × Tree) × RawLevel)
  ctors : List RCtor

structure RICtor where
  fields : List (Nat × Tree)
  targets : List Tree
  forms : List RForm

structure RInst where
  head : Name
  levels : List RawLevel
  params : List Tree
  ctors : List (List RICtor)

structure Skel where
  lps : List Name
  params : List ((Nat × Tree) × RawLevel)
  level : RawLevel
  own : List (Nat × Tree)
  types : List RType
  insts : List RInst
  eta : List Bool

end Soulgem
