module

public import Soulgem.Statement.Term

@[expose] public section

namespace Soulgem

structure ReadEv where
  off : Nat
  want : Nat
  got : Bytes
deriving DecidableEq

def ReadEv.isEnd (r : ReadEv) : Bool := decide (0 < r.want) && r.got.isEmpty

def ReadEv.at (r : ReadEv) (i : Nat) : Option UInt8 :=
  if r.off ≤ i then r.got[i - r.off]? else none

def lastAt (rs : List ReadEv) (i : Nat) : Option UInt8 := rs.reverse.findSome? (·.at i)

def inputEnd (rs : List ReadEv) : Option Nat := (rs.reverse.find? ReadEv.isEnd).map (·.off)

/-- The byte string the run read: the last answer at every offset, up to the last end of file. -/
def inputOf (rs : List ReadEv) : Option Bytes :=
  (inputEnd rs).bind fun e => (List.range e).mapM (lastAt rs)

inductive Exit
  | code (n : Nat)
  | killed
deriving DecidableEq

structure Run where
  reads : List ReadEv
  reported : Bytes
  exit : Exit

def Run.input (x : Run) : Option Bytes := inputOf x.reads

end Soulgem
