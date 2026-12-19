module

public meta import Soulgem.SpecK.NatOps.NumFams
public import Examples.Checker.CheckWFConv
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
public import Lean.Declaration
public import Std.Data.HashMap.Basic

@[expose] public section

/-! # What the ported search reads -/

namespace Sgcheck.Search
open Lean Lean4Lean Soulgem.SpecK.NatOps

def sizeOver (n : Nat) (e : VExpr) : Bool := go e (n + 1) == 0
where go : VExpr → Nat → Nat
  | _, 0 => 0
  | .app f a, k | .lam f a, k | .forallE f a, k => go a (go f (k - 1))
  | _, k => k - 1

structure RecShape where
  nPre : Nat
  ni : Nat
  rules : List (Name × Nat × Nat)
  k : Bool := false

structure KEnv where
  m : Std.HashMap Name ConstantInfo := {}

def KEnv.find? (env : KEnv) (n : Name) : Option ConstantInfo := env.m[n]?

end Sgcheck.Search

namespace Sgcheck.Search
def iotaName (rec : Lean.Name) (q : Nat) : Lean.Name := .num (.str rec "_iota") q
def etaKey (mk : Lean.Name) : Lean.Name := mk.str "_eta"
end Sgcheck.Search
