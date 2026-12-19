module

public import Soulgem.SpecK.NatOps.Fast
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Init.System.IO
import all Init.System.IOError
import all Init.System.ST
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
public import Std.Data.HashMap.Basic

@[expose] public section

/-!
# Sharing-aware substitution in the search (Gen only, outside every claim)

`instP` is `VExpr.inst` memoized by the address of the subterm (and depth), so its work follows the DAG; the checker
re-derives every answer, so a wrong one costs coverage only. Addresses are of objects the arguments and the memo
tables keep alive for the whole call, so they are stable within it.
-/
namespace Sgcheck.Search
open Lean4Lean Soulgem.SpecK.NatOps

/-- A boolean FOLD_ switch: unset or "0" is off, "1" is on, anything else is refused. A value like
FOLD_EQMEMO=65536 is refused instead of being read as off. -/
def parseSwitch (name : String) (v : Option String) : Except String Bool :=
  match v with
  | none | some "0" => .ok false
  | some "1" => .ok true
  | some v => .error s!"{name}={v}: expected 0 or 1"

/-- `parseSwitch` on the environment; a bad value throws, so the fold stops at start. -/
def envSwitch (name : String) : IO Bool := do
  match parseSwitch name (← IO.getEnv name) with
  | .ok b => pure b
  | .error e => throw (IO.userError e)

-- selftest (build gate): a bad value is refused naming the value; 0, 1 and unset are accepted
private def switchMsg (r : Except String Bool) : String := match r with | .error e => e | .ok b => s!"ok {b}"
#guard switchMsg (parseSwitch "FOLD_EQMEMO" (some "65536")) == "FOLD_EQMEMO=65536: expected 0 or 1"
#guard switchMsg (parseSwitch "X" none) == "ok false" && switchMsg (parseSwitch "X" (some "0")) == "ok false"
  && switchMsg (parseSwitch "X" (some "1")) == "ok true"

/-- A substitution over the plain walk's allowance goes to `instP` (memoized), and
`bounded` measures a large step by its distinct subterms (the DAG step guard). FOLD_SHAREINST=1 turns both on for
every item. Off by default: on some roots the memo's misses cost more than they save. -/
initialize shareInst : Bool ← envSwitch "FOLD_SHAREINST"

private unsafe def key (e : VExpr) : USize := ptrAddrUnsafe e

/-- The memoized substitution's state: lift memo (address, shift, cutoff), inst memo (address, depth), misses. -/
structure IM where
  lifts : Std.HashMap (USize × Nat × Nat) VExpr := {}
  insts : Std.HashMap (USize × Nat) VExpr := {}
  miss : Nat := 0

/-- `e.liftN n c`, memoized by (address, n, c); every miss spends one of `cap`. -/
@[no_expose] unsafe def liftP (cap n : Nat) (e : VExpr) (c : Nat) : StateT IM Option VExpr := do
  if let some r := (← get).lifts[(key e, n, c)]? then return r
  let s ← get; if s.miss ≥ cap then failure
  set { s with miss := s.miss + 1 }
  let r ← match e with
    | .bvar i => pure (.bvar (liftVar n i c))
    | .app f a => do pure (.app (← liftP cap n f c) (← liftP cap n a c))
    | .lam A b => do pure (.lam (← liftP cap n A c) (← liftP cap n b (c + 1)))
    | .forallE A b => do pure (.forallE (← liftP cap n A c) (← liftP cap n b (c + 1)))
    | e => pure e
  modify fun s => { s with lifts := s.lifts.insert (key e, n, c) r }; pure r

/-- `b.inst a k`, memoized by (address, k), the lift of `a` memoized as well; every miss spends one of `cap`. -/
@[no_expose] unsafe def instPU (cap : Nat) (a : VExpr) (b : VExpr) (k : Nat) : StateT IM Option VExpr := do
  if let some r := (← get).insts[(key b, k)]? then return r
  let s ← get; if s.miss ≥ cap then failure
  set { s with miss := s.miss + 1 }
  let r ← match b with
    | .bvar i => if i < k then pure (.bvar i) else if i = k then
        (if k = 0 then pure a else liftP cap k a 0) else pure (.bvar (i - 1))
    | .app f x => do pure (.app (← instPU cap a f k) (← instPU cap a x k))
    | .lam A x => do pure (.lam (← instPU cap a A k) (← instPU cap a x (k + 1)))
    | .forallE A x => do pure (.forallE (← instPU cap a A k) (← instPU cap a x (k + 1)))
    | e => pure e
  modify fun s => { s with insts := s.insts.insert (key b, k) r }; pure r

/-- `b.inst a` on at most `cap` memo misses, with the misses spent; `none` past the cap. -/
unsafe def instPImpl (cap : Nat) (b a : VExpr) : Option (VExpr × Nat) :=
  match (instPU cap a b 0).run {} with
  | some (r, s) => some (r, s.miss)
  | none => none
@[implemented_by instPImpl] opaque instP (cap : Nat) (b a : VExpr) : Option (VExpr × Nat)

end Sgcheck.Search
