module

public import Sgcheck.U.Tr
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Init.System.IO
import all Init.System.ST
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! Diagnostic -/

namespace Sgcheck.U.Probe
open Lean Lean4Lean

def direct (n : Nat) : Store := Id.run do
  let mut s : Store := {}
  for i in [0:n] do s := (s.intern (.bvar i)).1
  return s

def viaM (n : Nat) : M Unit := do for i in [0:n] do let _ ← M.intern (.bvar i)
def viaTM (n : Nat) : TM Unit := do for i in [0:n] do let _ ← TM.u (M.intern (.bvar i))
def run (n : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let s := direct n
  IO.println s!"direct {s.size} {(← IO.monoMsNow) - t0} ms"
  let t0 ← IO.monoMsNow
  match (viaM n).run {} with
  | .ok _ st => IO.println s!"viaM {st.s.size} {(← IO.monoMsNow) - t0} ms"
  | .error e _ => IO.println e
  let t0 ← IO.monoMsNow
  match (viaTM n).run { u := {}, src := {} } with
  | .ok _ st => IO.println s!"viaTM {st.u.s.size} {(← IO.monoMsNow) - t0} ms"
  | .error e _ => IO.println e

end Sgcheck.U.Probe
