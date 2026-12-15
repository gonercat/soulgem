import Sgcheck.U.Tr

/-! Diagnostic (c34u log 5): the cost of interning new nodes directly, through `M`, through `TM.u`. A cost that grows
with the store size means a copy per push. -/

namespace Sgcheck.U.Probe
open Lean Lean4Lean

def direct (n : Nat) : Store := Id.run do
  let mut s : Store := {}
  for i in [0:n] do s := (s.intern (.bvar i)).1
  return s

def viaM (n : Nat) : M Unit := do for i in [0:n] do let _ ← M.intern (.bvar i)
def viaTM (n : Nat) : TM Unit := do for i in [0:n] do let _ ← TM.u (M.intern (.bvar i))
def viaLift (n : Nat) : M Unit := do
  let a ← M.intern (.bvar 1)
  for i in [0:n] do
    let b ← M.intern (.app a (← M.intern (.bvar (i + 2))))
    let _ ← M.lift 1 b 0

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
  let t0 ← IO.monoMsNow
  match (viaLift n).run {} with
  | .ok _ st => IO.println s!"viaLift {st.s.size} {(← IO.monoMsNow) - t0} ms"
  | .error e _ => IO.println e

end Sgcheck.U.Probe
