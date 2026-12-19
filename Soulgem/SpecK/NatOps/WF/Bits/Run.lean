module

public import Soulgem.SpecK.NatOps.Replay
public import Soulgem.SpecK.NatOps.WF.Bits.Env
public import Soulgem.SpecK.NatOps.WFStep
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level
public meta import Soulgem.SpecK.NatOps.FuelHoleData

@[expose] public section

namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean
set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem bitsRows_hold : RowsOk bitsOp.env bitsOp.rows := by replay_rows bitsOp

theorem bitsAllRows_ok : RowsOk bitsEnv fuelBitsHoles.allRows := bitsRows_hold

end Soulgem.SpecK.NatOps.Op
