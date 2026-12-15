/- The bitwise operations' shared rows: proved by replay (`replay_rows`, Replay.lean). -/
import Soulgem.SpecK.NatOps.Replay
import Soulgem.SpecK.NatOps.WF.Bits.Env
import Soulgem.SpecK.NatOps.WFStep
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean
set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem bitsRows_hold : RowsOk bitsOp.env bitsOp.rows := by replay_rows bitsOp

/-- The bitwise operations' shared rows hold at closure(`Nat.bitwise`); each operation lifts them.
  -/
theorem bitsAllRows_ok : RowsOk bitsEnv fuelBitsHoles.allRows := bitsRows_hold

end Soulgem.SpecK.NatOps.Op
