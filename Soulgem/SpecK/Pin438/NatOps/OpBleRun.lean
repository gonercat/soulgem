module

public import Soulgem.SpecK.NatOps.OpBle
public import Soulgem.SpecK.NatOps.Replay
public import Soulgem.SpecK.Pin438.NatOps.BlePinData
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

namespace Soulgem.SpecK.Pin438.NatOps
open Soulgem.SpecK.NatOps
set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem ble_eqns_ok : Op.EqnsOk Soulgem.SpecK.Pin438.NatOps.bleConsts Soulgem.SpecK.Pin438.NatOps.bleDefs Op.bleEqns := by replay_eqns

end Soulgem.SpecK.Pin438.NatOps
