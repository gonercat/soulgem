module

public import Soulgem.SpecK.NatOps.OpAdd
public import Soulgem.SpecK.NatOps.Replay
public import Soulgem.SpecK.Pin438.NatOps.AddPinData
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
theorem add_eqns_ok : Op.EqnsOk Soulgem.SpecK.Pin438.NatOps.addConsts Soulgem.SpecK.Pin438.NatOps.addDefs Op.addEqns := by replay_eqns

end Soulgem.SpecK.Pin438.NatOps
