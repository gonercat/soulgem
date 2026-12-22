module

public import Soulgem.SpecK.NatOps.OpBeq
public import Soulgem.SpecK.NatOps.Replay
public import Soulgem.SpecK.Pin438.NatOps.BeqPinData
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
theorem beq_eqns_ok : Op.EqnsOk Soulgem.SpecK.Pin438.NatOps.beqConsts Soulgem.SpecK.Pin438.NatOps.beqDefs Op.beqEqns := by replay_eqns

end Soulgem.SpecK.Pin438.NatOps
