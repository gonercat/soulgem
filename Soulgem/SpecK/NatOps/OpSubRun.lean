module

public import Soulgem.SpecK.NatOps.OpSub
public import Soulgem.SpecK.NatOps.Replay
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean
set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem sub_eqns_ok : Op.EqnsOk subConsts subDefs Op.subEqnsOp := by replay_eqns

/-- N3 at `Nat.sub` from closure(`Nat.sub`)'s pins and the `Nat` block only (KN r6). -/
theorem sub_step {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore subConsts subDefs env)
    (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.sub a b).lhsB (NatStep.sub a b).rhsB (NatStep.sub a b).ty :=
  Op.sub_step_of sub_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
