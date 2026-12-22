module

public import Soulgem.SpecK.NatOps.OpBle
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
theorem ble_eqns_ok : Op.EqnsOk bleConsts bleDefs Op.bleEqns := by replay_eqns

/-- N3 at `Nat.ble` from closure(`Nat.ble`)'s pins and the `Nat` block only (KN r6). -/
theorem ble_step {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore bleConsts bleDefs env)
    (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.ble a b).lhsB (NatStep.ble a b).rhsB (NatStep.ble a b).ty :=
  Op.ble_step_of ble_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
