module

public import Soulgem.SpecK.NatOps.Replay
public import Soulgem.SpecK.NatOps.OpMod
public import Soulgem.SpecK.NatOps.WFStep
public import Soulgem.SpecK.NatOps.OpAddRun
public import Soulgem.SpecK.NatOps.OpBleRun
public import Soulgem.SpecK.NatOps.OpSubRun
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level
public meta import Soulgem.SpecK.NatOps.FuelHoleData

@[expose] public section

namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean
set_option maxRecDepth 100000

theorem modPins_ok : wfPinsB modOp.groups modOp.consts = true := by decide +kernel

theorem modEnv_closed : Closed modEnv :=
  modOp.closed (show Core.Closed [.eq] by unfold Core.Closed; decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem modRows_hold : RowsOk modOp.env modOp.rows := by replay_rows modOp

theorem mod_facts : ModFacts modEnv :=
  modFacts_of modEnv_closed modRows_hold
    (modOp.addFacts modPins_ok (by decide +kernel) add_eqns_ok)
    (modOp.bleFacts modPins_ok (by decide +kernel) ble_eqns_ok)
    (modOp.subFacts modPins_ok (by decide +kernel) sub_eqns_ok)

theorem mod_step {kp : Soulgem.Spec.KProfile}
    {env : VEnv} {U : Nat} {Γ : List VExpr} (hG : Core.coreEnvOf [.eq] ≤ env)
    (hB : PinCore modConsts modDefs env) (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.mod a b).lhsB (NatStep.mod a b).rhsB (NatStep.mod a b).ty :=
  modOp.step mod_facts hG hB hN a b

end Soulgem.SpecK.NatOps.Op
