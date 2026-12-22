module

public import Soulgem.SpecK.NatOps.Replay
public import Soulgem.SpecK.NatOps.OpShiftRight
public import Soulgem.SpecK.NatOps.WFStep
public import Soulgem.SpecK.NatOps.OpAddRun
public import Soulgem.SpecK.NatOps.WF.Div.Run
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level
public meta import Soulgem.SpecK.NatOps.WFEnv

@[expose] public section

namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean
set_option maxRecDepth 100000

theorem shiftRightPins_ok : wfPinsB shiftRightOp.groups shiftRightOp.consts = true := by decide +kernel

theorem shiftRightEnv_closed : Closed shiftRightEnv :=
  shiftRightOp.closed (show Core.Closed [.eq] by unfold Core.Closed; decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem shiftRightRows_hold : RowsOk shiftRightOp.env shiftRightOp.rows := by replay_rows shiftRightOp

theorem shiftRight_facts : ShrFacts shiftRightEnv :=
  shiftRightFacts_of shiftRightEnv_closed shiftRightRows_hold
    (shiftRightOp.addFacts shiftRightPins_ok (by decide +kernel) add_eqns_ok)
    (div_facts.mono (shiftRightOp.liftOp (o' := divOp) shiftRightPins_ok rfl (by decide +kernel)))

theorem shiftRight_step {kp : Soulgem.Spec.KProfile}
    {env : VEnv} {U : Nat} {Γ : List VExpr} (hG : Core.coreEnvOf [.eq] ≤ env)
    (hB : PinCore shiftRightConsts shiftRightDefs env)
    (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.shr a b).lhsB (NatStep.shr a b).rhsB (NatStep.shr a b).ty :=
  shiftRightOp.step shiftRight_facts hG hB hN a b

end Soulgem.SpecK.NatOps.Op
