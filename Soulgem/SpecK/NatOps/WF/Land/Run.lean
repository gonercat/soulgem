module

public import Soulgem.SpecK.NatOps.Replay
public import Soulgem.SpecK.NatOps.OpBits
public import Soulgem.SpecK.NatOps.WFStep
public import Soulgem.SpecK.NatOps.WF.Bits.Run
public import Soulgem.SpecK.NatOps.OpAddRun
public import Soulgem.SpecK.NatOps.OpBeqRun
public import Soulgem.SpecK.NatOps.WF.Div.Run
public import Soulgem.SpecK.NatOps.WF.Mod.Run
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean
set_option maxRecDepth 100000

theorem landPins_ok : wfPinsB landOp.groups landOp.consts = true := by decide +kernel

theorem landEnv_closed : Closed landEnv :=
  landOp.closed (show Core.Closed [.eq] by unfold Core.Closed; decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem landRows_hold : RowsOk landOp.env landOp.rows := by replay_rows landOp

theorem land_facts : LandFacts landEnv :=
  landFacts_of landEnv_closed landRows_hold
    (bitsAllRows_ok.mono (landOp.liftOp (o' := bitsOp) landPins_ok rfl (by decide +kernel)))
    (landOp.addFacts landPins_ok (by decide +kernel) add_eqns_ok)
    (landOp.beqFacts landPins_ok (by decide +kernel) beq_eqns_ok)
    (div_facts.mono (landOp.liftOp (o' := divOp) landPins_ok rfl (by decide +kernel)))
    (mod_facts.mono (landOp.liftOp (o' := modOp) landPins_ok rfl (by decide +kernel)))

theorem land_step {kp : Soulgem.Spec.KProfile}
    {env : VEnv} {U : Nat} {Γ : List VExpr} (hG : Core.coreEnvOf [.eq] ≤ env)
    (hB : PinCore landConsts landDefs env) (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.land a b).lhsB (NatStep.land a b).rhsB (NatStep.land a b).ty :=
  landOp.step land_facts hG hB hN a b

end Soulgem.SpecK.NatOps.Op
