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

theorem xorPins_ok : wfPinsB xorOp.groups xorOp.consts = true := by decide +kernel

theorem xorEnv_closed : Closed xorEnv :=
  xorOp.closed (show Core.Closed [.eq] by unfold Core.Closed; decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem xorRows_hold : RowsOk xorOp.env xorOp.rows := by replay_rows xorOp

theorem xor_facts : XorFacts xorEnv :=
  xorFacts_of xorEnv_closed xorRows_hold
    (bitsAllRows_ok.mono (xorOp.liftOp (o' := bitsOp) xorPins_ok rfl (by decide +kernel)))
    (xorOp.addFacts xorPins_ok (by decide +kernel) add_eqns_ok)
    (xorOp.beqFacts xorPins_ok (by decide +kernel) beq_eqns_ok)
    (div_facts.mono (xorOp.liftOp (o' := divOp) xorPins_ok rfl (by decide +kernel)))
    (mod_facts.mono (xorOp.liftOp (o' := modOp) xorPins_ok rfl (by decide +kernel)))

theorem xor_step {kp : Soulgem.Spec.KProfile}
    {env : VEnv} {U : Nat} {Γ : List VExpr} (hG : Core.coreEnvOf [.eq] ≤ env)
    (hB : PinCore xorConsts xorDefs env) (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.xor a b).lhsB (NatStep.xor a b).rhsB (NatStep.xor a b).ty :=
  xorOp.step xor_facts hG hB hN a b

end Soulgem.SpecK.NatOps.Op
