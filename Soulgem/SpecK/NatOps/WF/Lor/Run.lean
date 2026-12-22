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

theorem lorPins_ok : wfPinsB lorOp.groups lorOp.consts = true := by decide +kernel

theorem lorEnv_closed : Closed lorEnv :=
  lorOp.closed (show Core.Closed [.eq] by unfold Core.Closed; decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem lorRows_hold : RowsOk lorOp.env lorOp.rows := by replay_rows lorOp

theorem lor_facts : LorFacts lorEnv :=
  lorFacts_of lorEnv_closed lorRows_hold
    (bitsAllRows_ok.mono (lorOp.liftOp (o' := bitsOp) lorPins_ok rfl (by decide +kernel)))
    (lorOp.addFacts lorPins_ok (by decide +kernel) add_eqns_ok)
    (lorOp.beqFacts lorPins_ok (by decide +kernel) beq_eqns_ok)
    (div_facts.mono (lorOp.liftOp (o' := divOp) lorPins_ok rfl (by decide +kernel)))
    (mod_facts.mono (lorOp.liftOp (o' := modOp) lorPins_ok rfl (by decide +kernel)))

theorem lor_step {kp : Soulgem.Spec.KProfile}
    {env : VEnv} {U : Nat} {Γ : List VExpr} (hG : Core.coreEnvOf [.eq] ≤ env)
    (hB : PinCore lorConsts lorDefs env) (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.lor a b).lhsB (NatStep.lor a b).rhsB (NatStep.lor a b).ty :=
  lorOp.step lor_facts hG hB hN a b

end Soulgem.SpecK.NatOps.Op
