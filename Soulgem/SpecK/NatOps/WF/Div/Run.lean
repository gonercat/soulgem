/- `Nat.div`'s rows: proved by replay (`replay_rows`, Replay.lean). -/
import Soulgem.SpecK.NatOps.Replay
import Soulgem.SpecK.NatOps.OpDiv
import Soulgem.SpecK.NatOps.WFStep
import Soulgem.SpecK.NatOps.OpAddRun
import Soulgem.SpecK.NatOps.OpBleRun
import Soulgem.SpecK.NatOps.OpSubRun
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean
set_option maxRecDepth 100000

theorem divPins_ok : wfPinsB divOp.groups divOp.consts = true := by decide +kernel

theorem divEnv_closed : Closed divEnv :=
  divOp.closed (show Core.Closed [.eq] by unfold Core.Closed; decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem divRows_hold : RowsOk divOp.env divOp.rows := by replay_rows divOp

theorem div_facts : DivFacts divEnv :=
  divFacts_of divEnv_closed divRows_hold
    (divOp.addFacts divPins_ok (by decide +kernel) add_eqns_ok)
    (divOp.bleFacts divPins_ok (by decide +kernel) ble_eqns_ok)
    (divOp.subFacts divPins_ok (by decide +kernel) sub_eqns_ok)

/-- At `Nat.div`, from `[.eq]`, closure(`Nat.div`)'s pins and the `Nat` block only. -/
theorem div_step {env : VEnv} {U : Nat} {Γ : List VExpr} (hG : Core.coreEnvOf [.eq] ≤ env)
    (hB : PinCore divConsts divDefs env) (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.div a b).lhsB (NatStep.div a b).rhsB (NatStep.div a b).ty :=
  divOp.step div_facts hG hB hN a b

end Soulgem.SpecK.NatOps.Op
