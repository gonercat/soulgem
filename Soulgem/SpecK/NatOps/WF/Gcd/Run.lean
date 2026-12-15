/- `Nat.gcd`'s rows: proved by replay (`replay_rows`, Replay.lean). -/
import Soulgem.SpecK.NatOps.Replay
import Soulgem.SpecK.NatOps.OpGcd
import Soulgem.SpecK.NatOps.WFStep
import Soulgem.SpecK.NatOps.OpAddRun
import Soulgem.SpecK.NatOps.OpBeqRun
import Soulgem.SpecK.NatOps.WF.Mod.Run
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean
set_option maxRecDepth 100000

theorem gcdPins_ok : wfPinsB gcdOp.groups gcdOp.consts = true := by decide +kernel

theorem gcdEnv_closed : Closed gcdEnv :=
  gcdOp.closed (show Core.Closed [.eq] by unfold Core.Closed; decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem gcdRows_hold : RowsOk gcdOp.env gcdOp.rows := by replay_rows gcdOp

theorem gcd_facts : GcdFacts gcdEnv :=
  gcdFacts_of gcdEnv_closed gcdRows_hold
    (gcdOp.addFacts gcdPins_ok (by decide +kernel) add_eqns_ok)
    (gcdOp.beqFacts gcdPins_ok (by decide +kernel) beq_eqns_ok)
    (mod_facts.mono (gcdOp.liftOp (o' := modOp) gcdPins_ok rfl (by decide +kernel)))

/-- The native step at `Nat.gcd` holds, from `[.eq]`, closure(`Nat.gcd`)'s pins and the `Nat` block
  only. -/
theorem gcd_step {env : VEnv} {U : Nat} {Γ : List VExpr} (hG : Core.coreEnvOf [.eq] ≤ env)
    (hB : PinCore gcdConsts gcdDefs env) (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.gcd a b).lhsB (NatStep.gcd a b).rhsB (NatStep.gcd a b).ty :=
  gcdOp.step gcd_facts hG hB hN a b

end Soulgem.SpecK.NatOps.Op
