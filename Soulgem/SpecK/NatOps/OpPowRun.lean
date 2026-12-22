module

public import Soulgem.SpecK.NatOps.OpPow
public import Soulgem.SpecK.NatOps.Replay
public import Soulgem.SpecK.NatOps.OpAddRun
public import Soulgem.SpecK.NatOps.OpMulRun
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
theorem pow_eqns_ok : Op.EqnsOk powConsts powDefs Op.powEqns := by replay_eqns

/-- N3 at `Nat.pow` from closure(`Nat.pow`)'s pins and the `Nat` block only (KN r6). -/
theorem pow_step {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore powConsts powDefs env)
    (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.pow a b).lhsB (NatStep.pow a b).rhsB (NatStep.pow a b).ty :=
  Op.pow_step_of add_eqns_ok mul_eqns_ok pow_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
