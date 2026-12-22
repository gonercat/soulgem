module

public import Soulgem.SpecK.NatOps.OpMul
public import Soulgem.SpecK.NatOps.Replay
public import Soulgem.SpecK.NatOps.OpAddRun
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
theorem mul_eqns_ok : Op.EqnsOk mulConsts mulDefs Op.mulEqns := by replay_eqns

/-- N3 at `Nat.mul` from closure(`Nat.mul`)'s pins and the `Nat` block only (KN r6). -/
theorem mul_step {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore mulConsts mulDefs env)
    (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.mul a b).lhsB (NatStep.mul a b).rhsB (NatStep.mul a b).ty :=
  Op.mul_step_of add_eqns_ok mul_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
