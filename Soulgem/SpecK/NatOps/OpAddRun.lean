module

public import Soulgem.SpecK.NatOps.OpAdd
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
theorem add_eqns_ok : Op.EqnsOk addConsts addDefs Op.addEqns := by replay_eqns

/-- N3 at `Nat.add` from closure(`Nat.add`)'s pins and the `Nat` block only (KN r6). -/
theorem add_step {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore addConsts addDefs env)
    (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.add a b).lhsB (NatStep.add a b).rhsB (NatStep.add a b).ty :=
  Op.add_step_of add_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
