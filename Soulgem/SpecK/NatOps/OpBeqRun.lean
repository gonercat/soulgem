module

public import Soulgem.SpecK.NatOps.OpBeq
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
theorem beq_eqns_ok : Op.EqnsOk beqConsts beqDefs Op.beqEqns := by replay_eqns

/-- N3 at `Nat.beq` from closure(`Nat.beq`)'s pins and the `Nat` block only (KN r6). -/
theorem beq_step {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore beqConsts beqDefs env)
    (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.beq a b).lhsB (NatStep.beq a b).rhsB (NatStep.beq a b).ty :=
  Op.beq_step_of beq_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
