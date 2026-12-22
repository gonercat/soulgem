module

public import Soulgem.SpecK.NatOps.OpShl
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
theorem shl_eqns_ok : Op.EqnsOk shlConsts shlDefs Op.shlEqns := by replay_eqns

/-- N3 at `Nat.shiftLeft` from closure(`Nat.shiftLeft`)'s pins and the `Nat` block only (KN r6). -/
theorem shl_step {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore shlConsts shlDefs env)
    (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.shl a b).lhsB (NatStep.shl a b).rhsB (NatStep.shl a b).ty :=
  Op.shl_step_of add_eqns_ok mul_eqns_ok shl_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
