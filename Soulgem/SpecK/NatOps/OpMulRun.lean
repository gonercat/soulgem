/- GENERATED do not edit. -/
module

public import Soulgem.SpecK.NatOps.OpMulLinks0
public import Soulgem.SpecK.NatOps.OpMulLinks1
public import Soulgem.SpecK.NatOps.OpAdd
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

theorem mul_lc_0 : Op.linkCount mulDefs Op.mulEqns 0 = 41 := by decide +kernel

theorem mul_eqn_ok_0 : Op.eqnOk mulConsts mulDefs Op.mulEqns 0 = true :=
  Op.eqnOk_of_links (by decide) mul_lc_0 fun k hk => match k, hk with
    | 0, _ => mul_l_0_0
    | 1, _ => mul_l_0_1
    | 2, _ => mul_l_0_2
    | 3, _ => mul_l_0_3
    | 4, _ => mul_l_0_4
    | 5, _ => mul_l_0_5
    | 6, _ => mul_l_0_6
    | 7, _ => mul_l_0_7
    | 8, _ => mul_l_0_8
    | 9, _ => mul_l_0_9
    | 10, _ => mul_l_0_10
    | 11, _ => mul_l_0_11
    | 12, _ => mul_l_0_12
    | 13, _ => mul_l_0_13
    | 14, _ => mul_l_0_14
    | 15, _ => mul_l_0_15
    | 16, _ => mul_l_0_16
    | 17, _ => mul_l_0_17
    | 18, _ => mul_l_0_18
    | 19, _ => mul_l_0_19
    | 20, _ => mul_l_0_20
    | 21, _ => mul_l_0_21
    | 22, _ => mul_l_0_22
    | 23, _ => mul_l_0_23
    | 24, _ => mul_l_0_24
    | 25, _ => mul_l_0_25
    | 26, _ => mul_l_0_26
    | 27, _ => mul_l_0_27
    | 28, _ => mul_l_0_28
    | 29, _ => mul_l_0_29
    | 30, _ => mul_l_0_30
    | 31, _ => mul_l_0_31
    | 32, _ => mul_l_0_32
    | 33, _ => mul_l_0_33
    | 34, _ => mul_l_0_34
    | 35, _ => mul_l_0_35
    | 36, _ => mul_l_0_36
    | 37, _ => mul_l_0_37
    | 38, _ => mul_l_0_38
    | 39, _ => mul_l_0_39
    | 40, _ => mul_l_0_40
    | _ + 41, h => absurd h (by omega)

theorem mul_lc_1 : Op.linkCount mulDefs Op.mulEqns 1 = 33 := by decide +kernel

theorem mul_eqn_ok_1 : Op.eqnOk mulConsts mulDefs Op.mulEqns 1 = true :=
  Op.eqnOk_of_links (by decide) mul_lc_1 fun k hk => match k, hk with
    | 0, _ => mul_l_1_0
    | 1, _ => mul_l_1_1
    | 2, _ => mul_l_1_2
    | 3, _ => mul_l_1_3
    | 4, _ => mul_l_1_4
    | 5, _ => mul_l_1_5
    | 6, _ => mul_l_1_6
    | 7, _ => mul_l_1_7
    | 8, _ => mul_l_1_8
    | 9, _ => mul_l_1_9
    | 10, _ => mul_l_1_10
    | 11, _ => mul_l_1_11
    | 12, _ => mul_l_1_12
    | 13, _ => mul_l_1_13
    | 14, _ => mul_l_1_14
    | 15, _ => mul_l_1_15
    | 16, _ => mul_l_1_16
    | 17, _ => mul_l_1_17
    | 18, _ => mul_l_1_18
    | 19, _ => mul_l_1_19
    | 20, _ => mul_l_1_20
    | 21, _ => mul_l_1_21
    | 22, _ => mul_l_1_22
    | 23, _ => mul_l_1_23
    | 24, _ => mul_l_1_24
    | 25, _ => mul_l_1_25
    | 26, _ => mul_l_1_26
    | 27, _ => mul_l_1_27
    | 28, _ => mul_l_1_28
    | 29, _ => mul_l_1_29
    | 30, _ => mul_l_1_30
    | 31, _ => mul_l_1_31
    | 32, _ => mul_l_1_32
    | _ + 33, h => absurd h (by omega)

theorem mul_eqns_ok : ∀ i, i < 2 → Op.eqnOk mulConsts mulDefs Op.mulEqns i = true
  | 0, _ => mul_eqn_ok_0
  | 1, _ => mul_eqn_ok_1
  | _ + 2, h => absurd h (by omega)

/-- Control: another operation's pins (add) do not hold this equation's link (0, 0): the check
fails where the pins lack what the certificate cites. -/
theorem mul_ctl : Op.linkAt addConsts addDefs Op.mulEqns 0 0 = false := by decide +kernel

/-- N3 at `Nat.mul` from closure(`Nat.mul`)'s pins and the `Nat` block only. -/
theorem mul_step {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore mulConsts mulDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.mul a b).lhsB (NatStep.mul a b).rhsB (NatStep.mul a b).ty :=
  Op.mul_step_of add_eqns_ok mul_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
