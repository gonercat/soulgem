/- GENERATED do not edit. -/
module

public import Soulgem.SpecK.NatOps.OpPowLinks0
public import Soulgem.SpecK.NatOps.OpPowLinks1
public import Soulgem.SpecK.NatOps.OpPowLinks2
public import Soulgem.SpecK.NatOps.OpMul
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

theorem pow_lc_0 : Op.linkCount powDefs Op.powEqns 0 = 49 := by decide +kernel

theorem pow_eqn_ok_0 : Op.eqnOk powConsts powDefs Op.powEqns 0 = true :=
  Op.eqnOk_of_links (by decide) pow_lc_0 fun k hk => match k, hk with
    | 0, _ => pow_l_0_0
    | 1, _ => pow_l_0_1
    | 2, _ => pow_l_0_2
    | 3, _ => pow_l_0_3
    | 4, _ => pow_l_0_4
    | 5, _ => pow_l_0_5
    | 6, _ => pow_l_0_6
    | 7, _ => pow_l_0_7
    | 8, _ => pow_l_0_8
    | 9, _ => pow_l_0_9
    | 10, _ => pow_l_0_10
    | 11, _ => pow_l_0_11
    | 12, _ => pow_l_0_12
    | 13, _ => pow_l_0_13
    | 14, _ => pow_l_0_14
    | 15, _ => pow_l_0_15
    | 16, _ => pow_l_0_16
    | 17, _ => pow_l_0_17
    | 18, _ => pow_l_0_18
    | 19, _ => pow_l_0_19
    | 20, _ => pow_l_0_20
    | 21, _ => pow_l_0_21
    | 22, _ => pow_l_0_22
    | 23, _ => pow_l_0_23
    | 24, _ => pow_l_0_24
    | 25, _ => pow_l_0_25
    | 26, _ => pow_l_0_26
    | 27, _ => pow_l_0_27
    | 28, _ => pow_l_0_28
    | 29, _ => pow_l_0_29
    | 30, _ => pow_l_0_30
    | 31, _ => pow_l_0_31
    | 32, _ => pow_l_0_32
    | 33, _ => pow_l_0_33
    | 34, _ => pow_l_0_34
    | 35, _ => pow_l_0_35
    | 36, _ => pow_l_0_36
    | 37, _ => pow_l_0_37
    | 38, _ => pow_l_0_38
    | 39, _ => pow_l_0_39
    | 40, _ => pow_l_0_40
    | 41, _ => pow_l_0_41
    | 42, _ => pow_l_0_42
    | 43, _ => pow_l_0_43
    | 44, _ => pow_l_0_44
    | 45, _ => pow_l_0_45
    | 46, _ => pow_l_0_46
    | 47, _ => pow_l_0_47
    | 48, _ => pow_l_0_48
    | _ + 49, h => absurd h (by omega)

theorem pow_lc_1 : Op.linkCount powDefs Op.powEqns 1 = 40 := by decide +kernel

theorem pow_eqn_ok_1 : Op.eqnOk powConsts powDefs Op.powEqns 1 = true :=
  Op.eqnOk_of_links (by decide) pow_lc_1 fun k hk => match k, hk with
    | 0, _ => pow_l_1_0
    | 1, _ => pow_l_1_1
    | 2, _ => pow_l_1_2
    | 3, _ => pow_l_1_3
    | 4, _ => pow_l_1_4
    | 5, _ => pow_l_1_5
    | 6, _ => pow_l_1_6
    | 7, _ => pow_l_1_7
    | 8, _ => pow_l_1_8
    | 9, _ => pow_l_1_9
    | 10, _ => pow_l_1_10
    | 11, _ => pow_l_1_11
    | 12, _ => pow_l_1_12
    | 13, _ => pow_l_1_13
    | 14, _ => pow_l_1_14
    | 15, _ => pow_l_1_15
    | 16, _ => pow_l_1_16
    | 17, _ => pow_l_1_17
    | 18, _ => pow_l_1_18
    | 19, _ => pow_l_1_19
    | 20, _ => pow_l_1_20
    | 21, _ => pow_l_1_21
    | 22, _ => pow_l_1_22
    | 23, _ => pow_l_1_23
    | 24, _ => pow_l_1_24
    | 25, _ => pow_l_1_25
    | 26, _ => pow_l_1_26
    | 27, _ => pow_l_1_27
    | 28, _ => pow_l_1_28
    | 29, _ => pow_l_1_29
    | 30, _ => pow_l_1_30
    | 31, _ => pow_l_1_31
    | 32, _ => pow_l_1_32
    | 33, _ => pow_l_1_33
    | 34, _ => pow_l_1_34
    | 35, _ => pow_l_1_35
    | 36, _ => pow_l_1_36
    | 37, _ => pow_l_1_37
    | 38, _ => pow_l_1_38
    | 39, _ => pow_l_1_39
    | _ + 40, h => absurd h (by omega)

theorem pow_eqns_ok : ∀ i, i < 2 → Op.eqnOk powConsts powDefs Op.powEqns i = true
  | 0, _ => pow_eqn_ok_0
  | 1, _ => pow_eqn_ok_1
  | _ + 2, h => absurd h (by omega)

/-- Control: another operation's pins (mul) do not hold this equation's link (0, 0): the check
fails where the pins lack what the certificate cites. -/
theorem pow_ctl : Op.linkAt mulConsts mulDefs Op.powEqns 0 0 = false := by decide +kernel

/-- At `Nat.pow` from closure(`Nat.pow`)'s pins and the `Nat` block only. -/
theorem pow_step {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore powConsts powDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.pow a b).lhsB (NatStep.pow a b).rhsB (NatStep.pow a b).ty :=
  Op.pow_step_of add_eqns_ok mul_eqns_ok pow_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
