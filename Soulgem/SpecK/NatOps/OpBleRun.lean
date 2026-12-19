/- GENERATED do not edit. -/
module

public import Soulgem.SpecK.NatOps.OpBleLinks0
public import Soulgem.SpecK.NatOps.OpBleLinks1
public import Soulgem.SpecK.NatOps.OpBleLinks2
public import Soulgem.SpecK.NatOps.OpAdd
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

theorem ble_lc_0 : Op.linkCount bleDefs Op.bleEqns 0 = 29 := by decide +kernel

theorem ble_eqn_ok_0 : Op.eqnOk bleConsts bleDefs Op.bleEqns 0 = true :=
  Op.eqnOk_of_links (by decide) ble_lc_0 fun k hk => match k, hk with
    | 0, _ => ble_l_0_0
    | 1, _ => ble_l_0_1
    | 2, _ => ble_l_0_2
    | 3, _ => ble_l_0_3
    | 4, _ => ble_l_0_4
    | 5, _ => ble_l_0_5
    | 6, _ => ble_l_0_6
    | 7, _ => ble_l_0_7
    | 8, _ => ble_l_0_8
    | 9, _ => ble_l_0_9
    | 10, _ => ble_l_0_10
    | 11, _ => ble_l_0_11
    | 12, _ => ble_l_0_12
    | 13, _ => ble_l_0_13
    | 14, _ => ble_l_0_14
    | 15, _ => ble_l_0_15
    | 16, _ => ble_l_0_16
    | 17, _ => ble_l_0_17
    | 18, _ => ble_l_0_18
    | 19, _ => ble_l_0_19
    | 20, _ => ble_l_0_20
    | 21, _ => ble_l_0_21
    | 22, _ => ble_l_0_22
    | 23, _ => ble_l_0_23
    | 24, _ => ble_l_0_24
    | 25, _ => ble_l_0_25
    | 26, _ => ble_l_0_26
    | 27, _ => ble_l_0_27
    | 28, _ => ble_l_0_28
    | _ + 29, h => absurd h (by omega)

theorem ble_lc_1 : Op.linkCount bleDefs Op.bleEqns 1 = 38 := by decide +kernel

theorem ble_eqn_ok_1 : Op.eqnOk bleConsts bleDefs Op.bleEqns 1 = true :=
  Op.eqnOk_of_links (by decide) ble_lc_1 fun k hk => match k, hk with
    | 0, _ => ble_l_1_0
    | 1, _ => ble_l_1_1
    | 2, _ => ble_l_1_2
    | 3, _ => ble_l_1_3
    | 4, _ => ble_l_1_4
    | 5, _ => ble_l_1_5
    | 6, _ => ble_l_1_6
    | 7, _ => ble_l_1_7
    | 8, _ => ble_l_1_8
    | 9, _ => ble_l_1_9
    | 10, _ => ble_l_1_10
    | 11, _ => ble_l_1_11
    | 12, _ => ble_l_1_12
    | 13, _ => ble_l_1_13
    | 14, _ => ble_l_1_14
    | 15, _ => ble_l_1_15
    | 16, _ => ble_l_1_16
    | 17, _ => ble_l_1_17
    | 18, _ => ble_l_1_18
    | 19, _ => ble_l_1_19
    | 20, _ => ble_l_1_20
    | 21, _ => ble_l_1_21
    | 22, _ => ble_l_1_22
    | 23, _ => ble_l_1_23
    | 24, _ => ble_l_1_24
    | 25, _ => ble_l_1_25
    | 26, _ => ble_l_1_26
    | 27, _ => ble_l_1_27
    | 28, _ => ble_l_1_28
    | 29, _ => ble_l_1_29
    | 30, _ => ble_l_1_30
    | 31, _ => ble_l_1_31
    | 32, _ => ble_l_1_32
    | 33, _ => ble_l_1_33
    | 34, _ => ble_l_1_34
    | 35, _ => ble_l_1_35
    | 36, _ => ble_l_1_36
    | 37, _ => ble_l_1_37
    | _ + 38, h => absurd h (by omega)

theorem ble_lc_2 : Op.linkCount bleDefs Op.bleEqns 2 = 50 := by decide +kernel

theorem ble_eqn_ok_2 : Op.eqnOk bleConsts bleDefs Op.bleEqns 2 = true :=
  Op.eqnOk_of_links (by decide) ble_lc_2 fun k hk => match k, hk with
    | 0, _ => ble_l_2_0
    | 1, _ => ble_l_2_1
    | 2, _ => ble_l_2_2
    | 3, _ => ble_l_2_3
    | 4, _ => ble_l_2_4
    | 5, _ => ble_l_2_5
    | 6, _ => ble_l_2_6
    | 7, _ => ble_l_2_7
    | 8, _ => ble_l_2_8
    | 9, _ => ble_l_2_9
    | 10, _ => ble_l_2_10
    | 11, _ => ble_l_2_11
    | 12, _ => ble_l_2_12
    | 13, _ => ble_l_2_13
    | 14, _ => ble_l_2_14
    | 15, _ => ble_l_2_15
    | 16, _ => ble_l_2_16
    | 17, _ => ble_l_2_17
    | 18, _ => ble_l_2_18
    | 19, _ => ble_l_2_19
    | 20, _ => ble_l_2_20
    | 21, _ => ble_l_2_21
    | 22, _ => ble_l_2_22
    | 23, _ => ble_l_2_23
    | 24, _ => ble_l_2_24
    | 25, _ => ble_l_2_25
    | 26, _ => ble_l_2_26
    | 27, _ => ble_l_2_27
    | 28, _ => ble_l_2_28
    | 29, _ => ble_l_2_29
    | 30, _ => ble_l_2_30
    | 31, _ => ble_l_2_31
    | 32, _ => ble_l_2_32
    | 33, _ => ble_l_2_33
    | 34, _ => ble_l_2_34
    | 35, _ => ble_l_2_35
    | 36, _ => ble_l_2_36
    | 37, _ => ble_l_2_37
    | 38, _ => ble_l_2_38
    | 39, _ => ble_l_2_39
    | 40, _ => ble_l_2_40
    | 41, _ => ble_l_2_41
    | 42, _ => ble_l_2_42
    | 43, _ => ble_l_2_43
    | 44, _ => ble_l_2_44
    | 45, _ => ble_l_2_45
    | 46, _ => ble_l_2_46
    | 47, _ => ble_l_2_47
    | 48, _ => ble_l_2_48
    | 49, _ => ble_l_2_49
    | _ + 50, h => absurd h (by omega)

theorem ble_eqns_ok : ∀ i, i < 3 → Op.eqnOk bleConsts bleDefs Op.bleEqns i = true
  | 0, _ => ble_eqn_ok_0
  | 1, _ => ble_eqn_ok_1
  | 2, _ => ble_eqn_ok_2
  | _ + 3, h => absurd h (by omega)

/-- Control: another operation's pins (add) do not hold this equation's link (0, 0): the check
fails where the pins lack what the certificate cites. -/
theorem ble_ctl : Op.linkAt addConsts addDefs Op.bleEqns 0 0 = false := by decide +kernel

/-- The native step at `Nat.ble` holds from closure(`Nat.ble`)'s pins and the `Nat` block only. -/
theorem ble_step {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore bleConsts bleDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.ble a b).lhsB (NatStep.ble a b).rhsB (NatStep.ble a b).ty :=
  Op.ble_step_of ble_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
