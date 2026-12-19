/- GENERATED do not edit. -/
module

public import Soulgem.SpecK.NatOps.OpBeqLinks0
public import Soulgem.SpecK.NatOps.OpBeqLinks1
public import Soulgem.SpecK.NatOps.OpBeqLinks2
public import Soulgem.SpecK.NatOps.OpBeqLinks3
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

theorem beq_lc_0 : Op.linkCount beqDefs Op.beqEqns 0 = 36 := by decide +kernel

theorem beq_eqn_ok_0 : Op.eqnOk beqConsts beqDefs Op.beqEqns 0 = true :=
  Op.eqnOk_of_links (by decide) beq_lc_0 fun k hk => match k, hk with
    | 0, _ => beq_l_0_0
    | 1, _ => beq_l_0_1
    | 2, _ => beq_l_0_2
    | 3, _ => beq_l_0_3
    | 4, _ => beq_l_0_4
    | 5, _ => beq_l_0_5
    | 6, _ => beq_l_0_6
    | 7, _ => beq_l_0_7
    | 8, _ => beq_l_0_8
    | 9, _ => beq_l_0_9
    | 10, _ => beq_l_0_10
    | 11, _ => beq_l_0_11
    | 12, _ => beq_l_0_12
    | 13, _ => beq_l_0_13
    | 14, _ => beq_l_0_14
    | 15, _ => beq_l_0_15
    | 16, _ => beq_l_0_16
    | 17, _ => beq_l_0_17
    | 18, _ => beq_l_0_18
    | 19, _ => beq_l_0_19
    | 20, _ => beq_l_0_20
    | 21, _ => beq_l_0_21
    | 22, _ => beq_l_0_22
    | 23, _ => beq_l_0_23
    | 24, _ => beq_l_0_24
    | 25, _ => beq_l_0_25
    | 26, _ => beq_l_0_26
    | 27, _ => beq_l_0_27
    | 28, _ => beq_l_0_28
    | 29, _ => beq_l_0_29
    | 30, _ => beq_l_0_30
    | 31, _ => beq_l_0_31
    | 32, _ => beq_l_0_32
    | 33, _ => beq_l_0_33
    | 34, _ => beq_l_0_34
    | 35, _ => beq_l_0_35
    | _ + 36, h => absurd h (by omega)

theorem beq_lc_1 : Op.linkCount beqDefs Op.beqEqns 1 = 39 := by decide +kernel

theorem beq_eqn_ok_1 : Op.eqnOk beqConsts beqDefs Op.beqEqns 1 = true :=
  Op.eqnOk_of_links (by decide) beq_lc_1 fun k hk => match k, hk with
    | 0, _ => beq_l_1_0
    | 1, _ => beq_l_1_1
    | 2, _ => beq_l_1_2
    | 3, _ => beq_l_1_3
    | 4, _ => beq_l_1_4
    | 5, _ => beq_l_1_5
    | 6, _ => beq_l_1_6
    | 7, _ => beq_l_1_7
    | 8, _ => beq_l_1_8
    | 9, _ => beq_l_1_9
    | 10, _ => beq_l_1_10
    | 11, _ => beq_l_1_11
    | 12, _ => beq_l_1_12
    | 13, _ => beq_l_1_13
    | 14, _ => beq_l_1_14
    | 15, _ => beq_l_1_15
    | 16, _ => beq_l_1_16
    | 17, _ => beq_l_1_17
    | 18, _ => beq_l_1_18
    | 19, _ => beq_l_1_19
    | 20, _ => beq_l_1_20
    | 21, _ => beq_l_1_21
    | 22, _ => beq_l_1_22
    | 23, _ => beq_l_1_23
    | 24, _ => beq_l_1_24
    | 25, _ => beq_l_1_25
    | 26, _ => beq_l_1_26
    | 27, _ => beq_l_1_27
    | 28, _ => beq_l_1_28
    | 29, _ => beq_l_1_29
    | 30, _ => beq_l_1_30
    | 31, _ => beq_l_1_31
    | 32, _ => beq_l_1_32
    | 33, _ => beq_l_1_33
    | 34, _ => beq_l_1_34
    | 35, _ => beq_l_1_35
    | 36, _ => beq_l_1_36
    | 37, _ => beq_l_1_37
    | 38, _ => beq_l_1_38
    | _ + 39, h => absurd h (by omega)

theorem beq_lc_2 : Op.linkCount beqDefs Op.beqEqns 2 = 39 := by decide +kernel

theorem beq_eqn_ok_2 : Op.eqnOk beqConsts beqDefs Op.beqEqns 2 = true :=
  Op.eqnOk_of_links (by decide) beq_lc_2 fun k hk => match k, hk with
    | 0, _ => beq_l_2_0
    | 1, _ => beq_l_2_1
    | 2, _ => beq_l_2_2
    | 3, _ => beq_l_2_3
    | 4, _ => beq_l_2_4
    | 5, _ => beq_l_2_5
    | 6, _ => beq_l_2_6
    | 7, _ => beq_l_2_7
    | 8, _ => beq_l_2_8
    | 9, _ => beq_l_2_9
    | 10, _ => beq_l_2_10
    | 11, _ => beq_l_2_11
    | 12, _ => beq_l_2_12
    | 13, _ => beq_l_2_13
    | 14, _ => beq_l_2_14
    | 15, _ => beq_l_2_15
    | 16, _ => beq_l_2_16
    | 17, _ => beq_l_2_17
    | 18, _ => beq_l_2_18
    | 19, _ => beq_l_2_19
    | 20, _ => beq_l_2_20
    | 21, _ => beq_l_2_21
    | 22, _ => beq_l_2_22
    | 23, _ => beq_l_2_23
    | 24, _ => beq_l_2_24
    | 25, _ => beq_l_2_25
    | 26, _ => beq_l_2_26
    | 27, _ => beq_l_2_27
    | 28, _ => beq_l_2_28
    | 29, _ => beq_l_2_29
    | 30, _ => beq_l_2_30
    | 31, _ => beq_l_2_31
    | 32, _ => beq_l_2_32
    | 33, _ => beq_l_2_33
    | 34, _ => beq_l_2_34
    | 35, _ => beq_l_2_35
    | 36, _ => beq_l_2_36
    | 37, _ => beq_l_2_37
    | 38, _ => beq_l_2_38
    | _ + 39, h => absurd h (by omega)

theorem beq_lc_3 : Op.linkCount beqDefs Op.beqEqns 3 = 51 := by decide +kernel

theorem beq_eqn_ok_3 : Op.eqnOk beqConsts beqDefs Op.beqEqns 3 = true :=
  Op.eqnOk_of_links (by decide) beq_lc_3 fun k hk => match k, hk with
    | 0, _ => beq_l_3_0
    | 1, _ => beq_l_3_1
    | 2, _ => beq_l_3_2
    | 3, _ => beq_l_3_3
    | 4, _ => beq_l_3_4
    | 5, _ => beq_l_3_5
    | 6, _ => beq_l_3_6
    | 7, _ => beq_l_3_7
    | 8, _ => beq_l_3_8
    | 9, _ => beq_l_3_9
    | 10, _ => beq_l_3_10
    | 11, _ => beq_l_3_11
    | 12, _ => beq_l_3_12
    | 13, _ => beq_l_3_13
    | 14, _ => beq_l_3_14
    | 15, _ => beq_l_3_15
    | 16, _ => beq_l_3_16
    | 17, _ => beq_l_3_17
    | 18, _ => beq_l_3_18
    | 19, _ => beq_l_3_19
    | 20, _ => beq_l_3_20
    | 21, _ => beq_l_3_21
    | 22, _ => beq_l_3_22
    | 23, _ => beq_l_3_23
    | 24, _ => beq_l_3_24
    | 25, _ => beq_l_3_25
    | 26, _ => beq_l_3_26
    | 27, _ => beq_l_3_27
    | 28, _ => beq_l_3_28
    | 29, _ => beq_l_3_29
    | 30, _ => beq_l_3_30
    | 31, _ => beq_l_3_31
    | 32, _ => beq_l_3_32
    | 33, _ => beq_l_3_33
    | 34, _ => beq_l_3_34
    | 35, _ => beq_l_3_35
    | 36, _ => beq_l_3_36
    | 37, _ => beq_l_3_37
    | 38, _ => beq_l_3_38
    | 39, _ => beq_l_3_39
    | 40, _ => beq_l_3_40
    | 41, _ => beq_l_3_41
    | 42, _ => beq_l_3_42
    | 43, _ => beq_l_3_43
    | 44, _ => beq_l_3_44
    | 45, _ => beq_l_3_45
    | 46, _ => beq_l_3_46
    | 47, _ => beq_l_3_47
    | 48, _ => beq_l_3_48
    | 49, _ => beq_l_3_49
    | 50, _ => beq_l_3_50
    | _ + 51, h => absurd h (by omega)

theorem beq_eqns_ok : ∀ i, i < 4 → Op.eqnOk beqConsts beqDefs Op.beqEqns i = true
  | 0, _ => beq_eqn_ok_0
  | 1, _ => beq_eqn_ok_1
  | 2, _ => beq_eqn_ok_2
  | 3, _ => beq_eqn_ok_3
  | _ + 4, h => absurd h (by omega)

/-- Control: another operation's pins (add) do not hold this equation's link (0, 0): the check
fails where the pins lack what the certificate cites. -/
theorem beq_ctl : Op.linkAt addConsts addDefs Op.beqEqns 0 0 = false := by decide +kernel

/-- At `Nat.beq` from closure(`Nat.beq`)'s pins and the `Nat` block only. -/
theorem beq_step {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore beqConsts beqDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.beq a b).lhsB (NatStep.beq a b).rhsB (NatStep.beq a b).ty :=
  Op.beq_step_of beq_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
