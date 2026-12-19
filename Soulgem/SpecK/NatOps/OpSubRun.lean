/- GENERATED do not edit. -/
module

public import Soulgem.SpecK.NatOps.OpSubLinks0
public import Soulgem.SpecK.NatOps.OpSubLinks1
public import Soulgem.SpecK.NatOps.OpSubLinks2
public import Soulgem.SpecK.NatOps.OpBle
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

theorem sub_lc_0 : Op.linkCount subDefs Op.subEqnsOp 0 = 31 := by decide +kernel

theorem sub_eqn_ok_0 : Op.eqnOk subConsts subDefs Op.subEqnsOp 0 = true :=
  Op.eqnOk_of_links (by decide) sub_lc_0 fun k hk => match k, hk with
    | 0, _ => sub_l_0_0
    | 1, _ => sub_l_0_1
    | 2, _ => sub_l_0_2
    | 3, _ => sub_l_0_3
    | 4, _ => sub_l_0_4
    | 5, _ => sub_l_0_5
    | 6, _ => sub_l_0_6
    | 7, _ => sub_l_0_7
    | 8, _ => sub_l_0_8
    | 9, _ => sub_l_0_9
    | 10, _ => sub_l_0_10
    | 11, _ => sub_l_0_11
    | 12, _ => sub_l_0_12
    | 13, _ => sub_l_0_13
    | 14, _ => sub_l_0_14
    | 15, _ => sub_l_0_15
    | 16, _ => sub_l_0_16
    | 17, _ => sub_l_0_17
    | 18, _ => sub_l_0_18
    | 19, _ => sub_l_0_19
    | 20, _ => sub_l_0_20
    | 21, _ => sub_l_0_21
    | 22, _ => sub_l_0_22
    | 23, _ => sub_l_0_23
    | 24, _ => sub_l_0_24
    | 25, _ => sub_l_0_25
    | 26, _ => sub_l_0_26
    | 27, _ => sub_l_0_27
    | 28, _ => sub_l_0_28
    | 29, _ => sub_l_0_29
    | 30, _ => sub_l_0_30
    | _ + 31, h => absurd h (by omega)

theorem sub_lc_1 : Op.linkCount subDefs Op.subEqnsOp 1 = 22 := by decide +kernel

theorem sub_eqn_ok_1 : Op.eqnOk subConsts subDefs Op.subEqnsOp 1 = true :=
  Op.eqnOk_of_links (by decide) sub_lc_1 fun k hk => match k, hk with
    | 0, _ => sub_l_1_0
    | 1, _ => sub_l_1_1
    | 2, _ => sub_l_1_2
    | 3, _ => sub_l_1_3
    | 4, _ => sub_l_1_4
    | 5, _ => sub_l_1_5
    | 6, _ => sub_l_1_6
    | 7, _ => sub_l_1_7
    | 8, _ => sub_l_1_8
    | 9, _ => sub_l_1_9
    | 10, _ => sub_l_1_10
    | 11, _ => sub_l_1_11
    | 12, _ => sub_l_1_12
    | 13, _ => sub_l_1_13
    | 14, _ => sub_l_1_14
    | 15, _ => sub_l_1_15
    | 16, _ => sub_l_1_16
    | 17, _ => sub_l_1_17
    | 18, _ => sub_l_1_18
    | 19, _ => sub_l_1_19
    | 20, _ => sub_l_1_20
    | 21, _ => sub_l_1_21
    | _ + 22, h => absurd h (by omega)

theorem sub_lc_2 : Op.linkCount subDefs Op.subEqnsOp 2 = 28 := by decide +kernel

theorem sub_eqn_ok_2 : Op.eqnOk subConsts subDefs Op.subEqnsOp 2 = true :=
  Op.eqnOk_of_links (by decide) sub_lc_2 fun k hk => match k, hk with
    | 0, _ => sub_l_2_0
    | 1, _ => sub_l_2_1
    | 2, _ => sub_l_2_2
    | 3, _ => sub_l_2_3
    | 4, _ => sub_l_2_4
    | 5, _ => sub_l_2_5
    | 6, _ => sub_l_2_6
    | 7, _ => sub_l_2_7
    | 8, _ => sub_l_2_8
    | 9, _ => sub_l_2_9
    | 10, _ => sub_l_2_10
    | 11, _ => sub_l_2_11
    | 12, _ => sub_l_2_12
    | 13, _ => sub_l_2_13
    | 14, _ => sub_l_2_14
    | 15, _ => sub_l_2_15
    | 16, _ => sub_l_2_16
    | 17, _ => sub_l_2_17
    | 18, _ => sub_l_2_18
    | 19, _ => sub_l_2_19
    | 20, _ => sub_l_2_20
    | 21, _ => sub_l_2_21
    | 22, _ => sub_l_2_22
    | 23, _ => sub_l_2_23
    | 24, _ => sub_l_2_24
    | 25, _ => sub_l_2_25
    | 26, _ => sub_l_2_26
    | 27, _ => sub_l_2_27
    | _ + 28, h => absurd h (by omega)

theorem sub_lc_3 : Op.linkCount subDefs Op.subEqnsOp 3 = 33 := by decide +kernel

theorem sub_eqn_ok_3 : Op.eqnOk subConsts subDefs Op.subEqnsOp 3 = true :=
  Op.eqnOk_of_links (by decide) sub_lc_3 fun k hk => match k, hk with
    | 0, _ => sub_l_3_0
    | 1, _ => sub_l_3_1
    | 2, _ => sub_l_3_2
    | 3, _ => sub_l_3_3
    | 4, _ => sub_l_3_4
    | 5, _ => sub_l_3_5
    | 6, _ => sub_l_3_6
    | 7, _ => sub_l_3_7
    | 8, _ => sub_l_3_8
    | 9, _ => sub_l_3_9
    | 10, _ => sub_l_3_10
    | 11, _ => sub_l_3_11
    | 12, _ => sub_l_3_12
    | 13, _ => sub_l_3_13
    | 14, _ => sub_l_3_14
    | 15, _ => sub_l_3_15
    | 16, _ => sub_l_3_16
    | 17, _ => sub_l_3_17
    | 18, _ => sub_l_3_18
    | 19, _ => sub_l_3_19
    | 20, _ => sub_l_3_20
    | 21, _ => sub_l_3_21
    | 22, _ => sub_l_3_22
    | 23, _ => sub_l_3_23
    | 24, _ => sub_l_3_24
    | 25, _ => sub_l_3_25
    | 26, _ => sub_l_3_26
    | 27, _ => sub_l_3_27
    | 28, _ => sub_l_3_28
    | 29, _ => sub_l_3_29
    | 30, _ => sub_l_3_30
    | 31, _ => sub_l_3_31
    | 32, _ => sub_l_3_32
    | _ + 33, h => absurd h (by omega)

theorem sub_eqns_ok : ∀ i, i < 4 → Op.eqnOk subConsts subDefs Op.subEqnsOp i = true
  | 0, _ => sub_eqn_ok_0
  | 1, _ => sub_eqn_ok_1
  | 2, _ => sub_eqn_ok_2
  | 3, _ => sub_eqn_ok_3
  | _ + 4, h => absurd h (by omega)

/-- Control: another operation's pins (ble) do not hold this equation's link (0, 0): the check
fails where the pins lack what the certificate cites. -/
theorem sub_ctl : Op.linkAt bleConsts bleDefs Op.subEqnsOp 0 0 = false := by decide +kernel

/-- N3 at `Nat.sub` from closure(`Nat.sub`)'s pins and the `Nat` block only. -/
theorem sub_step {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore subConsts subDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.sub a b).lhsB (NatStep.sub a b).rhsB (NatStep.sub a b).ty :=
  Op.sub_step_of sub_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
