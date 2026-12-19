/- GENERATED do not edit. -/
module

public import Soulgem.SpecK.NatOps.OpAddLinks0
public import Soulgem.SpecK.NatOps.OpAddLinks1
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

theorem add_lc_0 : Op.linkCount addDefs Op.addEqns 0 = 28 := by decide +kernel

theorem add_eqn_ok_0 : Op.eqnOk addConsts addDefs Op.addEqns 0 = true :=
  Op.eqnOk_of_links (by decide) add_lc_0 fun k hk => match k, hk with
    | 0, _ => add_l_0_0
    | 1, _ => add_l_0_1
    | 2, _ => add_l_0_2
    | 3, _ => add_l_0_3
    | 4, _ => add_l_0_4
    | 5, _ => add_l_0_5
    | 6, _ => add_l_0_6
    | 7, _ => add_l_0_7
    | 8, _ => add_l_0_8
    | 9, _ => add_l_0_9
    | 10, _ => add_l_0_10
    | 11, _ => add_l_0_11
    | 12, _ => add_l_0_12
    | 13, _ => add_l_0_13
    | 14, _ => add_l_0_14
    | 15, _ => add_l_0_15
    | 16, _ => add_l_0_16
    | 17, _ => add_l_0_17
    | 18, _ => add_l_0_18
    | 19, _ => add_l_0_19
    | 20, _ => add_l_0_20
    | 21, _ => add_l_0_21
    | 22, _ => add_l_0_22
    | 23, _ => add_l_0_23
    | 24, _ => add_l_0_24
    | 25, _ => add_l_0_25
    | 26, _ => add_l_0_26
    | 27, _ => add_l_0_27
    | _ + 28, h => absurd h (by omega)

theorem add_lc_1 : Op.linkCount addDefs Op.addEqns 1 = 33 := by decide +kernel

theorem add_eqn_ok_1 : Op.eqnOk addConsts addDefs Op.addEqns 1 = true :=
  Op.eqnOk_of_links (by decide) add_lc_1 fun k hk => match k, hk with
    | 0, _ => add_l_1_0
    | 1, _ => add_l_1_1
    | 2, _ => add_l_1_2
    | 3, _ => add_l_1_3
    | 4, _ => add_l_1_4
    | 5, _ => add_l_1_5
    | 6, _ => add_l_1_6
    | 7, _ => add_l_1_7
    | 8, _ => add_l_1_8
    | 9, _ => add_l_1_9
    | 10, _ => add_l_1_10
    | 11, _ => add_l_1_11
    | 12, _ => add_l_1_12
    | 13, _ => add_l_1_13
    | 14, _ => add_l_1_14
    | 15, _ => add_l_1_15
    | 16, _ => add_l_1_16
    | 17, _ => add_l_1_17
    | 18, _ => add_l_1_18
    | 19, _ => add_l_1_19
    | 20, _ => add_l_1_20
    | 21, _ => add_l_1_21
    | 22, _ => add_l_1_22
    | 23, _ => add_l_1_23
    | 24, _ => add_l_1_24
    | 25, _ => add_l_1_25
    | 26, _ => add_l_1_26
    | 27, _ => add_l_1_27
    | 28, _ => add_l_1_28
    | 29, _ => add_l_1_29
    | 30, _ => add_l_1_30
    | 31, _ => add_l_1_31
    | 32, _ => add_l_1_32
    | _ + 33, h => absurd h (by omega)

theorem add_eqns_ok : ∀ i, i < 2 → Op.eqnOk addConsts addDefs Op.addEqns i = true
  | 0, _ => add_eqn_ok_0
  | 1, _ => add_eqn_ok_1
  | _ + 2, h => absurd h (by omega)

/-- Control: another operation's pins (ble) do not hold this equation's link (0, 0): the check
fails where the pins lack what the certificate cites. -/
theorem add_ctl : Op.linkAt bleConsts bleDefs Op.addEqns 0 0 = false := by decide +kernel

/-- N3 at `Nat.add` from closure(`Nat.add`)'s pins and the `Nat` block only. -/
theorem add_step {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore addConsts addDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.add a b).lhsB (NatStep.add a b).rhsB (NatStep.add a b).ty :=
  Op.add_step_of add_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
