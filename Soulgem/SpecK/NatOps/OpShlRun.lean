/- GENERATED then sed (Op.linkAt etc -> Op.shl*, the fuel table); do not edit. -/
module

public import Soulgem.SpecK.NatOps.OpShlLinks0
public import Soulgem.SpecK.NatOps.OpShlLinks1
public import Soulgem.SpecK.NatOps.OpAdd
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

theorem shl_lc_0 : Op.shlLinkCount shlDefs Op.shlEqns 0 = 28 := by decide +kernel

theorem shl_eqn_ok_0 : Op.shlEqnOk shlConsts shlDefs Op.shlEqns 0 = true :=
  Op.shlEqnOk_of_links (by decide) shl_lc_0 fun k hk => match k, hk with
    | 0, _ => shl_l_0_0
    | 1, _ => shl_l_0_1
    | 2, _ => shl_l_0_2
    | 3, _ => shl_l_0_3
    | 4, _ => shl_l_0_4
    | 5, _ => shl_l_0_5
    | 6, _ => shl_l_0_6
    | 7, _ => shl_l_0_7
    | 8, _ => shl_l_0_8
    | 9, _ => shl_l_0_9
    | 10, _ => shl_l_0_10
    | 11, _ => shl_l_0_11
    | 12, _ => shl_l_0_12
    | 13, _ => shl_l_0_13
    | 14, _ => shl_l_0_14
    | 15, _ => shl_l_0_15
    | 16, _ => shl_l_0_16
    | 17, _ => shl_l_0_17
    | 18, _ => shl_l_0_18
    | 19, _ => shl_l_0_19
    | 20, _ => shl_l_0_20
    | 21, _ => shl_l_0_21
    | 22, _ => shl_l_0_22
    | 23, _ => shl_l_0_23
    | 24, _ => shl_l_0_24
    | 25, _ => shl_l_0_25
    | 26, _ => shl_l_0_26
    | 27, _ => shl_l_0_27
    | _ + 28, h => absurd h (by omega)

theorem shl_lc_1 : Op.shlLinkCount shlDefs Op.shlEqns 1 = 40 := by decide +kernel

theorem shl_eqn_ok_1 : Op.shlEqnOk shlConsts shlDefs Op.shlEqns 1 = true :=
  Op.shlEqnOk_of_links (by decide) shl_lc_1 fun k hk => match k, hk with
    | 0, _ => shl_l_1_0
    | 1, _ => shl_l_1_1
    | 2, _ => shl_l_1_2
    | 3, _ => shl_l_1_3
    | 4, _ => shl_l_1_4
    | 5, _ => shl_l_1_5
    | 6, _ => shl_l_1_6
    | 7, _ => shl_l_1_7
    | 8, _ => shl_l_1_8
    | 9, _ => shl_l_1_9
    | 10, _ => shl_l_1_10
    | 11, _ => shl_l_1_11
    | 12, _ => shl_l_1_12
    | 13, _ => shl_l_1_13
    | 14, _ => shl_l_1_14
    | 15, _ => shl_l_1_15
    | 16, _ => shl_l_1_16
    | 17, _ => shl_l_1_17
    | 18, _ => shl_l_1_18
    | 19, _ => shl_l_1_19
    | 20, _ => shl_l_1_20
    | 21, _ => shl_l_1_21
    | 22, _ => shl_l_1_22
    | 23, _ => shl_l_1_23
    | 24, _ => shl_l_1_24
    | 25, _ => shl_l_1_25
    | 26, _ => shl_l_1_26
    | 27, _ => shl_l_1_27
    | 28, _ => shl_l_1_28
    | 29, _ => shl_l_1_29
    | 30, _ => shl_l_1_30
    | 31, _ => shl_l_1_31
    | 32, _ => shl_l_1_32
    | 33, _ => shl_l_1_33
    | 34, _ => shl_l_1_34
    | 35, _ => shl_l_1_35
    | 36, _ => shl_l_1_36
    | 37, _ => shl_l_1_37
    | 38, _ => shl_l_1_38
    | 39, _ => shl_l_1_39
    | _ + 40, h => absurd h (by omega)

theorem shl_eqns_ok : ∀ i, i < 2 → Op.shlEqnOk shlConsts shlDefs Op.shlEqns i = true
  | 0, _ => shl_eqn_ok_0
  | 1, _ => shl_eqn_ok_1
  | _ + 2, h => absurd h (by omega)

/-- Control: another operation's pins (add) do not hold this equation's link (0, 0): the check
fails where the pins lack what the certificate cites. -/
theorem shl_ctl : Op.shlLinkAt addConsts addDefs Op.shlEqns 0 0 = false := by decide +kernel

/-- The native step at `Nat.shl` holds from closure(`Nat.shl`)'s pins and the `Nat` block only. -/
theorem shl_step {env : VEnv} {U : Nat} {Γ : List VExpr} (hB : Op.PinCore shlConsts shlDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.shl a b).lhsB (NatStep.shl a b).rhsB (NatStep.shl a b).ty :=
  Op.shl_step_of add_eqns_ok mul_eqns_ok shl_eqns_ok hB hN a b

end Soulgem.SpecK.NatOps
