module

public import Soulgem.SpecK.NatOps.WF.Div.Run
public import Soulgem.SpecK.NatOps.WF.Mod.Run
public import Soulgem.SpecK.NatOps.WF.ShiftRight.Run
public import Soulgem.SpecK.NatOps.WF.Land.Run
public import Soulgem.SpecK.NatOps.WF.Lor.Run
public import Soulgem.SpecK.NatOps.WF.Xor.Run
public import Soulgem.SpecK.NatOps.WF.Gcd.Run
public import Soulgem.SpecK.NatOps.OpShlRun
public import Soulgem.SpecK.NatOps.Exhibits
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # Steps 3c and 3d's exhibits X7 to X10 (SPECK-NAT section 7), at the level of Spec's definitional equality -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr Soulgem.Spec Soulgem.SpecK

variable {env : VEnv} {U : Nat} {Γ : List VExpr}

theorem x7_div_defeq {kp : Soulgem.Spec.KProfile} (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore divConsts divDefs env)
    (hN : NatIn kp env) :
    env.IsDefEq U Γ (app2 ``Nat.div (natB 1000) (natB 7)) (natB 142) natTy :=
  Op.div_step hG hB hN 1000 7

theorem x7_mod_defeq {kp : Soulgem.Spec.KProfile} (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore modConsts modDefs env)
    (hN : NatIn kp env) :
    env.IsDefEq U Γ (app2 ``Nat.mod (natB 1000) (natB 7)) (natB 6) natTy :=
  Op.mod_step hG hB hN 1000 7

theorem x7_div_zero_defeq {kp : Soulgem.Spec.KProfile} (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore divConsts divDefs env)
    (hN : NatIn kp env) :
    env.IsDefEq U Γ (app2 ``Nat.div (natB 5) (natB 0)) (natB 0) natTy :=
  Op.div_step hG hB hN 5 0

theorem x7_mod_zero_defeq {kp : Soulgem.Spec.KProfile} (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore modConsts modDefs env)
    (hN : NatIn kp env) :
    env.IsDefEq U Γ (app2 ``Nat.mod (natB 5) (natB 0)) (natB 5) natTy :=
  Op.mod_step hG hB hN 5 0

theorem x8_shl_defeq {kp : Soulgem.Spec.KProfile} (hB : Op.PinCore shlConsts shlDefs env) (hN : NatIn kp env) :
    env.IsDefEq U Γ (app2 ``Nat.shiftLeft (natB 1) (natB 70)) (natB 1180591620717411303424) natTy :=
  shl_step hB hN 1 70

theorem x8_shr_defeq {kp : Soulgem.Spec.KProfile} (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore shiftRightConsts shiftRightDefs env)
    (hN : NatIn kp env) :
    env.IsDefEq U Γ (app2 ``Nat.shiftRight (natB 1180591620717411303424) (natB 70)) (natB 1) natTy :=
  Op.shiftRight_step hG hB hN 1180591620717411303424 70

theorem x9_land_defeq {kp : Soulgem.Spec.KProfile} (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore landConsts landDefs env)
    (hN : NatIn kp env) :
    env.IsDefEq U Γ (app2 ``Nat.land (natB 12) (natB 10)) (natB 8) natTy :=
  Op.land_step hG hB hN 12 10

theorem x9_lor_defeq {kp : Soulgem.Spec.KProfile} (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore lorConsts lorDefs env)
    (hN : NatIn kp env) :
    env.IsDefEq U Γ (app2 ``Nat.lor (natB 12) (natB 10)) (natB 14) natTy :=
  Op.lor_step hG hB hN 12 10

theorem x9_xor_defeq {kp : Soulgem.Spec.KProfile} (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore xorConsts xorDefs env)
    (hN : NatIn kp env) :
    env.IsDefEq U Γ (app2 ``Nat.xor (natB 12) (natB 10)) (natB 6) natTy :=
  Op.xor_step hG hB hN 12 10

theorem x10_gcd_defeq {kp : Soulgem.Spec.KProfile} (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore gcdConsts gcdDefs env)
    (hN : NatIn kp env) :
    env.IsDefEq U Γ (app2 ``Nat.gcd (natB 12) (natB 18)) (natB 6) natTy :=
  Op.gcd_step hG hB hN 12 18

/-! The twins: the step for the twin's left side returns another right side. -/

theorem x7_twin_ne : (NatStep.div 1000 7).rhsB ≠ natB 143 := by decide +kernel
theorem x7_mod_twin_ne : (NatStep.mod 1000 7).rhsB ≠ natB 7 := by decide +kernel
theorem x7_div_zero_twin_ne : (NatStep.div 5 0).rhsB ≠ natB 1 := by decide +kernel
theorem x7_mod_zero_twin_ne : (NatStep.mod 5 0).rhsB ≠ natB 0 := by decide +kernel
theorem x8_twin_ne : (NatStep.shl 1 70).rhsB ≠ natB 1180591620717411303425 := by decide +kernel
theorem x8_shr_twin_ne : (NatStep.shr 1180591620717411303424 70).rhsB ≠ natB 0 := by decide +kernel
theorem x9_twin_ne : (NatStep.land 12 10).rhsB ≠ natB 9 := by decide +kernel
theorem x9_lor_twin_ne : (NatStep.lor 12 10).rhsB ≠ natB 15 := by decide +kernel
theorem x9_xor_twin_ne : (NatStep.xor 12 10).rhsB ≠ natB 7 := by decide +kernel
theorem x10_twin_ne : (NatStep.gcd 12 18).rhsB ≠ natB 3 := by decide +kernel

end Soulgem.SpecK.NatOps
