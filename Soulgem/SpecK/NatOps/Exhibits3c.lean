import Soulgem.SpecK.NatOps.WF.Div.Run
import Soulgem.SpecK.NatOps.WF.Mod.Run
import Soulgem.SpecK.NatOps.WF.ShiftRight.Run
import Soulgem.SpecK.NatOps.WF.Land.Run
import Soulgem.SpecK.NatOps.WF.Lor.Run
import Soulgem.SpecK.NatOps.WF.Xor.Run
import Soulgem.SpecK.NatOps.WF.Gcd.Run
import Soulgem.SpecK.NatOps.OpShlRun
import Soulgem.SpecK.NatOps.Exhibits
/-!
# Exhibits X7 to X10, at the level of Spec's definitional equality

As X4 to X6 in `Exhibits.lean`: each exhibit is the equation between the raw images of its two sides, `natB` for a
numeral and the constants `Nat.div`, `Nat.mod`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.land`, `Nat.lor`, `Nat.xor`,
`Nat.gcd` applied to them. Spec has a derivation of each from its operation's own closure: `Op.div_step`
and the other well-founded operations' steps (facts certified link by link in `WF/<Op>/Links`) under
`coreEnvOf [.eq] ≤ env`, the operation's pins and `NatIn env`; `shl_step` under shiftLeft's pins and `NatIn env`. None
needs another operation's pins. The twin of each (one number off) has no derivation by that step:
the step's right side is a different expression (`*_twin_ne`, decided). That is not by itself a refutation in the model:
separating two numerals in the model, and admitting these raw forms, are generic checker matters.
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr Soulgem.Spec Soulgem.SpecK

variable {env : VEnv} {U : Nat} {Γ : List VExpr}

/-- X7: `1000 / 7 = 142`. -/
theorem x7_div_defeq (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore divConsts divDefs env)
    (hN : NatIn env) :
    env.IsDefEq U Γ (app2 ``Nat.div (natB 1000) (natB 7)) (natB 142) natTy :=
  Op.div_step hG hB hN 1000 7

/-- X7: `1000 % 7 = 6`. -/
theorem x7_mod_defeq (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore modConsts modDefs env)
    (hN : NatIn env) :
    env.IsDefEq U Γ (app2 ``Nat.mod (natB 1000) (natB 7)) (natB 6) natTy :=
  Op.mod_step hG hB hN 1000 7

/-- X7: a zero divisor, `5 / 0 = 0`. -/
theorem x7_div_zero_defeq (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore divConsts divDefs env)
    (hN : NatIn env) :
    env.IsDefEq U Γ (app2 ``Nat.div (natB 5) (natB 0)) (natB 0) natTy :=
  Op.div_step hG hB hN 5 0

/-- X7: a zero divisor, `5 % 0 = 5`. -/
theorem x7_mod_zero_defeq (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore modConsts modDefs env)
    (hN : NatIn env) :
    env.IsDefEq U Γ (app2 ``Nat.mod (natB 5) (natB 0)) (natB 5) natTy :=
  Op.mod_step hG hB hN 5 0

/-- X8: `1 <<< 70 = 1180591620717411303424`. -/
theorem x8_shl_defeq (hB : Op.PinCore shlConsts shlDefs env) (hN : NatIn env) :
    env.IsDefEq U Γ (app2 ``Nat.shiftLeft (natB 1) (natB 70)) (natB 1180591620717411303424) natTy :=
  shl_step hB hN 1 70

/-- X8: `1180591620717411303424 >>> 70 = 1`. -/
theorem x8_shr_defeq (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore shiftRightConsts shiftRightDefs env)
    (hN : NatIn env) :
    env.IsDefEq U Γ (app2 ``Nat.shiftRight (natB 1180591620717411303424) (natB 70)) (natB 1) natTy :=
  Op.shiftRight_step hG hB hN 1180591620717411303424 70

/-- X9: `12 &&& 10 = 8`. -/
theorem x9_land_defeq (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore landConsts landDefs env)
    (hN : NatIn env) :
    env.IsDefEq U Γ (app2 ``Nat.land (natB 12) (natB 10)) (natB 8) natTy :=
  Op.land_step hG hB hN 12 10

/-- X9: `12 ||| 10 = 14`. -/
theorem x9_lor_defeq (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore lorConsts lorDefs env)
    (hN : NatIn env) :
    env.IsDefEq U Γ (app2 ``Nat.lor (natB 12) (natB 10)) (natB 14) natTy :=
  Op.lor_step hG hB hN 12 10

/-- X9: `12 ^^^ 10 = 6`. -/
theorem x9_xor_defeq (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore xorConsts xorDefs env)
    (hN : NatIn env) :
    env.IsDefEq U Γ (app2 ``Nat.xor (natB 12) (natB 10)) (natB 6) natTy :=
  Op.xor_step hG hB hN 12 10

/-- X10: `Nat.gcd 12 18 = 6`. -/
theorem x10_gcd_defeq (hG : Soulgem.Core.coreEnvOf [.eq] ≤ env) (hB : Op.PinCore gcdConsts gcdDefs env)
    (hN : NatIn env) :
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
