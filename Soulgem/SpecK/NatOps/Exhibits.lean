import Soulgem.SpecK.NatOps.CertifyRun
/-!
# Step 3b's exhibits X4 to X6 (SPECK-NAT section 7), at the level of Spec's definitional equality

Each exhibit is the equation between the raw images of its two sides: `natB` for a numeral (`nat_lit`), the
constants `Nat.add`, `Nat.pow`, `Nat.ble`, `Nat.beq`, `Nat.sub` applied to them. The kernel reaches the right side
in native steps (`reduce_nat`), and Spec has a derivation of every one: `natStep_derivable` (certified link by link in
`NatLinks`). The statements hold in every environment that holds the pins (`NatCore`) and the Nat block (`NatIn`).
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr Soulgem.Spec Soulgem.SpecK

variable {env : VEnv} {U : Nat} {Γ : List VExpr}

theorem natCore_natFacts (hC : NatCore env) : NatFacts env :=
  (NumFam.Facts.mono (natCoreEnv_le hC) (natCore_facts .arith (by simp [structuralFams])) : NatFacts env)

/-- X4: `2^64 + 1 = 18446744073709551617`, two steps (`Nat.pow`, then `Nat.add`) under an application. -/
theorem x4_defeq (hC : NatCore env) (hN : NatIn env) :
    env.IsDefEq U Γ (natAdd (natPow (natB 2) (natB 64)) (natB 1)) (natB 18446744073709551617) natTy :=
  (NatFacts.app2 (natCore_natFacts hC).add
    (natStep_derivable hC hN (.pow 2 64) (by decide)) (natB_hasType hN 1)).trans
    (natStep_derivable hC hN (.add (2 ^ 64) 1) (by decide))

/-- X5: `Nat.ble 300 299 = false`. -/
theorem x5_ble_defeq (hC : NatCore env) (hN : NatIn env) :
    env.IsDefEq U Γ (natBle (natB 300) (natB 299)) (boolV false) boolTy :=
  natStep_derivable hC hN (.ble 300 299) (by decide)

/-- X5: `Nat.beq 300 300 = true`. -/
theorem x5_beq_defeq (hC : NatCore env) (hN : NatIn env) :
    env.IsDefEq U Γ (natBeq (natB 300) (natB 300)) (boolV true) boolTy :=
  natStep_derivable hC hN (.beq 300 300) (by decide)

/-- X6: `1000 - 1001 = 0` (truncation). -/
theorem x6_defeq (hC : NatCore env) (hN : NatIn env) :
    env.IsDefEq U Γ (natSub (natB 1000) (natB 1001)) (natB 0) natTy :=
  natStep_derivable hC hN (.sub 1000 1001) (by decide)

end Soulgem.SpecK.NatOps
