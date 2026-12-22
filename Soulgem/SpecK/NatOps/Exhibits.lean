module

public import Soulgem.SpecK.NatOps.CertifyRun
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # Step 3b's exhibits X4 to X6 (SPECK-NAT section 7), at the level of Spec's definitional equality -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr Soulgem.Spec Soulgem.SpecK

variable {env : VEnv} {U : Nat} {Γ : List VExpr}

theorem natCore_natFacts (hC : NatCore env) : NatFacts env :=
  natCore_natFacts0.mono (natCoreEnv_le hC)

theorem x4_defeq {kp : Soulgem.Spec.KProfile} (hC : NatCore env) (hN : NatIn kp env) :
    env.IsDefEq U Γ (natAdd (natPow (natB 2) (natB 64)) (natB 1)) (natB 18446744073709551617) natTy :=
  (NatFacts.app2 (natCore_natFacts hC).add
    (natStep_derivable hC hN (.pow 2 64) (by decide)) (natB_hasType hN 1)).trans
    (natStep_derivable hC hN (.add (2 ^ 64) 1) (by decide))

theorem x5_ble_defeq {kp : Soulgem.Spec.KProfile} (hC : NatCore env) (hN : NatIn kp env) :
    env.IsDefEq U Γ (natBle (natB 300) (natB 299)) (boolV false) boolTy :=
  natStep_derivable hC hN (.ble 300 299) (by decide)

theorem x5_beq_defeq {kp : Soulgem.Spec.KProfile} (hC : NatCore env) (hN : NatIn kp env) :
    env.IsDefEq U Γ (natBeq (natB 300) (natB 300)) (boolV true) boolTy :=
  natStep_derivable hC hN (.beq 300 300) (by decide)

theorem x6_defeq {kp : Soulgem.Spec.KProfile} (hC : NatCore env) (hN : NatIn kp env) :
    env.IsDefEq U Γ (natSub (natB 1000) (natB 1001)) (natB 0) natTy :=
  natStep_derivable hC hN (.sub 1000 1001) (by decide)

end Soulgem.SpecK.NatOps
