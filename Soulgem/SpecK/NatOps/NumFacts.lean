module

public import Soulgem.SpecK.NatOps.Num2
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Conversions between the wide bundles and the per-operation units (`Op.*`, Num2) -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem AddFacts.toBase {env : VEnv} (F : AddFacts env) : NatBase env := ⟨F.zero, F.succ⟩

theorem BeqFacts.toBase {env : VEnv} (F : BeqFacts env) : NatBase env := ⟨F.zero, F.succ⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFacts.toBase {env : VEnv} (F : NatFacts env) : NatBase env :=
  ⟨F.zero, F.succ⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFacts.toAdd {env : VEnv} (F : NatFacts env) : AddFacts env :=
  ⟨F.zero, F.succ, F.add, F.add_zero, F.add_succ⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFacts.toMul {env : VEnv} (F : NatFacts env) :
    BinFacts env ``Nat.mul (· * ·) :=
  ⟨F.mul, fun a b => F.mulU a b⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFacts2.toPow {env : VEnv} (F : NatFacts env) (G : NatFacts2 env) :
    BinFacts env ``Nat.pow (· ^ ·) :=
  ⟨G.pow, fun a b => G.powU F a b⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFacts2.toBle {env : VEnv} (G : NatFacts2 env) : BleFacts env :=
  ⟨G.ble, G.ble_zero, G.ble_succ_zero, G.ble_succ_succ⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFacts2.toBeq {env : VEnv} (F : NatFacts env) (G : NatFacts2 env) :
    BeqFacts env :=
  ⟨F.zero, F.succ, G.beq, G.beq_zero_zero, G.beq_zero_succ, G.beq_succ_zero, G.beq_succ_succ⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFactsDiv.toDiv {env : VEnv} (D : NatFactsDiv env) : DivFacts env :=
  ⟨D.div, D.divU⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFactsDiv.toMod {env : VEnv} (D : NatFactsDiv env) : ModFacts env :=
  ⟨D.mod, D.modU⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFactsDiv.ofHalves {env : VEnv} (D : DivFacts env) (M : ModFacts env) :
    NatFactsDiv env :=
  ⟨D.ty, M.ty, D.eqn, M.eqn⟩

end Soulgem.SpecK.NatOps.Op
