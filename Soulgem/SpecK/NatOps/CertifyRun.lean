module

public import Soulgem.SpecK.NatOps.OpBeqRun
public import Soulgem.SpecK.NatOps.OpBleRun
public import Soulgem.SpecK.NatOps.OpPowRun
public import Soulgem.SpecK.NatOps.OpSubRun
public import Soulgem.SpecK.NatOps.NumFacts
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # The numeral families over `natCoreEnv`, from the per-operation certificates (`Op*Run`) -/
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean VExpr

def structuralFams : List NumFam := [.succ, .add, .mul, .pow, .ble, .beq, .sub]

theorem natCore_pinCore : Op.PinCore natCoreConsts natCoreDefs natCoreEnv :=
  Op.pinCore_pinEnv (D := natCoreDefs) (by decide +kernel)

theorem natCore_of {C : Op.Consts} {D : Op.Defs}
    (hc : C.all (fun p => (natCoreConsts.lookup p.1).any (Op.constEqB p.2)) = true)
    (hd : D.all (fun p => natCoreDefs.any (fun q => Op.defEqB q.2 p.2)) = true) : Op.PinCore C D natCoreEnv :=
  natCore_pinCore.mono hc hd

theorem natCore_pow : Op.PinCore powConsts powDefs natCoreEnv := natCore_of (by decide +kernel) (by decide +kernel)

theorem natCore_natFacts0 : NatFacts natCoreEnv :=
  Op.mul_natFacts add_eqns_ok mul_eqns_ok natCore_pow.of_pow

theorem natCore_facts : ∀ f ∈ structuralFams, f.Facts natCoreEnv := by
  have F := natCore_natFacts0
  have FA := (Op.addFacts_pinEnv add_eqns_ok).mono (Op.pinEnv_le natCore_pow.of_pow.of_mul)
  have G := (Op.powFacts_pinEnv pow_eqns_ok).mono (Op.pinEnv_le natCore_pow)
  intro f hf
  simp only [structuralFams, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨FA.zero, FA.succ⟩
  · exact FA
  · exact F.toMul
  · exact ⟨G.pow, fun a b => G.powU F a b⟩
  · exact (Op.bleFacts_pinEnv ble_eqns_ok).mono (Op.pinEnv_le (natCore_of (by decide +kernel) (by decide +kernel)))
  · exact (Op.beqFacts_pinEnv beq_eqns_ok).mono (Op.pinEnv_le (natCore_of (by decide +kernel) (by decide +kernel)))
  · exact (Op.subFacts_pinEnv sub_eqns_ok).mono (Op.pinEnv_le (natCore_of (by decide +kernel) (by decide +kernel)))

theorem natStep_derivable {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : NatCore env)
    (hN : Soulgem.SpecK.NatIn kp env) (q : NatStep) (hq : q.fam ∈ structuralFams) :
    env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundB hN (NumFam.Facts.mono (natCoreEnv_le hC) (natCore_facts _ hq))

end Soulgem.SpecK.NatOps
