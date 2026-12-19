module

public import Soulgem.SpecK.NatOps.NatLinks
public import Soulgem.SpecK.NatOps.NumFacts
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # The kernel-checked certification of the numeral families (SPECK-NAT step 3b) -/
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean VExpr

theorem certifyAll_natCore :
    allEqns.all (fun (l, r, T) => chainOk natCoreEnv natCoreConv Γ2 l r T) = true :=
  allEqns_ok natLinks_ok

theorem certifyNat_natCore : certifyNat natCoreEnv natCoreConv = true := by
  have h := certifyAll_natCore
  simp only [allEqns, List.all_append, Bool.and_eq_true] at h
  simp only [certifyNat, certifyEqns, Bool.and_eq_true]
  exact ⟨by decide +kernel, h.1.1⟩

theorem certifyCmp_natCore : certifyCmp natCoreEnv natCoreConv = true := by
  have h := certifyAll_natCore
  simp only [allEqns, List.all_append, Bool.and_eq_true] at h
  simp only [certifyCmp, certifyEqns, Bool.and_eq_true]
  exact ⟨by decide +kernel, h.1.2⟩

theorem certifySub_natCore : certifySub natCoreEnv natCoreConv = true := by
  have h := certifyAll_natCore
  simp only [allEqns, List.all_append, Bool.and_eq_true] at h
  simp only [certifySub, certifyEqns, Bool.and_eq_true]
  exact ⟨by decide +kernel, h.2⟩

def structuralFams : List NumFam := [.succ, .add, .mul, .pow, .ble, .beq, .sub]

theorem natCore_natFacts0 : NatFacts natCoreEnv :=
  certifyNat_sound natCoreConv_sound natCoreEnv_closed certifyNat_natCore

theorem natCore_facts : ∀ f ∈ structuralFams, f.Facts natCoreEnv := by
  have F := natCore_natFacts0
  have G := certifyCmp_sound natCoreConv_sound natCoreEnv_closed F certifyCmp_natCore
  intro f hf
  simp only [structuralFams, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact F.toBase
  · exact F.toAdd
  · exact F.toMul
  · exact G.toPow F
  · exact G.toBle
  · exact G.toBeq F
  · exact certifySub_sound natCoreConv_sound natCoreEnv_closed F certifySub_natCore

theorem natStep_derivable {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : NatCore env)
    (hN : Soulgem.SpecK.NatIn env) (q : NatStep) (hq : q.fam ∈ structuralFams) :
    env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundB hN (NumFam.Facts.mono (natCoreEnv_le hC) (natCore_facts _ hq))

end Soulgem.SpecK.NatOps
