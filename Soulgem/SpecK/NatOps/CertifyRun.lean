import Soulgem.SpecK.NatOps.NatLinks
/-!
# The kernel-checked certification of the numeral families (SPECK-NAT step 3b)

Split from Certify.lean so the pinned data builds apart from the kernel evaluation of `certifyNat`, `certifyCmp`,
`certifySub` on the recorded table.
-/
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean VExpr

/-- The three families' equations, accepted link by link (`NatLinks`: one kernel run per link). -/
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

/-- Step 3b's families, certified once. -/
def structuralFams : List NumFam := [.arith, .cmp, .sub]

theorem natCore_facts : ∀ f ∈ structuralFams, f.Facts natCoreEnv := by
  have F : NatFacts natCoreEnv := certifyNat_sound natCoreConv_sound natCoreEnv_closed certifyNat_natCore
  intro f hf
  simp only [structuralFams, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact F
  · exact ⟨F, certifyCmp_sound natCoreConv_sound natCoreEnv_closed F certifyCmp_natCore⟩
  · exact ⟨F, certifySub_sound natCoreConv_sound natCoreEnv_closed F certifySub_natCore⟩

/-- A native step of a structural family is a Spec defeq in every environment holding the pins and a Nat block. -/
theorem natStep_derivable {env : VEnv} {U : Nat} {Γ : List VExpr} (hC : NatCore env)
    (hN : Soulgem.SpecK.NatIn env) (q : NatStep) (hq : q.fam ∈ structuralFams) :
    env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundB hN (NumFam.Facts.mono (natCoreEnv_le hC) (natCore_facts _ hq))

end Soulgem.SpecK.NatOps
