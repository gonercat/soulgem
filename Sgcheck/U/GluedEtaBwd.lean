import Sgcheck.U.GluedIotaBwd

/-! # Backward ι for η blocks

An η block's ι rule, at entries whose field entries carry no tokens, is a row of the recursor at the same entries:
the major is the constructor application, and each field entry is the projection of the major, by the model's
ι for the projections (`iotaK`). When some field entry carries a token, the major's chain is entailed. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Lean4Lean.VEnv.Infer

section Maj
open Soulgem.Spec

/-- The recursor's major binder at the rule's shared entries is the type former at the parameters (an η block has no
indices). -/
theorem recMaj_eq {b : SBlock} (hI : (b.types[0]!).indices.length = 0) (ls : List VLevel)
    {P : List (VExpr × VExpr × List Tok)} (hP : P.length = b.pre) :
    ((recMaj b 0).instL ls).subst (entσ .id P) =
      ((b.Sd b.nparams).instL (blockLs b ls)).subst (entσ .id (P.take b.nparams)) := by
  have hnp := nparams_le_pre b
  unfold recMaj SBlock.Sd
  rw [spec_appN_eq, instL_appN, subst_appN, spec_appN_eq, instL_appN, subst_appN]
  simp only [hI, vars, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero]
  congr 1
  · simp only [SBlock.tconst, VExpr.instL, VExpr.subst]
    rw [SBlock.ownLevels_inst]; rfl
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < b.nparams := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    have hv1 := var_entσ (es := P) (L := i) (by omega) .id
    have hv2 := var_entσ (es := P.take b.nparams) (L := i) (by simp; omega) .id
    simp only [var, hP] at hv1
    simp only [var, List.length_take, Nat.min_eq_left (show b.nparams ≤ P.length by omega)] at hv2
    show ((VExpr.bvar _).instL _).subst _ = ((VExpr.bvar _).instL _).subst _
    simp only [VExpr.instL]
    rw [hv1, hv2, List.getElem_take]

end Maj

section EtaBwd
open Soulgem.Spec
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- Backward ι for an η block whose level is never zero: with a token on some field entry, the major's chain is
entailed; otherwise the entries are a row of the recursor with the major the constructor application. -/
theorem iota_bwd_eta (hP : P.Mono) {b : SBlock} {d q : Nat} (hd : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length)
    (hT : ∀ O ls, P O (b.types[d]!).name ls = typeRow K b d O ls)
    (hC : ∀ O ls, P O (iCtor b d q).name ls = ctorRow b d (iCtor b d q) ls)
    (hR : ∀ O ls, P O (b.recName d) ls = recRow K b d O ls)
    (hcT : K.env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩)
    (hcC : K.env.constants (iCtor b d q).name = some ⟨b.uvars, (iCtor b d q).type⟩)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcR : E.constants (b.recName d) = some ⟨b.recUvars, b.recType d⟩)
    (hF : CtorFacts E b d q) (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length)
    (hTT : TelTyped E b.recUvars [] (iotaTel b d q) (iotaLb b d q) (iotaRes b d q))
    (hnz : b.level.isNeverZero = true) (hη : K.etaT (b.types[d]!).name) (hηc : ∃ c, b.etaCtor? = some c)
    (hEta : b.EtaAt K)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = b.recUvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) ((iotaTel b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hy : Raw K (rowO K P) ((iotaRhs b d q).instL ls) σ' ρ' y)
    (hreal : RealAt K (Obs K (rowO K P) ((iotaRes b d q).instL ls) σ' ρ')
      (((iotaLb b d q).instL ls).subst σ') (((iotaRes b d q).instL ls).subst σ') y) :
    Raw K (rowO K P) ((iotaLb b d q).instL ls) σ' ρ' y := by
  have hηI : K.etaT (b.types[d]!).name → (b.types[d]!).indices = [] := fun _ => by
    obtain ⟨c, hc⟩ := hηc
    obtain ⟨t, ht, hi0, -, -, -⟩ := SBlock.etaCtor_facts hc
    have hnt : b.ntypes = 1 := by simp [SBlock.ntypes, ht]
    obtain rfl : d = 0 := by omega
    rw [getElem!_pos b.types 0 (by simp [ht])]; simp [ht, hi0]
  by_cases hfl : ∃ f ∈ es.drop b.pre, f.2.2 ≠ []
  · exact iota_bwd henv hΓ₀ hP hd hq hT hC hR hcT hcC hE hI hv hcR hF hidx hTT hnz hls hlen htel
      (fun _ => hfl) hηI hy hreal
  have hfl' : ∀ f ∈ es.drop b.pre, f.2.2 = [] := fun f hf => by
    by_cases h : f.2.2 = []
    · exact h
    · exact absurd ⟨f, hf, h⟩ hfl
  obtain ⟨c, hc⟩ := hηc
  obtain ⟨t, ht, hi0, -, hcs, -⟩ := SBlock.etaCtor_facts hc
  have hnt : b.ntypes = 1 := by simp [SBlock.ntypes, ht]
  obtain rfl : d = 0 := by omega
  obtain rfl : q = 0 := by
    have := hq; simp [ht, hcs] at this; omega
  have hI0 : (b.types[0]!).indices.length = 0 := by
    rw [getElem!_pos b.types 0 (by simp [ht]), List.getElem_of_eq ht (by simp [ht])]; simp [hi0]
  obtain ⟨E', hle', H, hctx⟩ := hEta c hc hη
  have hesl : es.length = b.nparams + 2 + c.fields.length := SBlock.es_length_eta H.facts hc htel
  have hpre := SBlock.pre_eta hc
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  obtain ⟨esR, hlenR, hts, hFR, hSs, hty, hentR, hclose⟩ := iota_bwd_core henv hΓ₀ hP hd hR hE hI hv hcR hidx hTT
    hls hlen htel hreal (fun _ => []) (by intro i c' hc'; simp at hc')
  have hAl : (iotaArgs b 0 0 ls).length = 1 := by
    simp only [iotaArgs, List.length_append, List.length_map, iIdx_length, hidx, hI0, List.length_singleton]
  obtain ⟨m, rfl⟩ : ∃ m, esR = [m] := List.length_eq_one_iff.1 (by rw [hlenR, hAl])
  have hiI : iIdx b 0 0 = [] := List.length_eq_zero_iff.1 (by rw [iIdx_length, hidx, hI0])
  have hm : m.2.1 = ((iIntro b 0 0).instL ls).subst (entσ .id es) := by
    have := hts
    simp only [iotaArgs, hiI, List.map_nil, List.nil_append, List.map_cons, entArgs, List.map_cons,
      List.map_nil, List.cons.injEq, and_true] at this
    rw [this, hσ]
  have hmajT := (hentR 0 (by simp)).1
  have hmajC : m.1 = ((b.Sd b.nparams).instL (b.blockLevels.map (VLevel.inst ls))).subst
      (entσ .id ((es.take b.pre).take b.nparams)) := by
    obtain ⟨hjR, he⟩ := (hentR 0 (by simp)).2
    have hrI : recIdx b 0 = [] := by unfold recIdx; rw [hI0]; rfl
    simp only [hrI, List.nil_append, List.getElem_cons_zero, List.take_zero, List.getElem_singleton] at he
    have := recMaj_eq hI0 ls (P := es.take b.pre) (by simp; omega)
    simp only [entσ] at he
    rw [he, this]; rfl
  refine hclose (.inr (.inr ⟨rfl, hη, c, hc, es.take b.pre, [], m, es.drop b.pre, y, σ', ρ', by simp, by simp; omega,
    by simp only [List.length_nil]; exact hI0.symm, by rw [List.take_append_drop]; exact htel, hfl', hmajT, .inl hmajC, ?_, hy⟩))
  intro a ha
  have hn : b.nparams ≤ b.pre := nparams_le_pre b
  have hlt : b.nparams + 2 + a < es.length := by omega
  have hk := SBlock.iotaK henv hΓ₀ hle' H hctx hls htel ha
  have hg : (es.drop b.pre)[a]! = es[b.nparams + 2 + a] := by
    rw [getElem!_pos _ a (by simp; omega), List.getElem_drop]; congr 1; omega
  have e : (es.take b.pre).take b.nparams = es.take b.nparams := by
    rw [List.take_take]; congr 1; omega
  rw [hg, hm, ← SBlock.mkA_eq H.facts hc ls hesl, e]
  exact .inr hk.symm

end EtaBwd

end Glued
end VEnv
end Lean4Lean
