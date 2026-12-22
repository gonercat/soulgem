module

public import Sgcheck.U.NestedAuxEta10
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # η containers, forward direction: the container's type at declared-context entries -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

theorem Sd_entσ {kp : Soulgem.Spec.KProfile} (b : SBlock) (ls' : List VLevel) {es : List (VExpr × VExpr × List Tok)}
    (hn : b.nparams ≤ es.length) (hl : (blockLs kp b ls').length = b.uvars) :
    ((b.Sd b.nparams).instL (blockLs kp b ls')).subst (entσ .id (es.take b.nparams)) =
      appN (.const (b.types[0]!).name (blockLs kp b ls')) (entArgs (es.take b.nparams)) := by
  have e : b.Sd b.nparams = b.indApp 0 b.nparams [] := by simp [SBlock.Sd, SBlock.indApp]
  have hlen : (entArgs (es.take b.nparams)).length = b.nparams := by simp [entArgs]; omega
  rw [e, entσ_eq_tσ, indApp_tσ b (blockLs kp b ls') hlen (Nat.le_refl _), ownLevels_inst hl,
    List.take_of_length_le (by omega)]

theorem mkTm_entσ {kp : Soulgem.Spec.KProfile} (b : SBlock) (c : SCtor) (ls' : List VLevel) {es : List (VExpr × VExpr × List Tok)}
    (hes : es.length = b.nparams + c.fields.length) (hl : (blockLs kp b ls').length = b.uvars) :
    ((b.mkTm c b.nparams).instL (blockLs kp b ls')).subst (entσ .id es) =
      appN (.const c.name (blockLs kp b ls')) (entArgs es) := by
  unfold SBlock.mkTm
  have hc : ((VExpr.const c.name (ownLevels b.uvars)).instL (blockLs kp b ls')).subst (entσ .id es) =
      .const c.name (blockLs kp b ls') := by
    show VExpr.const _ _ = _
    rw [ownLevels_inst hl]
  rw [spec_appN_eq, Glued.instL_appN, Glued.subst_appN, hc]
  congr 1
  apply List.ext_getElem (by simp [entArgs, hes, vars])
  intro i h1 h2
  have hi : i < b.nparams + c.fields.length := by have := h2; simp only [entArgs, List.length_map] at this; omega
  simp only [List.getElem_map, entArgs]
  have hv := var_entσ (es := es) (L := i) (σ := .id) (by omega)
  rw [← hv]
  have e : ((vars (b.nparams + c.fields.length) 0 b.nparams ++
      vars (b.nparams + c.fields.length) b.nparams c.fields.length)[i]'(by simpa [vars] using h1)) =
      Spec.var es.length i := by
    rw [hes]
    by_cases hlt : i < b.nparams
    · rw [List.getElem_append_left (by simp [vars]; omega)]
      simp [vars]
    · rw [List.getElem_append_right (by simp [vars]; omega)]
      simp [vars]
      congr 1
      omega
  rw [e]
  show ((VExpr.bvar _).instL _).subst _ = _
  simp only [VExpr.instL]
  rfl

#print axioms Sd_entσ
#print axioms mkTm_entσ
end Lean4Lean.VEnv.Glued

/-! # η containers, forward direction: the row's fields are the left side's -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

section FieldsOK
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

theorem aux_fieldsOK {kp : Soulgem.Spec.KProfile} {p : RuleP} (hp : p.Wf) {bJ : SBlock} {jJ qJ : Nat}
    (hnI : p.ctorI = (bJ.types[jJ]!).name) (hnC : p.ctorC = (iCtor bJ jJ qJ).name)
    (hjJ : jJ < bJ.ntypes) (hqJ : qJ < (bJ.types[jJ]!).ctors.length)
    (hnp : p.introPar.length = bJ.nparams) (hnf : p.nf = (iCtor bJ jJ qJ).fields.length)
    (hLs : p.ctorLs.length = bJ.uvars) {nb : Nat} (hD : AuxParsPre p nb) (hn : nb ≤ p.pre)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E) (hle : E ≤ K.env)
    (hcC : E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩)
    (hF : CtorFacts E bJ jJ qJ)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {c : SCtor} (_hc : bJ.etaCtor? kp = some c)
    (hη : K.etaT p.ctorI → ∃ E', E' ≤ K.env ∧ SBlock.EtaEnv kp E' bJ c ∧ SBlock.CtxOK E' bJ bJ.params.reverse bJ.nparams) :
    AuxFieldsOK K P p := by
  intro ls ls0 hls hls0 e0 es σ' ρ' htel esPre fE maj σ'' ρ'' hlP hηJ htel2 hmajT hmajC hmajTy hP1 hmaj a ha
  obtain ⟨E', hle', H, hctx⟩ := hη hηJ
  let lsJ := p.ctorLs.map (VLevel.inst ls0)
  have hlsJwf : ∀ l ∈ lsJ, l.WF K.U := by
    intro l hl'
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
    exact VLevel.WF.inst hls0
  have hlsJlen : lsJ.length = bJ.uvars := by simp [lsJ, hLs]
  obtain ⟨ls', hls'wf, -, hbl⟩ := blockLs_surj hlsJwf hlsJlen
  obtain ⟨esM1, σM1, ρM1, hM1, hA1, hT1⟩ := aux_declEntries henv hΓ₀ hp hnC hnp hnf hLs hE hI hv hcC hF hTT hls0 hls'wf hbl htel2
  have hTy := TelTyped.isType hE hTT trivial
  obtain ⟨es0, htel0, hsame⟩ := TelRaw.lvl henv hΓ₀ hE hv (U' := p.uvars) (res := p.res) hls hls0
    (lvs_symm e0) (Γ0 := []) htel trivial hTy (fits_nil _ _ _)
  obtain ⟨esM2, σM2, ρM2, hM2, hA2, hT2⟩ := aux_declEntries henv hΓ₀ hp hnC hnp hnf hLs hE hI hv hcC hF hTT hls0 hls'wf hbl htel0
  obtain ⟨hσ1, W1⟩ := midTgt_fits henv hΓ₀ hE hv hF hls'wf hM1
  obtain ⟨hσ2, W2⟩ := midTgt_fits henv hΓ₀ hE hv hF hls'wf hM2
  have hlR := TelRaw.length_eq htel2
  have hl0 := TelRaw.length_eq htel
  simp only [List.length_map, p.tel_length hp] at hlR hl0
  have hP' : ∀ i < p.pre, TmEq K ((esPre ++ fE)[i]!).1 ((esPre ++ fE)[i]!).2.1 (es0[i]!).2.1 := by
    intro i hi
    have h1 := hP1 i hi
    have h2 : (es0[i]!).2.1 = (es[i]!).2.1 := by
      have := forall₂_getElem hsame i (by rw [forall₂_len hsame]; omega) (by omega)
      rw [getElem!_pos es0 i (by rw [forall₂_len hsame]; omega), getElem!_pos es i (by omega)]
      rw [this]
    rw [h2, getElem!_pos (esPre ++ fE) i (by simp; omega), List.getElem_append_left (by omega)]
    rwa [getElem!_pos esPre i (by omega)] at h1
  have hWpR := aux_WpRule henv hΓ₀ hp hnC hnp hnf hLs hD hn hE hI hv hle hcC hF hTT hls0 hls'wf hbl htel2 htel0 hP'
  have hWp : Ctx.SubstEq K.env K.U K.Γ (entσ .id (esM1.take bJ.nparams)) (entσ .id (esM2.take bJ.nparams))
      ((bJ.fieldCtx c 0).map (VExpr.instL (blockLs kp bJ ls'))) := by
    rw [entσ_take_asArgs hA1 hnp, entσ_take_asArgs hA2 hnp]
    simpa [SBlock.fieldCtx] using hWpR
  have hnt : bJ.ntypes = 1 := H.facts.ntypes
  have hj0 : jJ = 0 := by omega
  subst hj0
  have hq0 : qJ = 0 := by
    have := hqJ; rw [H.facts.ctors] at this; simp at this; omega
  subst hq0
  have hic : iCtor bJ 0 0 = c := SBlock.iCtor_eta H.facts
  have hid : (iCtor bJ 0 0).idx = [] := by rw [hic]; exact H.facts.idx
  have hlsb : (blockLs kp bJ ls').length = bJ.uvars := by rw [hbl]; exact hlsJlen
  have hlen_tel : ∀ es' : List (VExpr × VExpr × List Tok), ∀ (s : Subst) (r : SEnv) (l : List VLevel),
      TelRaw K (rowO K P) (p.tel.map (VExpr.instL l)) .id ρnil es' s r → es'.length = p.pre + p.nf := by
    intro es' s r l h
    rw [TelRaw.length_eq h, List.length_map]; exact p.tel_length hp
  have hl1 : esM1.length = bJ.nparams + c.fields.length := by
    have := TelRaw.length_eq hM1
    simp only [midTgt, List.length_map, List.length_append, hic] at this
    simpa [SBlock.nparams] using this
  have hl2 : esM2.length = bJ.nparams + c.fields.length := by
    have := TelRaw.length_eq hM2
    simp only [midTgt, List.length_map, List.length_append, hic] at this
    simpa [SBlock.nparams] using this
  subst hσ1 hσ2
  rw [hic] at W1 W2
  have hWp' := hWp
  simp only [SBlock.fieldCtx, List.take_zero, List.map_nil, List.append_nil] at hWp'
  have hi0 : ∀ σ : Subst, (p.intro.instL ls0).subst σ =
      appN (.const c.name lsJ) ((p.asArgs (p.pre + p.nf) ls0).map (·.subst σ)) := by
    intro σ
    have e : p.intro.instL ls0 = appN (.const (iCtor bJ 0 0).name lsJ) (p.asArgs (p.pre + p.nf) ls0) := by
      show (appN (.const p.ctorC p.ctorLs) (p.introPar ++ Spec.vars (p.pre + p.nf) p.pre p.nf)).instL ls0 = _
      rw [instL_appN, List.map_append, vars_instL, ← hnC]; rfl
    rw [e, hic, Glued.subst_appN]; rfl
  have hmk1 : ((bJ.mkTm c bJ.nparams).instL (blockLs kp bJ ls')).subst (entσ .id esM1) = maj.2.1 := by
    rw [mkTm_entσ bJ c ls' hl1 hlsb, hmajC, hi0, hA1, hlen_tel _ _ _ _ htel2, hbl]
  have hmk2 : ((bJ.mkTm c bJ.nparams).instL (blockLs kp bJ ls')).subst (entσ .id esM2) =
      (p.intro.instL ls0).subst σ' := by
    rw [mkTm_entσ bJ c ls' hl2 hlsb, hi0, hA2, hlen_tel _ _ _ _ htel0, hbl]
  have hlsB := blockLs_wf (kp := kp) (b := bJ) hls'wf
  obtain ⟨uS, huS⟩ := hctx.2.2
  have hSS := SBlock.substK henv hΓ₀ hle' hlsB huS hWp'
  rw [Sd_entσ bJ ls' (es := esM1) (by omega) hlsb, Sd_entσ bJ ls' (es := esM2) (by omega) hlsb,
    entArgs_take_asArgs hA1 hnp, entArgs_take_asArgs hA2 hnp, hbl] at hSS
  have hmaj1 : K.env.IsDefEq K.U K.Γ maj.2.1 ((p.intro.instL ls).subst σ') maj.1 := by
    rcases hmaj with h | h
    · rw [← h]; exact hmajT
    · exact h
  rw [hnI] at hmajTy
  have hmaj2 := hmajTy.defeq hmaj1
  have hlvl := aux_introLvl henv hΓ₀ hp hnC hnp hnf hLs hid hE hI hv hle hcC hF hTT hls hls0 e0 hls'wf hbl htel0
  have hmk : K.env.IsDefEq K.U K.Γ (((bJ.mkTm c bJ.nparams).instL (blockLs kp bJ ls')).subst (entσ .id esM1))
      (((bJ.mkTm c bJ.nparams).instL (blockLs kp bJ ls')).subst (entσ .id esM2))
      (((bJ.Sd bJ.nparams).instL (blockLs kp bJ ls')).subst (entσ .id (esM1.take bJ.nparams))) := by
    rw [hmk1, hmk2, Sd_entσ bJ ls' (es := esM1) (by omega) hlsb, entArgs_take_asArgs hA1 hnp, hbl]
    exact hmaj2.trans (IsDefEq.defeqDF hSS.symm hlvl.symm)
  have hT1' := hT1
  have hinj := SBlock.ctor_inj_plain henv hΓ₀ hle' H hctx hls'wf hl1 hl2 W1 W2 hWp hmk
  have hnfc : a < c.fields.length := by simpa [hnf, hic] using ha
  have hfE : fE.length = p.nf := by
    have := hlen_tel _ _ _ _ htel2
    simp only [List.length_append, hlP] at this; omega
  have hjM1 : bJ.nparams + a < esM1.length := by omega
  have hjM2 : bJ.nparams + a < esM2.length := by omega
  have e1 := aux_entry_term hp hnp htel2 hA1 ha hjM1
  have e2 := aux_entry_term hp hnp htel0 hA2 ha hjM2
  have ty1 := aux_fieldTyEq hp hnp htel2 hT1 ha hjM1
  have hr : (esPre ++ fE)[p.pre + a]'(by simp only [List.length_append, hlP]; omega) = fE[a]'(by omega) := by
    rw [List.getElem_append_right (by omega)]; simp [hlP]
  have hs := forall₂_getElem hsame (p.pre + a) (by rw [forall₂_len hsame, hlen_tel _ _ _ _ htel]; omega)
    (by rw [hlen_tel _ _ _ _ htel]; omega)
  have h0 : (es0[p.pre + a]'(by rw [forall₂_len hsame, hlen_tel _ _ _ _ htel]; omega)).2.1 =
      (es[p.pre + a]'(by rw [hlen_tel _ _ _ _ htel]; omega)).2.1 := by rw [hs]
  have hlt : bJ.nparams + a < (midTgt kp bJ 0 0 ls').length := by
    rw [← TelRaw.length_eq hM1]; omega
  have ty2 := TelRaw.entry_type hM1 (bJ.nparams + a) hjM1 hlt
  have hm : (midTgt kp bJ 0 0 ls')[bJ.nparams + a]'hlt = ((c.fields[a]!).ty).instL (blockLs kp bJ ls') := by
    simp only [midTgt, List.getElem_map]
    rw [List.getElem_append_right (by simp [SBlock.nparams])]
    simp [SBlock.nparams, hic, getElem!_pos c.fields a hnfc]
  rw [hm, List.take_add] at ty2
  rw [hr, ty2] at ty1
  rw [getElem!_pos fE a (by omega), getElem!_pos es (p.pre + a) (by rw [hlen_tel _ _ _ _ htel]; omega)]
  refine Or.inr ?_
  have key := hinj a hnfc
  rw [e1, e2, hr, h0] at key
  exact ty1.symm.defeq key

end FieldsOK
#print axioms aux_fieldsOK
end Lean4Lean.VEnv.Glued
