module

public import Sgcheck.U.NestedRows
public import Sgcheck.U.GluedRec
public import Sgcheck.U.Gen
public import Sgcheck.U.Gen
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Level
public import Sgcheck.U.GluedCtor

@[expose] public section

/-! # Soundness of the restored ι rules of user members (M0) -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

section Pre
variable (tr : Translated) (ar : List (Name × Name)) (n : Nat)

theorem rtelP_take_eq {Δ Δ' : List VExpr} {m : Nat} (hm : n ≤ m) (hl : m ≤ Δ.length) (hl' : m ≤ Δ'.length)
    (h : Δ.take m = Δ'.take m) : (Translated.rtelP tr ar n Δ).take m = (Translated.rtelP tr ar n Δ').take m := by
  have e1 := Translated.rtelP_length tr ar n Δ (by omega)
  have e2 := Translated.rtelP_length tr ar n Δ' (by omega)
  apply List.ext_getElem (by simp [e1, e2]; omega)
  intro i h1 h2
  simp only [List.length_take, e1] at h1
  simp only [List.getElem_take]
  have hΔ : Δ[i]'(by omega) = Δ'[i]'(by omega) := by
    have := congrArg (fun l => l[i]?) h
    simp only [List.getElem?_take, ite_eq_left (show i < m by omega)] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  by_cases hi : i < n
  · simp only [Translated.rtelP]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp [hΔ]
  · rw [Translated.rtelP_getElem tr ar n _ (by omega) (by omega) (by omega),
      Translated.rtelP_getElem tr ar n _ (by omega) (by omega) (by omega), hΔ]

end Pre

section RecTel
variable (tr : Translated) (ar : List (Name × Name)) (b : SBlock) (d q : Nat)

theorem userRuleP_preTel {kp : Soulgem.Spec.KProfile} :
    (userRuleP kp tr ar b d q).preTel = (Translated.rtelP tr ar b.nparams (recTel kp b d)).take b.pre := by
  have hnp := nparams_le_pre b
  have hpl := preTel_length (kp := kp) b d q
  have hi := iotaTel_length (kp := kp) b d q
  have hr := recTel_length (kp := kp) b d
  show (Translated.rtelP tr ar b.nparams (iotaTel kp b d q)).take b.pre = _
  refine rtelP_take_eq tr ar b.nparams hnp (by omega) (by omega) ?_
  simp only [iotaTel, recTel, List.append_assoc]
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]

theorem split3 (l : List VExpr) (m k : Nat) (h : l.length = m + k + 1) :
    l.take m ++ (l.drop m).take k ++ [l.getD (m + k) default] = l := by
  have e2 : (l.drop m).drop k = l.drop (m + k) := by rw [List.drop_drop]
  have hl : (l.drop (m + k)).length = 1 := by simp [h]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hl
  have hg : l.getD (m + k) default = a := by
    have := congrArg (fun x => x[0]?) ha
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_singleton] at this
    simp [List.getD_eq_getElem?_getD, this]
  rw [hg, List.append_assoc, ← ha, ← e2, List.take_append_drop, List.take_append_drop]

theorem userRuleP_recTel {kp : Soulgem.Spec.KProfile} : (userRuleP kp tr ar b d q).recTel = Translated.rtelP tr ar b.nparams (recTel kp b d) := by
  have hnp := nparams_le_pre b
  have hr := recTel_length (kp := kp) b d
  have hRr := Translated.rtelP_length tr ar b.nparams (recTel kp b d) (by omega)
  have hpre := userRuleP_preTel (kp := kp) tr ar b d q
  simp only [RuleP.recTel, hpre]
  exact split3 _ b.pre (b.types[d]!).indices.length (by omega)

theorem userRuleP_recRes {kp : Soulgem.Spec.KProfile} : (userRuleP kp tr ar b d q).recRes = recRes b d := rfl

theorem rb_recRes {kp : Soulgem.Spec.KProfile} : tr.restoreBody ar b.nparams (recRes b d) (recTel kp b d).length = recRes b d := by
  have e : recRes b d = appN (.bvar (b.pre + (b.types[d]!).indices.length + 1 - 1 - (b.nparams + d)))
      ((vars (b.pre + (b.types[d]!).indices.length + 1) b.pre (b.types[d]!).indices.length) ++
        [var (b.pre + (b.types[d]!).indices.length + 1) (b.pre + (b.types[d]!).indices.length)]) := by
    rw [appN_snoc]; rfl
  rw [e, ← spec_appN_eq, Translated.rb_appN_bvar, List.map_append, rb_vars]
  simp [Soulgem.restoreBody_bvar, Spec.var]

theorem userRuleP_recType {kp : Soulgem.Spec.KProfile} :
    tr.restore ar b.nparams (b.recType kp d) =
      Soulgem.forallTel (userRuleP kp tr ar b d q).recTel (userRuleP kp tr ar b d q).recRes := by
  have hnp := nparams_le_pre b
  have hr := recTel_length (kp := kp) b d
  rw [recType_eq, ← spec_forallTel_eq, Translated.restore_forallTel _ _ _ _ _ (by omega) (by
    intro h; rw [h] at hr; simp at hr), userRuleP_recTel, userRuleP_recRes, rb_recRes, spec_forallTel_eq]

theorem userRuleP_wf {kp : Soulgem.Spec.KProfile} (hd : d < b.ntypes) (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length) :
    (userRuleP kp tr ar b d q).Wf := by
  have hnp := nparams_le_pre b
  have hr := recTel_length (kp := kp) b d
  have hi := iotaTel_length (kp := kp) b d q
  have hRr := Translated.rtelP_length tr ar b.nparams (recTel kp b d) (by omega)
  have hR := Translated.rtelP_length tr ar b.nparams (iotaTel kp b d q) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show b.nparams + d < b.pre
    simp only [SBlock.pre, SBlock.nctors]; omega
  · simp [userRuleP, hR, hi]
  · simp [userRuleP, hR, hi]
  · simp [userRuleP, iIdx_length, hidx]
  · simp [userRuleP, hRr, hr]; omega

end RecTel

section Chain
variable {tr : Translated} {b : SBlock} {nuser d q : Nat} {srt : Name → Nat → VLevel}
  (hd : d < nuser) (hdb : d < b.ntypes) (hq : q < (b.types[d]!).ctors.length)
include hd hdb hq

theorem ctorRow_userView (ls : List VLevel) :
    ctorRow (userView tr b nuser srt) d (iCtor (userView tr b nuser srt) d q) ls =
      ctorRowG (b.types[d]!).name (iCtor b d q).name b.nparams (iCtor b d q).fields.length ls := by
  funext τ
  simp only [ctorRow, ctorRowG, userView_iCtor hd hdb hq, userView_type hd hdb, restoreCtorU_name, restoreCtorU_len]
  rfl

end Chain

theorem level_nz_of_large {b : SBlock} (h2 : 2 ≤ b.ntypes) (hl : b.large = true) : b.level.isNeverZero = true := by
  unfold SBlock.large at hl
  rcases hts : b.types with _ | ⟨t0, _ | ⟨t1, rest⟩⟩
  · simp [SBlock.ntypes, hts] at h2
  · simp [SBlock.ntypes, hts] at h2
  · rw [hts] at hl
    simpa using hl

theorem userView_large {tr : Translated} {b : SBlock} {nuser : Nat} {srt : Name → Nat → VLevel}
    (hnz : b.level.isNeverZero = true) (hl : b.large = true) : (userView tr b nuser srt).large = b.large := by
  rw [hl]
  show (b.level.isNeverZero || _) = true
  rw [hnz]; rfl

theorem _root_.Soulgem.Spec.SBlock.largeK_of_large {kp : Soulgem.Spec.KProfile} {b : SBlock} (h : b.large = true) :
    b.largeK kp = true := by
  unfold Soulgem.Spec.SBlock.largeK; cases kp.largeEta <;> simp [h]

theorem userView_largeK {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat}
    {srt : Name → Nat → VLevel} (hnz : b.level.isNeverZero = true) (hl : b.large = true) :
    (userView tr b nuser srt).largeK kp = b.largeK kp := by
  rw [SBlock.largeK_of_large ((userView_large (tr := tr) (nuser := nuser) (srt := srt) hnz hl).trans hl),
    SBlock.largeK_of_large hl]


theorem userView_typeConsts (tr : Translated) (b : SBlock) (nuser : Nat) (srt : Name → Nat → VLevel) :
    BlockModel.typeConsts (userView tr b nuser srt) = nTypeConsts b nuser := by
  simp [BlockModel.typeConsts, nTypeConsts, userView, List.map_map, Function.comp_def]

theorem userView_ctorFacts {tr : Translated} {b : SBlock} {nuser d q : Nat} {srt : Name → Nat → VLevel}
    {env₀ E : VEnv} (hwU : (userView tr b nuser srt).WF env₀) (h0E : env₀ ≤ E)
    (hT : ∀ x ∈ nTypeConsts b nuser, E.constants x.1 = some x.2) (hd : d < nuser) (hdb : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length) : CtorFacts E (userView tr b nuser srt) d q := by
  obtain ⟨env₁, hwt, -⟩ := hwU.ctors
  have hspec := addFold_spec (by rw [← BlockModel.withTypes_eq]; exact hwt)
  have hle : env₁ ≤ E := by
    refine ⟨fun {c a} h => ?_, fun {df} h => ?_⟩
    · rcases hspec.2.2.2.1 c a h with ⟨x, hx, rfl, rfl⟩ | h
      · rw [userView_typeConsts] at hx; exact hT x hx
      · exact h0E.1 h
    · exact h0E.2 (by rw [← hspec.2.1] at *; exact h)
  have hdU : d < (userView tr b nuser srt).ntypes := by
    simp only [SBlock.ntypes, userView, List.length_map, List.length_take]; simp only [SBlock.ntypes] at hdb; omega
  have hqU : q < ((userView tr b nuser srt).types[d]!).ctors.length := by
    rw [userView_type hd hdb]; simpa using hq
  exact ctorFacts hwU hwt hle hdU hqU

structure NestedUserData (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) : Prop where
  members : 1 ≤ nuser ∧ nuser < b.ntypes
  names : (nestedNames tr b nuser).Nodup
  base : Sgcheck.U.NestedData kp tr b nuser

namespace NestedUserData
variable {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} (h : NestedUserData kp tr b nuser) {d q : Nat} (hd : d < nuser)
  (hq : q < (b.types[d]!).ctors.length)

include h in
theorem keys : ∀ a ∈ tr.aux, a.key.ClosedN b.nparams := h.base.2.2.1

include h hd hq in
theorem cleanRec : Soulgem.Nested.Clean (nestedTr kp tr b) (auxRecTable b nuser) (b.recName d) := by
  obtain ⟨⟨r1, r2, r3⟩, -, -⟩ := h.base.2.2.2 d hd q hq
  exact ⟨r1, r2, r3⟩

include h hd hq in
theorem cleanCtor : Soulgem.Nested.Clean (nestedTr kp tr b) (auxRecTable b nuser) (iCtor b d q).name := by
  obtain ⟨-, ⟨c1, c2, c3⟩, -⟩ := h.base.2.2.2 d hd q hq
  exact ⟨c1, c2, c3⟩

include h hd hq in
theorem fld : ∀ a < (iCtor b d q).fields.length,
    tr.restoreBody (auxRecTable b nuser) b.nparams ((iCtor b d q).fields[a]!).ty (b.nparams + a) =
      tr.restoreBody [] b.nparams ((iCtor b d q).fields[a]!).ty (b.nparams + a) := by
  intro a ha
  obtain ⟨-, -, hf⟩ := h.base.2.2.2 d hd q hq
  exact (hf a ha).2

end NestedUserData

structure NestedStage (km : Soulgem.SpecK.KMode) (tr : Translated) (b : SBlock) (nuser : Nat) (E : VEnv) : Prop where
  wB : ∃ env₀, b.WF env₀ ∧ env₀ ≤ E
  uf : ∃ srt, ∀ d q, d < nuser → d < b.ntypes → q < (b.types[d]!).ctors.length →
    CtorFacts E (userView tr b nuser srt) d q
  consts : ∀ x ∈ nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts km.prof tr b nuser,
    E.constants x.1 = some x.2 ∧ x.2.WF E

section UserSound
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
  {km : Soulgem.SpecK.KMode} {tr : Translated} {b : SBlock} {nuser : Nat} (hD : NestedUserData km.prof tr b nuser)
  (hlarge : b.large = true)
  {d q : Nat} (hd : d < nuser) (hq : q < (b.types[d]!).ctors.length)
include henv hΓ₀ hD hlarge hd hq

theorem userRule_sound (hP : P.Mono)
    (hPT : ∀ O ls, P O (b.types[d]!).name ls = userRows km.prof tr b nuser (auxRecTable b nuser) K O (b.types[d]!).name ls)
    (hPC : ∀ O ls, P O (iCtor b d q).name ls = userRows km.prof tr b nuser (auxRecTable b nuser) K O (iCtor b d q).name ls)
    (hPR : ∀ O ls, P O (b.recName d) ls = userRows km.prof tr b nuser (auxRecTable b nuser) K O (b.recName d) ls)
    (hEta : ¬K.etaT (b.types[d]!).name)
    {E : VEnv} (hS : NestedStage km tr b nuser E) (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hEK : E ≤ K.env) {df : VDefEq} (hdf : K.env.defeqs df) (hwf : df.WF E)
    (hdfe : df = restoredIota km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q) :
    DefeqSound K (rowO K P) df := by
  have hdb : d < b.ntypes := by have := hD.members.2; omega
  have hN := UNames.of_nodup (by have := hD.members.2; omega) hD.names
  obtain ⟨srt, hUF⟩ := hS.uf
  obtain ⟨env₀, hwB, -⟩ := hS.wB
  have hCF : CtorFacts E (userView tr b nuser srt) d q := hUF d q hd hdb hq
  have hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length :=
    (hwB.syn.ctors d hdb _ (iCtor_mem hq)).idx_len
  have hnz := level_nz_of_large (by have := hD.members; omega) hlarge
  have hlg := userView_largeK (kp := km.prof) (tr := tr) (nuser := nuser) (srt := srt) hnz hlarge
  have hp := userRuleP_wf (kp := km.prof) (tr := nestedTr km.prof tr b) (ar := auxRecTable b nuser) b d q hdb hidx
  have hdfp : df = (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).df := by
    rw [hdfe]; exact restoredIota_user _ _ b hdb (hD.cleanRec hd hq) (hD.cleanCtor hd hq)
  subst hdfp
  have hu : nuser ≤ b.ntypes := by have := hD.members.2; omega
  have hmem : userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q ∈ userRules km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d :=
    List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩
  have hnd : ((userRules km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d).map (·.ctorC)).Nodup := by
    simp only [userRules, List.map_map]
    exact List.pairwise_map.2 (List.nodup_range.imp_of_mem fun hx hy hne h =>
      hne (hN.ctor_inj hd hd hdb hdb (List.mem_range.1 hx) (List.mem_range.1 hy) h).2)
  have hsame : ∀ p' ∈ userRules km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d,
      p'.pre = (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).pre ∧
      p'.nidx = (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).nidx := by
    intro p' hp'
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 hp'
    exact ⟨rfl, rfl⟩
  have hCq : ∀ O ls, P O (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).ctorC ls =
      ctorRowG (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).ctorI
        (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).ctorC
        (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).introPar.length
        (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).nf ls := by
    intro O ls
    show P O (iCtor b d q).name ls = ctorRowG (b.types[d]!).name (iCtor b d q).name
      (Spec.vars (b.pre + (iCtor b d q).fields.length) 0 b.nparams).length (iCtor b d q).fields.length ls
    rw [hPC, userRows_ctor hN hu hd hdb hq]
    simp [Spec.vars]
  have hR : ∀ O ls, P O (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).recC ls =
      recRowP K (userRules km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d) O ls := by
    intro O ls
    show P O (b.recName d) ls = _
    rw [hPR, userRows_rec hN hu hd hdb]
  have hcR : E.constants (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).recC =
      some ⟨(userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).uvars,
        Soulgem.forallTel (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).recTel
          (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).recRes⟩ := by
    have hx : (b.recName d, (⟨b.recUvars km.prof,
        (nestedTr km.prof tr b).restore (auxRecTable b nuser) b.nparams (b.recType km.prof d)⟩ : VConstant)) ∈
        nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts km.prof tr b nuser := by
      refine List.mem_append_right _ ?_
      unfold nRecConsts nestedRecs
      simp only [List.mem_map]
      exact ⟨_, ⟨d, List.mem_range.2 hdb, rfl⟩, by simp [hd]; rfl⟩
    have := (hS.consts _ hx).1
    rw [userRuleP_recType (nestedTr km.prof tr b) (auxRecTable b nuser) b d q] at this
    exact this
  have hfl := userView_fields_length (tr := tr) (srt := srt) (nuser := nuser) hd hdb hq
  have hbl : (userView tr b nuser srt).blockLevels km.prof = b.blockLevels km.prof := by unfold SBlock.blockLevels; rw [hlg]; rfl
  have hnT : ((userView tr b nuser srt).types[d]!).name = (b.types[d]!).name := by rw [userView_type hd hdb]
  have hnC : (iCtor (userView tr b nuser srt) d q).name = (iCtor b d q).name := by
    rw [userView_iCtor hd hdb hq]; rfl
  have hcT : K.env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩ := by
    have hx : ((b.types[d]!).name, (⟨b.uvars, (b.types[d]!).type⟩ : VConstant)) ∈
        nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts km.prof tr b nuser := by
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      unfold nTypeConsts
      refine List.mem_map.2 ⟨b.types[d]!, ?_, rfl⟩
      rw [getElem!_pos b.types d hdb]
      exact List.mem_iff_getElem.2 ⟨d, by simp [SBlock.ntypes] at hdb ⊢; omega, List.getElem_take⟩
    exact hEK.1 (hS.consts _ hx).1
  have hcC : K.env.constants (iCtor b d q).name = some ⟨b.uvars, tr.restore [] b.nparams (iCtor b d q).type⟩ := by
    have hx : ((iCtor b d q).name, (⟨b.uvars, tr.restore [] b.nparams (iCtor b d q).type⟩ : VConstant)) ∈
        nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts km.prof tr b nuser := by
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      unfold nCtorConsts
      refine List.mem_map.2 ⟨iCtor b d q, ?_, rfl⟩
      refine List.mem_flatMap.2 ⟨b.types[d]!, ?_, iCtor_mem hq⟩
      rw [getElem!_pos b.types d hdb]
      exact List.mem_iff_getElem.2 ⟨d, by simp [SBlock.ntypes] at hdb ⊢; omega, List.getElem_take⟩
    exact hEK.1 (hS.consts _ hx).1
  have hchain : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF K.U) →
      ls.length = (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).uvars →
      ∀ {es σ' ρ'}, TelRaw K (rowO K P)
        ((userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).tel.map (VExpr.instL ls)) .id ρnil es σ' ρ' →
        Obs K (rowO K P) ((userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).intro.instL ls) σ' ρ'
          (mkChain (es.drop (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).pre)
            (.cnil (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).ctorI
              (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).ctorC
              ((userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).ctorLs.map (VLevel.inst ls)))) := by
    intro ls hls hlen es σ' ρ' htel
    have key := intro_chainG henv hΓ₀ hP (userRuleP_shape hd hdb hq hD.keys (hD.fld hd hq) hlg)
      (fun O ls => by
        rw [hnT, hPT, userRows_type hN hu hd hdb]; exact (typeRow_srt K hd hdb O ls).symm)
      (fun O ls => by rw [hnC, hPC, userRows_ctor hN hu hd hdb hq, ← ctorRow_userView hd hdb hq])
      (by rw [userView_type hd hdb]; exact hcT) (by rw [userView_iCtor hd hdb hq]; exact hcC) hE hv hCF
      (by rw [userView_iCtor hd hdb hq, userView_type hd hdb]; simpa [restoreCtorU] using hidx) hls
      (inst_ne_zero hnz _) htel (fun h => absurd (by rw [hnT] at h; exact h) hEta) (fun h => absurd (by rw [hnT] at h; exact h) hEta)
    have eI : (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).intro =
        appN (.const (iCtor (userView tr b nuser srt) d q).name ((userView tr b nuser srt).blockLevels km.prof))
          (Spec.vars ((userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).pre +
              (iCtor (userView tr b nuser srt) d q).fields.length) 0 (userView tr b nuser srt).nparams ++
            Spec.vars ((userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).pre +
              (iCtor (userView tr b nuser srt) d q).fields.length)
              (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).pre
              (iCtor (userView tr b nuser srt) d q).fields.length) := by
      rw [hbl, hnC, hfl]; rfl
    rw [eI]
    have eC : (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).ctorLs.map (VLevel.inst ls) =
        blockLs km.prof (userView tr b nuser srt) ls := by rw [blockLs, hbl]; rfl
    rw [show (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).ctorLs.map (VLevel.inst ls) = _ from eC,
      show (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).ctorI = _ from hnT.symm,
      show (userRuleP km.prof (nestedTr km.prof tr b) (auxRecTable b nuser) b d q).ctorC = _ from hnC.symm]
    exact Down.self key
  intro E'
  exact iota_soundP henv hΓ₀ hP hp hmem hnd hsame hCq hR hE hI hv hcR hchain hEK hwf hdf

end UserSound
end Lean4Lean.VEnv.Glued
#print axioms Lean4Lean.VEnv.Glued.userRule_sound
