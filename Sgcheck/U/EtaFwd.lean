import Sgcheck.U.EtaRow

/-! # M2 forward: the row's fields are the rule's (layer 6, part 2)

A recursor row of an η block (M2) states its field entries as the projections of its major. Against the ι rule's
entries at the same parameters and major, the fields agree up to conversion (strong induction on the field index),
which is the fit `iota_fwd_tail` needs. -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor}

theorem entσ_snoc (l : List (VExpr × VExpr × List Tok)) (x : VExpr × VExpr × List Tok) :
    entσ .id (l ++ [x]) = (entσ .id l).cons x.2.1 := by
  rw [entσ_append]; rfl

section Pair
variable {K : Base} {E : VEnv}

/-- Two lists of ι-telescope entries, the parameters' and the first `a` fields' related by `TmEq` at the first list's
types, are a pair of substitutions of the declared fields' context. -/
theorem entriesPair (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaBase E b c) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) {O : Oracle}
    {er es : List (VExpr × VExpr × List Tok)} {σ1 σ2 : VExpr.Subst} {ρ1 ρ2 : SEnv}
    (hr : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil er σ1 ρ1)
    (he : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil es σ2 ρ2)
    (hP : ∀ i < b.nparams, TmEq K (er[i]!).1 (er[i]!).2.1 (es[i]!).2.1) {a : Nat} (ha : a ≤ c.fields.length)
    (hF : ∀ k < a, TmEq K (er[b.nparams + 2 + k]!).1 (er[b.nparams + 2 + k]!).2.1 (es[b.nparams + 2 + k]!).2.1) :
    Ctx.SubstEq K.env K.U K.Γ (entσ .id (er.take b.nparams ++ (er.drop (b.nparams + 2)).take a))
      (entσ .id (es.take b.nparams ++ (es.drop (b.nparams + 2)).take a))
      ((b.fieldCtx c a).map (VExpr.instL (blockLs b ls))) := by
  have hlsB := blockLs_wf (b := b) hls
  have hlr := es_length_eta H.facts H.hc hr
  have hle' := es_length_eta H.facts H.hc he
  -- the parameters
  have WP : ∀ i ≤ b.nparams, Ctx.SubstEq K.env K.U K.Γ (entσ .id (er.take i)) (entσ .id (es.take i))
      ((b.params.take i).reverse.map (VExpr.instL (blockLs b ls))) := by
    intro i
    induction i with
    | zero => intro _; simp only [List.take_zero, List.reverse_nil, List.map_nil]; exact .nil
    | succ i ih =>
      intro hi
      have hW := ih (by omega)
      have hil : i < b.params.length := by simp [nparams] at hi; omega
      have hier : i < er.length := by omega
      have hies : i < es.length := by omega
      have hP' := H.hP i (by omega)
      have e : (b.params.take (i + 1)).reverse = b.params[i]! :: (b.params.take i).reverse := by
        rw [List.take_succ, List.getElem?_eq_getElem hil, getElem!_pos b.params i hil]; simp
      rw [e, List.map_cons, entσ_take_succ er hier, entσ_take_succ es hies]
      obtain ⟨u, hu⟩ := hP'.1
      refine .cons (u := u.inst (blockLs b ls)) hW (((hu.instL hlsB).mono hle)) ?_
      · have htyp := TelRaw.entry_typed hr i hier
        have hty := TelRaw.entry_type hr i hier (by simp [iotaTel_eta H.facts H.hc, preTel_len_eta H.hc]; omega)
        rw [tel_param H.facts H.hc ls (by omega) (by simp [iotaTel_eta H.facts H.hc, preTel_len_eta H.hc]; omega)] at hty
        obtain ⟨v, hv⟩ := hP'.2
        have hconv := substK hKo hΓ₀ hle hlsB hv hW.left
        have hq := hP i (by omega)
        rw [getElem!_pos er i hier, getElem!_pos es i hies] at hq
        have hh : K.env.IsDefEq K.U K.Γ (er[i]'hier).2.1 (es[i]'hies).2.1 (er[i]'hier).1 := by
          rcases hq with hq | hq
          · rw [hq]; rw [hq] at htyp; exact htyp
          · exact hq
        rw [hty] at hh
        simp only [getElem!_pos b.params i hil] at hconv hh ⊢
        exact .defeqDF hconv.symm hh
  -- the fields
  have WF : ∀ a ≤ c.fields.length, (∀ k < a, TmEq K (er[b.nparams + 2 + k]!).1 (er[b.nparams + 2 + k]!).2.1
        (es[b.nparams + 2 + k]!).2.1) →
      Ctx.SubstEq K.env K.U K.Γ (entσ .id (er.take b.nparams ++ (er.drop (b.nparams + 2)).take a))
      (entσ .id (es.take b.nparams ++ (es.drop (b.nparams + 2)).take a))
      ((b.fieldCtx c a).map (VExpr.instL (blockLs b ls))) := by
    intro a
    induction a with
    | zero =>
      intro _ _
      have := WP b.nparams (Nat.le_refl _)
      simpa [fieldCtx, List.take_of_length_le (show b.params.length ≤ b.nparams by simp [nparams])] using this
    | succ a ih =>
      intro ha hFa
      have ha' : a < c.fields.length := by omega
      have hW := ih (by omega) (fun k hk => hFa k (by omega))
      have hesr : b.nparams + 2 + a < er.length := by omega
      have hese : b.nparams + 2 + a < es.length := by omega
      have hdropr : a < (er.drop (b.nparams + 2)).length := by rw [List.length_drop]; omega
      have hdrope : a < (es.drop (b.nparams + 2)).length := by rw [List.length_drop]; omega
      have e1 : ∀ (l : List (VExpr × VExpr × List Tok)) (hl : b.nparams + 2 + a < l.length),
          l.take b.nparams ++ (l.drop (b.nparams + 2)).take (a + 1) =
          (l.take b.nparams ++ (l.drop (b.nparams + 2)).take a) ++ [l[b.nparams + 2 + a]] := by
        intro l hl
        rw [List.take_succ, List.getElem?_eq_getElem (by simp; omega), Option.toList_some, List.getElem_drop]
        simp
      rw [fieldCtx_succ b c ha', List.map_cons, e1 er hesr, e1 es hese, entσ_snoc, entσ_snoc]
      refine .cons (u := ((c.fields[a]!).sort).inst (blockLs b ls)) hW
        (((H.hFt a ha').1.instL hlsB).mono hle) ?_
      have htyp := TelRaw.entry_typed hr (b.nparams + 2 + a) hesr
      have hty := entry_field_type H.facts H.hc hr ha'
      have hq := hFa a (by omega)
      rw [getElem!_pos er _ hesr, getElem!_pos es _ hese] at hq
      have hh : K.env.IsDefEq K.U K.Γ (er[b.nparams + 2 + a]'hesr).2.1 (es[b.nparams + 2 + a]'hese).2.1
          (er[b.nparams + 2 + a]'hesr).1 := by
        rcases hq with hq | hq
        · rw [hq] at htyp ⊢; exact htyp
        · exact hq
      rw [hty] at hh
      exact hh
  exact WF a ha hF

end Pair


section Types
variable {K : Base} {E : VEnv}

/-- The parameter entries read through the declared context's substitution `tau`, past the `nf` field variables. -/
theorem tau_param {es : List (VExpr × VExpr × List Tok)} (hes : es.length = b.nparams + 2 + c.fields.length) {j : Nat}
    (hj : j < b.nparams) :
    entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)) (j + c.fields.length) =
      entσ .id (es.take b.nparams) j := by
  have hl : (es.take b.nparams ++ es.drop (b.nparams + 2)).length = b.nparams + c.fields.length := tau_len hes
  have hl2 : (es.take b.nparams).length = b.nparams := by simp; omega
  rw [entσ_apply, entσ_apply, dif_pos (by omega), dif_pos (by omega)]
  simp only [List.getElem_reverse]
  rw [List.getElem_append_left (by simp; omega)]
  congr 2
  have e : (es.take b.nparams ++ es.drop (b.nparams + 2)).length - 1 - (j + c.fields.length) =
      (es.take b.nparams).length - 1 - j := by omega
  simp only [e]

/-- The declared field type under the projections of the major, read at the rule's entries: the `(n+1)`-form
(parameters and major) and the `τ`-form (the declared fields' context) agree. -/
theorem fieldTy_tau {E : VEnv} (H : EtaEnv E b c) (ls : List VLevel) {es : List (VExpr × VExpr × List Tok)}
    (hctx : CtxOK E b b.params.reverse b.nparams)
    (hes : es.length = b.nparams + 2 + c.fields.length) {a : Nat} (ha : a < c.fields.length) :
    (((c.fields[a]!).ty.subst (b.rhoH c (b.nparams + 1) (var (b.nparams + 1) b.nparams) a)).instL (blockLs b ls)).subst
        ((entσ .id (es.take b.nparams)).cons (b.mkA c ls es)) =
      (((c.fields[a]!).ty.subst (b.rhoH c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a)).instL
        (blockLs b ls)).subst (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2))) := by
  rw [instL_subst_subst, instL_subst_subst]
  refine subst_congr_closed (H.facts.fclosed a ha).instL fun k hk => ?_
  by_cases hka : k < a
  · simp only [rhoH, if_pos hka]
    exact (projVM_tau H hctx ls hes (a := a - 1 - k) (by omega)).symm
  · simp only [rhoH, if_neg hka]
    have hk' : k - a < b.nparams := by
      have := (H.facts.fclosed a ha).instL (ls := blockLs b ls)
      omega
    show ((VExpr.bvar _).instL _).subst ((entσ .id (es.take b.nparams)).cons (b.mkA c ls es)) = _
    simp only [VExpr.instL, VExpr.subst]
    rw [show k - a + (b.nparams + 1 - b.nparams) = (k - a) + 1 by omega,
      show k - a + (b.nparams + c.fields.length - b.nparams) = (k - a) + c.fields.length by omega,
      tau_param hes hk']
    rfl

end Types

section Major
variable {K : Base} {E : VEnv}

/-- The constructor applied to the declared fields' variables is typed in the declared fields' context. -/
theorem mkRaw_typed (H : EtaEnv E b c) (h : CtxOK E b b.params.reverse b.nparams) :
    E.HasType b.uvars (b.fieldCtx c c.fields.length) (b.mkTm c b.nparams) (b.Sd (b.nparams + c.fields.length)) := by
  have hlen : (vars (b.nparams + c.fields.length) b.nparams c.fields.length).length = c.fields.length := by
    simp [vars]
  refine ctorApp_typed H.toEtaBase H.ctorFacts H.ctorC (phiRaw_ok H.toEtaBase h).1 _ hlen fun a' h' => ?_
  rw [tsub_f H.facts rfl (Nat.le_refl _) h', vars_getElem _ _ _ _ _]
  exact fieldVarRaw H.toEtaBase h'

theorem blockLs_equiv {ls ls0 : List VLevel} (e0 : List.Forall₂ (· ≈ ·) ls0 ls) :
    List.Forall₂ (· ≈ ·) (blockLs b ls0) (blockLs b ls) := by
  unfold blockLs
  induction b.blockLevels with
  | nil => exact .nil
  | cons l ls' ih => exact .cons (VLevel.inst_congr (show l ≈ l from rfl) e0) ih

/-- The major's type at the rule's entries: the block's type former applied to the parameters. -/
theorem Sd_tau (ls : List VLevel) {es : List (VExpr × VExpr × List Tok)}
    (hes : es.length = b.nparams + 2 + c.fields.length) :
    ((b.Sd (b.nparams + c.fields.length)).instL (blockLs b ls)).subst
        (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2))) =
      ((b.Sd b.nparams).instL (blockLs b ls)).subst (entσ .id (es.take b.nparams)) := by
  unfold SBlock.Sd
  rw [spec_appN_eq, Glued.instL_appN, Glued.subst_appN, spec_appN_eq, Glued.instL_appN, Glued.subst_appN]
  congr 1
  apply List.ext_getElem (by simp [vars])
  intro i h1 h2
  have hi : i < b.nparams := by simpa [vars] using h1
  simp only [List.getElem_map, vars_getElem, Nat.zero_add]
  have hτ := tau_len (b := b) (c := c) hes
  have hv1 := var_entσ (es := es.take b.nparams ++ es.drop (b.nparams + 2)) (L := i) (by omega) .id
  have hv2 := var_entσ (es := es.take b.nparams) (L := i) (by simp; omega) .id
  simp only [var, hτ] at hv1
  simp only [var, List.length_take, Nat.min_eq_left (show b.nparams ≤ es.length by omega)] at hv2
  show ((VExpr.bvar _).instL _).subst _ = ((VExpr.bvar _).instL _).subst _
  simp only [VExpr.instL]
  rw [hv1, hv2, List.getElem_append_left (by simp; omega)]

end Major

section Conv
variable {K : Base} {E : VEnv}

/-- The constructor application at equivalent levels: the rule's entries at `ls0` against `ls` (same terms). -/
theorem mkA_lvl (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls ls0 : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) (hls0 : ∀ l ∈ ls0, l.WF K.U) (e0 : List.Forall₂ (· ≈ ·) ls0 ls) {O : Oracle}
    {es es0 : List (VExpr × VExpr × List Tok)} {σ σ0 : VExpr.Subst} {ρ ρ0 : SEnv}
    (he : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil es σ ρ)
    (he0 : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls0)) .id ρnil es0 σ0 ρ0)
    (hsame : entσ .id (es0.take b.nparams ++ es0.drop (b.nparams + 2)) =
      entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2))) :
    K.env.IsDefEq K.U K.Γ (b.mkA c ls0 es0) (b.mkA c ls es)
      (((b.Sd b.nparams).instL (blockLs b ls0)).subst (entσ .id (es0.take b.nparams))) := by
  have W := entriesW hKo hΓ₀ hle H.toEtaBase hls0 he0
  have h1 := IsDefEq.instL_r H.ordered (fieldCtx_ok H.toEtaBase _ (Nat.le_refl _)) (blockLs_wf (b := b) hls0)
    (blockLs_wf (b := b) hls) (blockLs_equiv e0) (mkRaw_typed H hctx)
  have h2 := (h1.mono hle).substDF hKo W.wf hΓ₀ W
  rw [Sd_tau ls0 (es_length_eta H.facts H.hc he0)] at h2
  unfold mkA
  rw [← hsame]
  exact h2

/-- The field's type under the major's projections, at the rule's entries, is the entry's type. -/
theorem fieldTy_conv (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {O : Oracle} {es : List (VExpr × VExpr × List Tok)} {σ' : VExpr.Subst} {ρ' : SEnv}
    (htel : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil es σ' ρ') {a : Nat} (ha : a < c.fields.length) :
    ∃ u, K.env.IsDefEq K.U K.Γ
      ((((c.fields[a]!).ty.subst (b.rhoH c (b.nparams + 1) (var (b.nparams + 1) b.nparams) a)).instL
        (blockLs b ls)).subst ((entσ .id (es.take b.nparams)).cons (b.mkA c ls es)))
      (es[b.nparams + 2 + a]'(by rw [es_length_eta H.facts H.hc htel]; omega)).1 (.sort u) := by
  have hes := es_length_eta H.facts H.hc htel
  have hlsB := blockLs_wf (b := b) hls
  have W := entriesW hKo hΓ₀ hle H.toEtaBase hls htel
  have hconv := substK hKo hΓ₀ hle hlsB (H.hFt a ha).1 (projPair_K hKo hΓ₀ hle hlsB H hctx W (a := a) (by omega))
  rw [psiA_tau ls hes (by omega), ← entry_field_type H.facts H.hc htel ha] at hconv
  have eT := instL_subst_subst (blockLs b ls) (c.fields[a]!).ty
    (b.rhoH c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a)
    (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))
  rw [← eT, ← fieldTy_tau H ls hctx hes ha] at hconv
  exact ⟨_, hconv⟩

end Conv

section Core
variable {K : Base} {E : VEnv}

theorem fieldAt_rhoH {d : Nat} (F : EtaFacts b c) (hd : b.nparams ≤ d) (y : VExpr) {a : Nat}
    (ha : a < c.fields.length) :
    b.fieldAt c d y a = (c.fields[a]!).ty.subst (b.rhoH c d y a) := by
  rw [fieldAt_eq d a (F.fclosed a ha) y, subst_rhoG_eq_rhoH hd y (F.fclosed a ha)]

/-- M2 forward, the fields: a row's field entries, each convertible to the projection of its major, which is
convertible to the constructor of the rule's entries, are convertible to the rule's field entries. Strong induction on
the field index: the types of the earlier fields line up through the earlier conversions. -/
theorem m2_fields (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {O : Oracle} {er es : List (VExpr × VExpr × List Tok)} {σ1 σ2 : VExpr.Subst} {ρ1 ρ2 : SEnv}
    (hr : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil er σ1 ρ1)
    (he : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil es σ2 ρ2)
    (hP : ∀ i < b.nparams, TmEq K (er[i]!).1 (er[i]!).2.1 (es[i]!).2.1) {mj : VExpr}
    (hmj : K.env.IsDefEq K.U K.Γ mj (b.mkA c ls es) (((b.Sd b.nparams).instL (blockLs b ls)).subst
      (entσ .id (er.take b.nparams))))
    (hb : ∀ a < c.fields.length, TmEq K (er[b.nparams + 2 + a]!).1 (er[b.nparams + 2 + a]!).2.1
      (((b.projB c a).instL (blockLs b ls)).subst ((entσ .id (er.take b.nparams)).cons mj))) :
    ∀ a < c.fields.length, TmEq K (er[b.nparams + 2 + a]!).1 (er[b.nparams + 2 + a]!).2.1
      (es[b.nparams + 2 + a]!).2.1 := by
  have hlsB := blockLs_wf (b := b) hls
  have hlr := es_length_eta H.facts H.hc hr
  have hle' := es_length_eta H.facts H.hc he
  obtain ⟨hcons, hz⟩ := ctxOK_cons H.toEtaBase hctx
  obtain ⟨uS, huS⟩ := hctx.2.2
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro ha
    have hesr : b.nparams + 2 + a < er.length := by omega
    have hese : b.nparams + 2 + a < es.length := by omega
    have hF := fun k hk => ih k hk (by omega)
    have Wa := entriesPair hKo hΓ₀ hle H.toEtaBase hls hr he hP (a := a) (by omega) hF
    have W0 := entriesPair hKo hΓ₀ hle H.toEtaBase hls hr he hP (a := 0) (by omega) (fun k hk => absurd hk (by omega))
    simp only [fieldCtx, List.take_zero, List.map_nil, List.append_nil,
    ] at W0
    -- the pair of substitutions of the parameters and the major
    have Wm : Ctx.SubstEq K.env K.U K.Γ ((entσ .id (er.take b.nparams)).cons mj)
        ((entσ .id (es.take b.nparams)).cons (b.mkA c ls es))
        ((b.Sd b.nparams :: b.params.reverse).map (VExpr.instL (blockLs b ls))) :=
      .cons (u := uS.inst (blockLs b ls)) W0 ((huS.instL hlsB).mono hle) hmj
    -- the projection typed, read at the pair
    have hty := projVM0_typedE H hcons.1 hcons.2.1 hz ha
    have hr1 := substK hKo hΓ₀ hle hlsB hty Wm
    have hTy := (hty.isType H.ordered hcons.2.1)
    obtain ⟨uT, hT⟩ := hTy
    have hTT := substK hKo hΓ₀ hle hlsB hT Wm
    rw [fieldAt_rhoH H.facts (Nat.le_succ _) _ ha] at hr1 hTT
    -- the types: Dr ~ De, Te ~ De
    obtain ⟨u1, hC1⟩ := fieldTy_conv hKo hΓ₀ hle H hctx hls he ha
    have hDD := substK hKo hΓ₀ hle hlsB (H.hFt a ha).1 Wa
    rw [← entry_field_type H.facts H.hc hr ha, ← entry_field_type H.facts H.hc he ha] at hDD
    -- the rule's iota instance
    have hi := iotaK hKo hΓ₀ hle H hctx hls he ha
    have t1 : TyEq K K.Γ _ _ := .inr (.one hTT)
    have t2 : TyEq K K.Γ _ _ := .inr (.one hC1)
    have t3 : TyEq K K.Γ _ _ := .inr (.one hDD.symm)
    have e1 := TyEq.trans t1 (TyEq.trans t2 t3)
    have e2 := TyEq.symm e1
    have key := e1.defeq (hr1.trans (TyEq.defeq (TyEq.trans t2.symm t1.symm) hi))
    rcases hb a ha with h | h
    · rw [getElem!_pos er _ hesr] at h ⊢
      rw [getElem!_pos es _ hese]
      exact .inr (by rw [h]; exact key)
    · rw [getElem!_pos er _ hesr] at h ⊢
      rw [getElem!_pos es _ hese]
      exact .inr (h.trans key)

end Core

section Wrap
variable {K : Base} {E : VEnv}

/-- `m2_fields` for a row's entries given as the shared prefix `esPre` and the field entries `fE`. -/
theorem m2_row (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {O : Oracle} {esPre fE es : List (VExpr × VExpr × List Tok)} {σ1 σ2 : VExpr.Subst} {ρ1 ρ2 : SEnv}
    (hlP : esPre.length = b.nparams + 2)
    (hr : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil (esPre ++ fE) σ1 ρ1)
    (he : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil es σ2 ρ2)
    (hP : ∀ i < b.nparams, TmEq K (esPre[i]!).1 (esPre[i]!).2.1 (es[i]!).2.1) {mj : VExpr}
    (hmj : K.env.IsDefEq K.U K.Γ mj (b.mkA c ls es) (((b.Sd b.nparams).instL (blockLs b ls)).subst
      (entσ .id (esPre.take b.nparams))))
    (hb : ∀ a < c.fields.length, TmEq K (fE[a]!).1 (fE[a]!).2.1
      (((b.projB c a).instL (blockLs b ls)).subst ((entσ .id (esPre.take b.nparams)).cons mj))) :
    ∀ a < c.fields.length, TmEq K (fE[a]!).1 (fE[a]!).2.1 (es[b.nparams + 2 + a]!).2.1 := by
  have hlr := es_length_eta H.facts H.hc hr
  have hfl : fE.length = c.fields.length := by simp at hlr; omega
  have hn : b.nparams ≤ esPre.length := by omega
  have L1 : (esPre ++ fE).take b.nparams = esPre.take b.nparams := List.take_append_of_le_length hn
  have L2 : ∀ i < b.nparams, (esPre ++ fE)[i]! = esPre[i]! := fun i hi => by
    rw [getElem!_pos (esPre ++ fE) i (by simp; omega), getElem!_pos esPre i (by omega), List.getElem_append_left]
  have L3 : ∀ a < c.fields.length, (esPre ++ fE)[b.nparams + 2 + a]! = fE[a]! := fun a ha => by
    rw [getElem!_pos (esPre ++ fE) _ (by simp; omega), getElem!_pos fE a (by omega),
      List.getElem_append_right (by omega)]
    simp only [hlP, Nat.add_sub_cancel_left]
  have := m2_fields hKo hΓ₀ hle H hctx hls hr he (fun i hi => by rw [L2 i hi]; exact hP i hi)
    (mj := mj) (by rw [L1]; exact hmj) (fun a ha => by rw [L3 a ha, L1]; exact hb a ha)
  intro a ha
  have := this a ha
  rwa [L3 a ha] at this

end Wrap

section Major2
variable {K : Base} {E : VEnv}

theorem f2_take {α β : Type} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β} (n : Nat),
    List.Forall₂ R l1 l2 → List.Forall₂ R (l1.take n) (l2.take n)
  | _, _, 0, _ => .nil
  | _, _, _ + 1, .nil => .nil
  | _, _, n + 1, .cons h t => .cons h (f2_take n t)

theorem f2_drop {α β : Type} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β} (n : Nat),
    List.Forall₂ R l1 l2 → List.Forall₂ R (l1.drop n) (l2.drop n)
  | _, _, 0, h => h
  | _, _, _ + 1, .nil => .nil
  | _, _, n + 1, .cons _ t => f2_drop n t

theorem entσ_f2 : ∀ {l1 l2 : List (VExpr × VExpr × List Tok)} (σ : VExpr.Subst),
    List.Forall₂ (fun a b => a.2.1 = b.2.1) l1 l2 → entσ σ l1 = entσ σ l2
  | _, _, _, .nil => rfl
  | _, _, σ, .cons h t => by
    show entσ (σ.cons _) _ = entσ (σ.cons _) _
    rw [h]; exact entσ_f2 _ t

/-- The rule's entries at `ls0` against the same terms at `ls` have the same declared-context substitution. -/
theorem tau_f2 {es es0 : List (VExpr × VExpr × List Tok)}
    (hsame : List.Forall₂ (fun e0 e => e0.2 = e.2) es0 es) :
    entσ .id (es0.take b.nparams ++ es0.drop (b.nparams + 2)) =
      entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)) :=
  entσ_f2 _ (forall₂_append_intro (f2_take _ (forall₂_imp (fun _ _ h => by rw [h]) hsame))
    (f2_drop _ (forall₂_imp (fun _ _ h => by rw [h]) hsame)))

/-- The row's major is convertible to the rule's constructor application at the rule's entries at the row's levels. -/
theorem m2_major (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls ls0 : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) (hls0 : ∀ l ∈ ls0, l.WF K.U) (e0 : List.Forall₂ (· ≈ ·) ls0 ls) {O : Oracle}
    {esPre fE es es0 : List (VExpr × VExpr × List Tok)} {σ1 σ2 σ3 : VExpr.Subst} {ρ1 ρ2 ρ3 : SEnv}
    (hr : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls0)) .id ρnil (esPre ++ fE) σ1 ρ1)
    (he : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls)) .id ρnil es σ2 ρ2)
    (he0 : TelRaw K O ((iotaTel b 0 0).map (VExpr.instL ls0)) .id ρnil es0 σ3 ρ3)
    (hsame : List.Forall₂ (fun e0 e => e0.2 = e.2) es0 es)
    (hlP : esPre.length = b.nparams + 2)
    (hP : ∀ i < b.nparams, TmEq K (esPre[i]!).1 (esPre[i]!).2.1 (es0[i]!).2.1) {maj : VExpr × VExpr × List Tok}
    (hmajT : K.env.HasType K.U K.Γ maj.2.1 maj.1)
    (hmajC : TyEq K K.Γ maj.1 (((b.Sd b.nparams).instL (blockLs b ls0)).subst (entσ .id (esPre.take b.nparams))))
    (hmaj : TmEq K maj.1 maj.2.1 (b.mkA c ls es)) :
    K.env.IsDefEq K.U K.Γ maj.2.1 (b.mkA c ls0 es0) (((b.Sd b.nparams).instL (blockLs b ls0)).subst
      (entσ .id (esPre.take b.nparams))) := by
  have hlsB0 := blockLs_wf (b := b) hls0
  have hlr := es_length_eta H.facts H.hc hr
  have hn : b.nparams ≤ esPre.length := by omega
  have L2 : ∀ i < b.nparams, (esPre ++ fE)[i]! = esPre[i]! := fun i hi => by
    rw [getElem!_pos (esPre ++ fE) i (by simp; omega), getElem!_pos esPre i (by omega), List.getElem_append_left]
  have W0 := entriesPair hKo hΓ₀ hle H.toEtaBase hls0 hr he0 (fun i hi => by rw [L2 i hi]; exact hP i hi)
    (a := 0) (by omega) (fun k hk => absurd hk (by omega))
  simp only [fieldCtx, List.take_zero, List.map_nil, List.append_nil] at W0
  rw [List.take_append_of_le_length hn] at W0
  have h1 : K.env.IsDefEq K.U K.Γ maj.2.1 (b.mkA c ls es) maj.1 := by
    rcases hmaj with h | h
    · rw [← h]; exact hmajT
    · exact h
  have h2 := hmajC.defeq h1
  have hl := mkA_lvl hKo hΓ₀ hle H hctx hls hls0 e0 he he0 (tau_f2 hsame)
  obtain ⟨uS, huS⟩ := hctx.2.2
  have hSS := substK hKo hΓ₀ hle hlsB0 huS W0
  have t1 : TyEq K K.Γ _ _ := .inr (.one hSS)
  exact h2.trans (t1.symm.defeq hl.symm)

end Major2

/-- The block's type `n` is an η type in `env`: the environment holds the block's η rule, and some earlier stage
carries the η facts (`EtaEnv`) its rows read. -/
def EtaIn (b : SBlock) (env : VEnv) (n : Name) : Prop :=
  ∃ c, b.etaCtor? = some c ∧ n = (b.types[0]!).name ∧ (∃ rS, b.etaRuleS = some rS ∧ env.defeqs rS) ∧
    ∃ E, E ≤ env ∧ EtaEnv E b c ∧ CtxOK E b b.params.reverse b.nparams

/-- The η data an η block's rows read: some stage `E` of the model's environment, with the block's η facts
(`EtaEnv`) and its parameter context well-typed. -/
def EtaAt (K : Base) (b : SBlock) : Prop :=
  ∀ c, b.etaCtor? = some c → K.etaT (b.types[0]!).name →
    ∃ E, E ≤ K.env ∧ EtaEnv E b c ∧ CtxOK E b b.params.reverse b.nparams

end SBlock
end Soulgem.Spec
