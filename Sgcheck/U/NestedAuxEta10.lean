import Sgcheck.U.NestedAuxEta9

/-! # η containers, forward direction: the level change of the constructor application -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

theorem indApp_tσ (b : SBlock) {j L : Nat} (ls : List VLevel) {as : List VExpr} (hL : as.length = L)
    (hn : b.nparams ≤ L) :
    ((b.indApp j L []).instL ls).subst (tσ .id as) =
      appN (.const (b.types[j]!).name ((ownLevels b.uvars).map (VLevel.inst ls))) (as.take b.nparams) := by
  subst hL
  unfold SBlock.indApp
  rw [spec_appN_eq, Glued.instL_appN, Glued.subst_appN]
  have hlen : (as.take b.nparams).length = b.nparams := by simp; omega
  congr 1
  apply List.ext_getElem (by simp [vars, hlen])
  intro i h1 h2
  have hi : i < b.nparams := by simpa [vars] using h1
  simp only [List.getElem_map, List.append_nil, List.getElem_take]
  have hv := var_tσ .id (ts := as) (L := i) (by omega)
  have hvg : (vars as.length 0 b.nparams)[i]'(by simpa [vars] using h1) = Spec.var as.length i := by
    simp [vars]
  rw [hvg]
  show ((VExpr.bvar _).instL _).subst _ = _
  simp only [VExpr.instL]
  simp only [Spec.var] at hv ⊢
  exact hv

/-- `hasType_appN_res` with the equality stated at a sort. -/
theorem hasType_appN_res_sort {env : VEnv} (hI : env.InjChain) (henv : env.Ordered) {U : Nat} {Γ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) : ∀ (as tel : List VExpr) (f res : VExpr) (σ : Subst) {R : VExpr},
    as.length = tel.length → env.HasType U Γ (appN f as) R →
    env.HasType U Γ f ((Soulgem.forallTel tel res).subst σ) →
    ∃ u, env.IsDefEq U Γ R (res.subst (tσ σ as)) (.sort u)
  | [], [], f, res, σ, _, _, h, hf => by
    obtain ⟨u, e⟩ := hI.uniq henv hΓ h hf
    exact ⟨u, e⟩
  | [], _ :: _, _, _, _, _, hl, _, _ => absurd hl (by simp)
  | _ :: _, [], _, _, _, _, hl, _, _ => absurd hl (by simp)
  | a :: as, A :: tel, f, res, σ, _, hl, h, hf => by
    obtain ⟨T, hT⟩ := appN_head_typed henv hΓ as (.app f a) h
    obtain ⟨A', B', hf', ha⟩ := HasType.app_inv henv hΓ hT
    obtain ⟨u, e⟩ := hI.uniq henv hΓ hf hf'
    obtain ⟨⟨v, eA⟩, -⟩ := hI.forallE_inv' henv hΓ ⟨_, e⟩
    have ha' : env.HasType U Γ a (A.subst σ) := .defeqDF eA.symm ha
    have hfa : env.HasType U Γ (.app f a) ((Soulgem.forallTel tel res).subst (σ.cons a)) := by
      have := IsDefEq.appDF hf ha'; rwa [inst_subst_lift] at this
    exact hasType_appN_res_sort hI henv hΓ as tel (.app f a) res (σ.cons a) (by simpa using hl) h hfa

section IntroLvl
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- The rule's constructor application at the row's levels is convertible to the same application at the lhs's
levels, at the container's type applied to the key's arguments: the level change `ls0 ≈ ls`. -/
theorem aux_introLvl {p : RuleP} (hp : p.Wf) {bJ : SBlock} {jJ qJ : Nat}
    (hnC : p.ctorC = (iCtor bJ jJ qJ).name)
    (hnp : p.introPar.length = bJ.nparams) (hnf : p.nf = (iCtor bJ jJ qJ).fields.length)
    (hLs : p.ctorLs.length = bJ.uvars) (hid : (iCtor bJ jJ qJ).idx = [])
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E) (hle : E ≤ K.env)
    (hcC : E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩)
    (hF : CtorFacts E bJ jJ qJ)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {ls ls0 : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hls0 : ∀ l ∈ ls0, l.WF K.U)
    (e0 : List.Forall₂ (· ≈ ·) ls0 ls)
    {ls' : List VLevel} (hls'wf : ∀ l ∈ ls', l.WF K.U) (hbl : blockLs bJ ls' = p.ctorLs.map (VLevel.inst ls0))
    {es0 : List (VExpr × VExpr × List Tok)} {σ0 : Subst} {ρ0 : SEnv}
    (htel0 : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls0)) .id ρnil es0 σ0 ρ0) :
    K.env.IsDefEq K.U K.Γ ((p.intro.instL ls0).subst σ0) ((p.intro.instL ls).subst σ0)
      (appN (.const (bJ.types[jJ]!).name (p.ctorLs.map (VLevel.inst ls0)))
        (p.introPar.map fun e => (e.instL ls0).subst σ0)) := by
  have hesl : es0.length = p.pre + p.nf := by
    rw [TelRaw.length_eq htel0, List.length_map]; exact p.tel_length hp
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel0
  let tI := p.tel.map (VExpr.instL ls0)
  let lsJ := p.ctorLs.map (VLevel.inst ls0)
  have hlsJwf : ∀ l ∈ lsJ, l.WF K.U := by
    intro l hl'
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
    exact VLevel.WF.inst hls0
  have hlsJlen : lsJ.length = bJ.uvars := by simp [lsJ, hLs]
  have hTTl := hTT.instL hls0
  have hΓ0 : OnCtx tI.reverse (E.IsType K.U) := by
    have := TelTyped.ctx hTTl trivial
    simpa using this
  -- the poly-level typing of the constructor application and the level change in E
  have hΓP : OnCtx p.tel.reverse (E.IsType p.uvars) := by
    have := TelTyped.ctx hTT trivial
    simpa using this
  have hbP : E.HasType p.uvars p.tel.reverse p.lb p.res := by
    have := TelTyped.body hTT; simpa using this
  rw [RuleP.lb_app] at hbP
  obtain ⟨A_p, B_p, -, hiP⟩ := HasType.app_inv hE hΓP hbP
  have hL := IsDefEq.instL_r hE hΓP hls0 hls e0 hiP
  rw [List.map_reverse] at hL
  let as0 : List VExpr := p.asArgs (p.pre + p.nf) ls0
  have hasl : as0.length = bJ.nparams + (iCtor bJ jJ qJ).fields.length := by
    simp [as0, RuleP.asArgs, hnp, Spec.vars, hnf]
  have hintroE0 : p.intro.instL ls0 = appN (.const (iCtor bJ jJ qJ).name lsJ) as0 := by
    show (appN (.const p.ctorC p.ctorLs) (p.introPar ++ Spec.vars (p.pre + p.nf) p.pre p.nf)).instL ls0 = _
    rw [instL_appN, List.map_append, vars_instL, ← hnC]; rfl
  have hresJ := ctor_type_instL hF ls'
  rw [hbl] at hresJ
  have hc0 : (Soulgem.forallTel (ctorTel bJ jJ qJ ls')
      ((bJ.indApp jJ (bJ.nparams + (iCtor bJ jJ qJ).fields.length) (iCtor bJ jJ qJ).idx).instL lsJ)).ClosedN 0 := by
    have hh : (Soulgem.forallTel (ctorTel bJ jJ qJ ls')
        ((bJ.indApp jJ (bJ.nparams + (iCtor bJ jJ qJ).fields.length) (iCtor bJ jJ qJ).idx).instL (blockLs bJ ls'))).ClosedN 0 := by
      rw [← ctor_type_instL hF ls']; rw [hbl]; exact (hE.closedC hcC).instL
    rwa [hbl] at hh
  have hhead : E.HasType K.U tI.reverse (.const (iCtor bJ jJ qJ).name lsJ)
      ((Soulgem.forallTel (ctorTel bJ jJ qJ ls')
        ((bJ.indApp jJ (bJ.nparams + (iCtor bJ jJ qJ).fields.length) (iCtor bJ jJ qJ).idx).instL lsJ)).subst .id) := by
    rw [subst_id, ← hresJ]; exact HasType.const hcC hlsJwf hlsJlen
  have hty0 : E.HasType K.U tI.reverse (appN (.const (iCtor bJ jJ qJ).name lsJ) as0) (A_p.instL ls0) := by
    rw [← hintroE0]; exact (IsDefEq.hasType hL).1
  obtain ⟨u, hu⟩ := hasType_appN_res_sort hI hE hΓ0 as0 (ctorTel bJ jJ qJ ls') _ _ .id
    (by rw [hasl]; simp [ctorTel, hF.plen]) hty0 hhead
  have hL' := IsDefEq.defeqDF hu hL
  have hTy := TelTyped.isType hE hTTl trivial
  have W0 : Ctx.SubstEq K.env K.U K.Γ σ0 σ0 tI.reverse := by
    have := (TelRaw.fitsR henv hΓ₀ hE hv htel0 (Γ0 := []) trivial hTy (fits_nil _ _ _)).2.sub12
    simpa using this
  have hLK := (hL'.mono hle).substDF henv W0.wf hΓ₀ W0
  have hn : bJ.nparams ≤ bJ.nparams + (iCtor bJ jJ qJ).fields.length := by omega
  have e1 : (ownLevels bJ.uvars).map (VLevel.inst lsJ) = lsJ := ownLevels_inst hlsJlen
  have e2 : as0.take bJ.nparams = p.introPar.map (VExpr.instL ls0) := by
    simp only [as0, RuleP.asArgs]
    rw [← hnp, ← List.length_map (f := VExpr.instL ls0)]
    exact List.take_left' rfl
  have hT : (((instL lsJ (bJ.indApp jJ (bJ.nparams + (iCtor bJ jJ qJ).fields.length) (iCtor bJ jJ qJ).idx)).subst
      (tσ Subst.id as0)).subst σ0) =
      appN (.const (bJ.types[jJ]!).name lsJ) (p.introPar.map fun e => (e.instL ls0).subst σ0) := by
    rw [hid, indApp_tσ bJ lsJ hasl hn, e1, e2, Glued.subst_appN]
    simp [List.map_map, Function.comp_def]
  rw [hT] at hLK
  exact hLK


end IntroLvl
#print axioms aux_introLvl
#print axioms indApp_tσ
end Lean4Lean.VEnv.Glued
