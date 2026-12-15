import Sgcheck.U.NestedAuxEta

/-! # Entries of an auxiliary member's rule read in the container's declared context

The forward direction of the η row needs the rule's field entries as entries of the container's declared context
(`midTgt`), so that η constructor injectivity (`ctor_inj`) applies. -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

section ConvTy
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- `TelRaw.convT` with the converted entries' types convertible to the original's. -/
theorem TelRaw.convT_ty {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {tel : List VExpr} {σ σ' : Subst}
    {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)} (htel : TelRaw K O tel σ ρ es σ' ρ') :
    ∀ {Γ0 tel' : List VExpr}, TelConvT E K.U Γ0 tel tel' → OnCtx Γ0 (E.IsType K.U) → Fits K O Γ0 σ σ ρ →
    ∃ es', TelRaw K O tel' σ ρ es' σ' ρ' ∧ es'.map (·.2) = es.map (·.2) ∧
      List.Forall₂ (fun e e' => TyEq K K.Γ e.1 e'.1) es es' := by
  induction htel with
  | nil => intro Γ0 tel' hc _ _; cases hc; exact ⟨[], .nil, rfl, .nil⟩
  | @cons A _ _ _ _ _ _ _ _ ht hx _ ih =>
    intro Γ0 tel' hc hΓ hf
    cases hc with
    | @cons _ _ A' _ _ u h hc =>
      obtain ⟨ht', hx'⟩ := entry_conv henv hΓ₀ hE hv hΓ h hf ht hx
      have hA : E.HasType K.U Γ0 A' (.sort u) := (IsDefEq.hasType h).2
      have sAA : Sound K O Γ0 A' A' (.sort u) := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ hA)
      have hf' := Fits.cons' henv hΓ₀ hf (hA.mono hv.le) sAA ht' ((realAtL_iff _).1 hx')
      obtain ⟨es', h1, h2, h3⟩ := ih hc ⟨hΓ, u, hA⟩ hf'
      have e := subst_defeq henv hΓ₀ hf (h.mono hv.le)
      exact ⟨_, .cons ht' hx' h1, by simp [h2], .cons (.inr (.one e)) h3⟩

end ConvTy

section DeclEntries
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- The arguments of the constructor application of a rule: the key's arguments and the field variables. -/
def RuleP.asArgs (p : RuleP) (n : Nat) (ls : List VLevel) : List VExpr :=
  p.introPar.map (VExpr.instL ls) ++ Spec.vars n p.pre p.nf

theorem aux_declEntries {p : RuleP} (hp : p.Wf) {bJ : SBlock} {jJ qJ : Nat}
    (hnC : p.ctorC = (iCtor bJ jJ qJ).name)
    (hnp : p.introPar.length = bJ.nparams) (hnf : p.nf = (iCtor bJ jJ qJ).fields.length)
    (hLs : p.ctorLs.length = bJ.uvars)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcC : E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩)
    (hF : CtorFacts E bJ jJ qJ)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {ls' : List VLevel} (hls'wf : ∀ l ∈ ls', l.WF K.U) (hbl : blockLs bJ ls' = p.ctorLs.map (VLevel.inst ls))
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ') :
      ∃ (esM : List (VExpr × VExpr × List Tok)) (σM : Subst) (ρM : SEnv),
        TelRaw K (rowO K P) (midTgt bJ jJ qJ ls') .id ρnil esM σM ρM ∧
        entArgs esM = (p.asArgs es.length ls).map (·.subst σ') ∧
        ∀ j (hj : j < esM.length) (hj' : j < (p.asArgs es.length ls).length) (A : VExpr),
          E.HasType K.U (p.tel.map (VExpr.instL ls)).reverse ((p.asArgs es.length ls)[j]) A → TyEq K K.Γ (A.subst σ') (esM[j]).1 := by
  have hesl : es.length = p.pre + p.nf := by
    rw [TelRaw.length_eq htel, List.length_map]; exact p.tel_length hp
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  let tI := p.tel.map (VExpr.instL ls)
  let lsJ := p.ctorLs.map (VLevel.inst ls)
  have hlsJwf : ∀ l ∈ lsJ, l.WF K.U := by
    intro l hl'
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
    exact VLevel.WF.inst hls
  have hlsJlen : lsJ.length = bJ.uvars := by simp [lsJ, hLs]
  have hTTl := hTT.instL hls
  have hΓf : OnCtx tI.reverse (E.IsType K.U) ∧ Fits K (rowO K P) tI.reverse σ' σ' ρ' := by
    have hTy := TelTyped.isType hE hTTl trivial
    have := TelRaw.fitsR henv hΓ₀ hE hv htel (Γ0 := []) trivial hTy (fits_nil _ _ _)
    simpa using this
  let as : List VExpr := p.introPar.map (VExpr.instL ls) ++ Spec.vars es.length p.pre p.nf
  have hasl' : as.length = bJ.nparams + p.nf := by simp [as, hnp, Spec.vars]
  have hasl : as.length = bJ.nparams + (iCtor bJ jJ qJ).fields.length := by rw [hasl', hnf]
  have hintroE : p.intro.instL ls = appN (.const (iCtor bJ jJ qJ).name lsJ) as := by
    show (appN (.const p.ctorC p.ctorLs) (p.introPar ++ Spec.vars (p.pre + p.nf) p.pre p.nf)).instL ls = _
    rw [instL_appN, List.map_append, vars_instL, ← hesl, ← hnC]; rfl
  have hintroT : ∃ A', E.HasType K.U tI.reverse (appN (.const (iCtor bJ jJ qJ).name lsJ) as) A' := by
    have hbody : E.HasType K.U tI.reverse (p.lb.instL ls) (p.res.instL ls) := by
      have := TelTyped.body hTTl; simpa [tI] using this
    rw [RuleP.lb_app] at hbody
    obtain ⟨A', B', -, hi⟩ := HasType.app_inv hE hΓf.1 (show E.HasType K.U tI.reverse
      (.app _ (p.intro.instL ls)) _ from hbody)
    rw [hintroE] at hi
    exact ⟨_, hi⟩
  obtain ⟨A0, hintroT⟩ := hintroT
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
  obtain ⟨esR, σR, ρR, htelR, hts, -, -, htyR⟩ := spine_cover henv hΓ₀ hE hI hv hΓf.1 hΓf.2
    (by rw [hasl]; simp [ctorTel, hF.plen]) hc0 hhead hintroT (fun _ => []) (fun i c hc => absurd hc (by simp))
  obtain ⟨esM, hMtel, hM2, hTy2⟩ := TelRaw.convT_ty henv hΓ₀ hE hv htelR (hF.convCtor hls'wf).symmT trivial
    (fits_nil _ _ _)
  refine ⟨esM, _, _, hMtel, ?_, ?_⟩
  have : entArgs esM = entArgs esR := by
    have h := congrArg (List.map Prod.fst) hM2
    simpa [entArgs, List.map_map, Function.comp_def] using h
  · rw [this, hts]; rfl
  · intro j hj hj' A hA
    have hRl : esR.length = esM.length := by
      have := congrArg List.length hM2; simpa using this.symm
    have h1 := htyR j (by omega) hj' A hA
    have h2 := forall₂_getElem hTy2 j (by omega) hj
    exact TyEq.trans h1 h2

#print axioms aux_declEntries
end DeclEntries

/-- The substitution of the entries `es` with the terms of its first `ts.length` entries replaced by `ts`. -/
def mixσ : Subst → List (VExpr × VExpr × List Tok) → List VExpr → Subst
  | σ, [], _ => σ
  | σ, e :: es, [] => mixσ (σ.cons e.2.1) es []
  | σ, _ :: es, t :: ts => mixσ (σ.cons t) es ts

section Mix
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- The substitutions of two argument lists of one telescope are a pair when the first `m` terms of the lists
are convertible and the rest agree: entries typed in the telescope. -/
theorem TelRaw.substEq_mix {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {res : VExpr}
    {tel : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)}
    (htel : TelRaw K O tel σ ρ es σ' ρ') : ∀ {Γ0 : List VExpr} {σ2 : Subst} {ts : List VExpr},
    E.IsType K.U Γ0 (Soulgem.forallTel tel res) →
    Ctx.SubstEq K.env K.U K.Γ σ σ2 Γ0 → ∀ (hl0 : ts.length ≤ es.length),
    (∀ i (h : i < ts.length), TmEq K (es[i]'(by omega)).1 (es[i]'(by omega)).2.1 ts[i]) →
    Ctx.SubstEq K.env K.U K.Γ σ' (mixσ σ2 es ts) (tel.reverse ++ Γ0) := by
  induction htel with
  | nil => intro Γ0 σ2 ts _ W _ _; simpa [mixσ] using W
  | @cons A tel σ σ' ρ ρ' t x es ht hx _ ih =>
    intro Γ0 σ2 ts hT W hl0 hA
    obtain ⟨⟨u, hAu⟩, ⟨v, hB⟩⟩ := IsType.forallE_inv hE hT
    have hAK : K.env.HasType K.U Γ0 A (.sort u) := hAu.mono hv.le
    have step : ∀ t2, K.env.IsDefEq K.U K.Γ t t2 (A.subst σ) →
        Ctx.SubstEq K.env K.U K.Γ (σ.cons t) (σ2.cons t2) (A :: Γ0) := fun t2 h => .cons W hAK h
    cases ts with
    | nil =>
      have := ih (Γ0 := A :: Γ0) (σ2 := σ2.cons t) (ts := []) ⟨v, hB⟩ (step t ht) (by simp) (by simp)
      simpa [mixσ] using this
    | cons t2 ts' =>
      have h0 := hA 0 (by simp)
      have hd : K.env.IsDefEq K.U K.Γ t t2 (A.subst σ) := by
        rcases h0 with h0 | h0
        · simp only [List.getElem_cons_zero] at h0; subst h0; exact ht
        · exact h0
      have := ih (Γ0 := A :: Γ0) (σ2 := σ2.cons t2) (ts := ts') ⟨v, hB⟩ (step t2 hd)
        (by simpa using hl0) (fun i h => by
          have := hA (i + 1) (by simpa using h)
          rw [List.getElem_cons_succ] at this
          simpa using this)
      simpa [mixσ] using this

#print axioms TelRaw.substEq_mix
end Mix
end Lean4Lean.VEnv.Glued
