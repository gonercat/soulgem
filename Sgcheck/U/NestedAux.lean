import Sgcheck.U.NestedIota
import Sgcheck.U.GluedRec

/-! # Auxiliary members of a nested block: the chain of `J.c Ds fs`

An auxiliary member's ι rule has the container's constructor `J.c` as its major, applied to parameter terms `Ds`
(not variables) and the rule's fields. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Spec Lean4Lean.VEnv.Infer

/-- Conversion of source into target telescopes gives conversion of target into source ones. -/
theorem TelConvS.symmT {E : VEnv} {U : Nat} : ∀ {Γ0 tel tel' : List VExpr},
    TelConvS E U Γ0 tel tel' → TelConvT E U Γ0 tel' tel
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hc => .cons (IsDefEq.symm h) hc.symmT

/-- Every list of levels is the block levels of some recursor levels. -/
theorem blockLs_surj {b : SBlock} {U : Nat} {Ls : List VLevel} (hwf : ∀ l ∈ Ls, l.WF U)
    (hlen : Ls.length = b.uvars) :
    ∃ ls, (∀ l ∈ ls, l.WF U) ∧ ls.length = b.recUvars ∧ blockLs b ls = Ls := by
  by_cases hl : b.large
  · refine ⟨.zero :: Ls, ?_, ?_, ?_⟩
    · intro l hl'
      rcases List.mem_cons.1 hl' with rfl | h
      · simp [VLevel.WF]
      · exact hwf l h
    · simp [SBlock.recUvars, hl, hlen]
    · apply List.ext_getElem (by simp [blockLs, SBlock.blockLevels, hlen])
      intro i h1 h2
      simp [blockLs, SBlock.blockLevels, hl, VLevel.inst, List.getD_eq_getElem?_getD, hlen] at h1 ⊢
      rw [List.getElem?_eq_getElem h2]; rfl
  · refine ⟨Ls, hwf, ?_, ?_⟩
    · simp [SBlock.recUvars, hl, hlen]
    · apply List.ext_getElem (by simp [blockLs, SBlock.blockLevels, hlen])
      intro i h1 h2
      simp [blockLs, SBlock.blockLevels, hl, VLevel.inst, List.getD_eq_getElem?_getD, hlen] at h1 ⊢
      rw [List.getElem?_eq_getElem h2]; rfl

section EntChain
variable {K : Base}

/-- A chain entails the chain of fields it converts to: same end token, each field's type and term equal up to
conversion, and each target field's tokens entailed by the source field's. -/
theorem ent_mkChain {e : Tok} : ∀ {fs fs' : List (VExpr × VExpr × List Tok)},
    List.Forall₂ (fun f f' => TyEq K K.Γ f.1 f'.1 ∧ TmEq K f.1 f.2.1 f'.2.1 ∧
      ∀ b ∈ f.2.2, Ent K f'.2.2 b) fs fs' →
    Ent K [mkChain fs' e] (mkChain fs e)
  | _, _, .nil => Ent.mem _ (by simp [mkChain])
  | _, _, .cons ⟨hty, htm, htk⟩ hrest => by
    have ih := ent_mkChain (e := e) hrest
    exact Ent.carg (CJ.cons (List.mem_singleton.2 rfl) hty htm CJ.nil) (fun b hb => by
      rw [List.append_nil]; exact htk b hb) ih

end EntChain

section Cover
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- Arguments of a closed head, typed in a context a substitution fits, have entries for the head's telescope:
the arguments' terms and raw observations, covering any finite demand on the final environment. This is the
recursor spine's cover of `iota_bwd_coreP`, without shared binders. -/
theorem spine_cover {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K O E) {Γι : List VExpr}
    (hΓ : OnCtx Γι (E.IsType K.U)) {σ' : Subst} {ρ' : SEnv} (hf : Fits K O Γι σ' σ' ρ')
    {f res T : VExpr} {R as : List VExpr} (hl : as.length = R.length)
    (hc : (Soulgem.forallTel R res).ClosedN 0)
    (hf0 : E.HasType K.U Γι f ((Soulgem.forallTel R res).subst .id)) (hT : E.HasType K.U Γι (appN f as) T)
    (F : Nat → List Tok)
    (hF : ∀ i, ∀ c ∈ F i, idealρ ρnil (as.map fun a => Raw K O a σ' ρ') i c) :
    ∃ (esR : List (VExpr × VExpr × List Tok)) (σR : Subst) (ρR : SEnv),
      TelRaw K O R .id ρnil esR σR ρR ∧ entArgs esR = as.map (·.subst σ') ∧
      List.Forall₂ (fun e S => ∀ c ∈ e.2.2, S c) esR (as.map fun a => Raw K O a σ' ρ') ∧
      (∀ i, ∀ c ∈ F i, Down K (ρR i) c) ∧
      ∀ j (hj : j < esR.length) (hj' : j < as.length) (A : VExpr), E.HasType K.U Γι (as[j]) A →
        TyEq K K.Γ (A.subst σ') (esR[j]).1 := by
  have hspine : ∀ a (ha : a < as.length) (hb : a < R.length), (R[a]'hb).ClosedN (0 + a) ∧
      E.HasType K.U Γι (as[a]'ha) ((R[a]'hb).subst (tσ .id (as.take a))) := fun a ha hb =>
    ⟨(forallTel_closed _ _ 0 hc).1 a hb,
      hasType_appN_inv hI hE hΓ as R f res .id (by omega) hT hf0 a ha hb⟩
  have hideal := telIdeal_of_typed henv hΓ₀ hE hv hΓ hf R as 0 .id .id ρnil hl
    (fun i hi => absurd hi (by omega)) (fun i hi => absurd hi (by omega)) hspine
  obtain ⟨G, hG, H⟩ := telRaw_cover henv hΓ₀ hideal F hF
  obtain ⟨esR, σR, ρR, htelR, hts, hSs, hFR⟩ := H ρnil (fun i c hc => Down.self (hG i c hc))
  obtain ⟨hσR, hρR⟩ := TelRaw.ent htelR
  have hRlen : esR.length = R.length := TelRaw.length_eq htelR
  refine ⟨esR, σR, ρR, htelR, hts, hSs, hFR, fun j hj hj' A hA => ?_⟩
  have hspj := (hspine j hj' (by omega)).2
  obtain ⟨u, hd⟩ := hI.uniq hE hΓ hA hspj
  have hd' := subst_defeq henv hΓ₀ hf (hd.mono hv.le)
  have hcl := (hspine j hj' (by omega)).1
  have hent := TelRaw.entry_type htelR j hj (by omega)
  have hag : ∀ i < 0 + j, (tσ .id (as.take j) i).subst σ' = entσ .id (esR.take j) i := by
    intro i hi
    have := (tσ_append_agree (K := K) (O := O) (V := []) (as := as.take j) (σ' := σ') (σp := .id) (ρ' := ρ')
      (ρp := ρnil) (fun i h => absurd h (by simp)) (fun i h => absurd h (by simp)) (i := i)
      (by simp; omega)).1
    rw [List.nil_append] at this
    rw [this, entσ_eq_tσ, show entArgs (esR.take j) = ((as.map (VExpr.subst · σ')).take j) by
      rw [← hts]; simp [entArgs, List.map_take], List.map_take]
  have hA : ((R[j]'(by omega)).subst (tσ .id (as.take j))).subst σ' =
      (R[j]'(by omega)).subst (entσ .id (esR.take j)) := by
    rw [subst_subst]; exact subst_congr_closed hcl hag
  rw [hA] at hd'
  rw [hent]
  exact .inr (.one hd')

end Cover

section AuxChain
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

omit henv hΓ₀ in
theorem getElem_append_vars (A : List VExpr) (D pre nf i : Nat) (hi : i < nf) (h : (A ++ Spec.vars D pre nf).length - 1 - i
    < (A ++ Spec.vars D pre nf).length) :
    (A ++ Spec.vars D pre nf)[(A ++ Spec.vars D pre nf).length - 1 - i]'h = Spec.var D (pre + (nf - 1 - i)) := by
  have hB : (Spec.vars D pre nf).length = nf := by simp [Spec.vars]
  rw [List.getElem_append_right (by simp only [List.length_append, hB]; omega)]
  simp only [Spec.vars, List.getElem_map, List.getElem_range]
  congr 2
  simp only [Spec.vars] at hB
  simp only [List.length_append, hB]
  omega

omit henv hΓ₀ in
theorem getElem_append_vars_fwd (A : List VExpr) (n D pre nf j : Nat) (hA : A.length = n) (hj : j < nf)
    (h : n + j < (A ++ Spec.vars D pre nf).length) :
    (A ++ Spec.vars D pre nf)[n + j]'h = Spec.var D (pre + j) := by
  rw [List.getElem_append_right (by omega)]
  simp only [Spec.vars, List.getElem_map, List.getElem_range]
  congr 2
  omega

omit henv hΓ₀ in
/-- A constructor's type at block levels, as a telescope. -/
theorem ctor_type_instL {E : VEnv} {b : SBlock} {d q : Nat} (hF : CtorFacts E b d q) (ls : List VLevel) :
    (iCtor b d q).type.instL (blockLs b ls) = Soulgem.forallTel (ctorTel b d q ls)
      ((b.indApp d (b.nparams + (iCtor b d q).fields.length) (iCtor b d q).idx).instL (blockLs b ls)) := by
  rw [hF.shape, ← BlockModel.forallTel_append, spec_forallTel_eq, instL_forallTel, ctorTel]

omit henv hΓ₀ in
theorem RuleP.lb_app (p : RuleP) :
    p.lb = .app (appN (.const p.recC (VLevel.params p.uvars)) (Spec.vars (p.pre + p.nf) 0 p.pre ++ p.idx)) p.intro := by
  simp only [RuleP.lb, RuleP.args]
  rw [appN_snoc]

/-- The constructor application `J.c Ds fs` of an auxiliary member's rule observes the chain of the rule's field
entries (container `J` not an η type). The chain is entailed, not equal: the container's field types are the
rule's up to conversion. -/
theorem aux_chainA (hP : P.Mono) {p : RuleP} (hp : p.Wf) {bJ : SBlock} {jJ qJ : Nat}
    (hnI : p.ctorI = (bJ.types[jJ]!).name) (hnC : p.ctorC = (iCtor bJ jJ qJ).name)
    (hnp : p.introPar.length = bJ.nparams) (hnf : p.nf = (iCtor bJ jJ qJ).fields.length)
    (hLs : p.ctorLs.length = bJ.uvars)
    (hT : ∀ O ls, P O (bJ.types[jJ]!).name ls = typeRow K bJ jJ O ls)
    (hC : ∀ O ls, P O (iCtor bJ jJ qJ).name ls = ctorRow bJ jJ (iCtor bJ jJ qJ) ls)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcT : E.constants (bJ.types[jJ]!).name = some ⟨bJ.uvars, (bJ.types[jJ]!).type⟩)
    (hcC : E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩)
    (hF : CtorFacts E bJ jJ qJ) (hidx : (iCtor bJ jJ qJ).idx.length = (bJ.types[jJ]!).indices.length)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    (hl : ¬bJ.level.inst (p.ctorLs.map (VLevel.inst ls)) ≈ .zero)
    (hηI : K.etaT (bJ.types[jJ]!).name → (bJ.types[jJ]!).indices = [])
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ') :
    Obs K (rowO K P) (p.intro.instL ls) σ' ρ'
      (mkChain (es.drop p.pre) (.cnil p.ctorI p.ctorC (p.ctorLs.map (VLevel.inst ls)))) ∨
    (K.etaT (bJ.types[jJ]!).name ∧ ∀ f ∈ es.drop p.pre, ∀ t ∈ f.2.2, Ent K [] t) := by
  have hesl : es.length = p.pre + p.nf := by
    rw [TelRaw.length_eq htel, List.length_map]; exact p.tel_length hp
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  have hcCK : K.env.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩ := hv.le.constants hcC
  have hcTK : K.env.constants (bJ.types[jJ]!).name = some ⟨bJ.uvars, (bJ.types[jJ]!).type⟩ := hv.le.constants hcT
  let tI := p.tel.map (VExpr.instL ls)
  let lsJ := p.ctorLs.map (VLevel.inst ls)
  have hlsJwf : ∀ l ∈ lsJ, l.WF K.U := by
    intro l hl'
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
    exact VLevel.WF.inst hls
  have hlsJlen : lsJ.length = bJ.uvars := by simp [lsJ, hLs]
  obtain ⟨ls', hls'wf, hls'len, hbl⟩ := blockLs_surj hlsJwf hlsJlen
  have hTTl := hTT.instL hls
  have hΓf : OnCtx tI.reverse (E.IsType K.U) ∧ Fits K (rowO K P) tI.reverse σ' σ' ρ' := by
    have hTy := TelTyped.isType hE hTTl trivial
    have := TelRaw.fitsR henv hΓ₀ hE hv htel (Γ0 := []) trivial hTy (fits_nil _ _ _)
    simpa using this
  -- the constructor application, typed in the rule's context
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
  -- the constructor's type, as a telescope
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
  -- the demand: the rule's field tokens
  let Fd : Nat → List Tok := fun i =>
    if h : i < p.nf then (es[p.pre + (p.nf - 1 - i)]'(by omega)).2.2 else []
  have hFd : ∀ i, ∀ c ∈ Fd i, idealρ ρnil (as.map fun a => Raw K (rowO K P) a σ' ρ') i c := by
    intro i c hc
    have hi : i < p.nf := by
      by_cases h : i < p.nf
      · exact h
      · simp [Fd, h] at hc
    have hc' : c ∈ (es[p.pre + (p.nf - 1 - i)]'(by omega)).2.2 := by simpa [Fd, hi] using hc
    rw [idealρ_apply, dif_pos (by simp only [List.length_map]; omega)]
    simp only [List.getElem_reverse, List.getElem_map, List.length_map]
    have hel : as[as.length - 1 - i]'(by omega) = Spec.var es.length (p.pre + (p.nf - 1 - i)) :=
      getElem_append_vars _ _ _ _ _ hi _
    rw [hel]
    show ρ' (es.length - 1 - (p.pre + (p.nf - 1 - i))) c
    rw [hρ, var_entρ (by omega)]
    exact hc'
  obtain ⟨esR, σR, ρR, htelR, hts, hSs, hFR, hty⟩ := spine_cover henv hΓ₀ hE hI hv hΓf.1 hΓf.2
    (by rw [hasl]; simp [ctorTel, hF.plen]) hc0 hhead hintroT Fd hFd
  obtain ⟨hσR, hρR⟩ := TelRaw.ent htelR
  have hCl : esR.length = bJ.nparams + p.nf := by
    rw [TelRaw.length_eq htelR]; simp [ctorTel, hF.plen, hnf]
  have htl : tI.length = es.length := (TelRaw.length_eq htel).symm
  have htl' : tI.length = p.pre + p.nf := by rw [htl, hesl]
  -- the container's chain
  obtain ⟨esM, hMtel, hM2⟩ := TelRaw.convT henv hΓ₀ hE hv htelR (hF.convCtor hls'wf).symmT trivial
    (fits_nil _ _ _)
  have hl' : ¬bJ.level.inst (blockLs bJ ls') ≈ .zero := by rw [hbl]; exact hl
  by_cases hz : K.etaT (bJ.types[jJ]!).name ∧ ¬∃ f ∈ esR.drop bJ.nparams, f.2.2 ≠ []
  · right
    refine ⟨hz.1, fun f hf t ht => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hf
    have hi' : i < p.nf := by simp at hi; omega
    rw [List.getElem_drop] at ht
    have hd := hFR (p.nf - 1 - i) t (by
      simp only [Fd]
      rw [dif_pos (by omega)]
      simpa [show p.nf - 1 - (p.nf - 1 - i) = i by omega] using ht)
    rw [hρR, show p.nf - 1 - i = esR.length - 1 - (bJ.nparams + i) by omega, var_entρ (by omega)] at hd
    obtain ⟨x', hx', he⟩ := hd
    have hemp : (esR[bJ.nparams + i]'(by omega)).2.2 = [] := by
      refine Classical.byContradiction fun hne => ?_
      exact hz.2 ⟨esR[bJ.nparams + i]'(by omega), by
        rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp [List.getElem_drop]⟩, hne⟩
    have hx0 : x' = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb => by
      have := hx' b hb; simp only [hemp] at this; exact List.not_mem_nil this
    rw [hx0] at he; exact he
  have hηR : K.etaT (bJ.types[jJ]!).name → ∃ f ∈ esR.drop bJ.nparams, f.2.2 ≠ [] := fun h => by
    exact Classical.byContradiction fun hn => hz ⟨h, hn⟩
  have hrow := ctorRow_chain henv hΓ₀ hP hT hC hcTK hcCK hE hv hF hidx hls'wf hl' hMtel htelR hM2.symm hηR hηI
  left
  rw [hbl] at hrow
  have hRaw : Raw K (rowO K P) (appN (.const (iCtor bJ jJ qJ).name lsJ) as) σ' ρ'
      (mkChain (esR.drop bJ.nparams) (.cnil (bJ.types[jJ]!).name (iCtor bJ jJ qJ).name lsJ)) := by
    refine (raw_appN _ _ _).2 ⟨esR, hrow, forall₂_of_get (by omega) fun i h h' => ?_⟩
    have ht := List.getElem_of_eq hts (by simpa [entArgs] using h)
    simp only [entArgs, List.getElem_map] at ht
    have hs := forall₂_getElem hSs i h (by simpa using h')
    simp only [List.getElem_map] at hs
    exact ⟨Or.inl ht, fun c hc => Down.self (hs c hc)⟩
  rw [hintroE]
  refine ⟨[mkChain (esR.drop bJ.nparams) (.cnil (bJ.types[jJ]!).name (iCtor bJ jJ qJ).name lsJ)],
    fun b hb => ?_, ?_⟩
  · rw [List.mem_singleton.1 hb]; exact hRaw
  rw [hnI, hnC]
  refine ent_mkChain (forall₂_of_get (by simp; omega) fun j h h' => ?_)
  have hj : j < p.nf := by simp at h; omega
  rw [List.getElem_drop, List.getElem_drop]
  have hjas : bJ.nparams + j < as.length := by omega
  have hasj : as[bJ.nparams + j]'hjas = Spec.var es.length (p.pre + j) :=
    getElem_append_vars_fwd _ _ _ _ _ _ (by simp [hnp]) hj _
  have hLk := lookup_rev_eq tI [] (p.pre + j) (by rw [htl, hesl]; omega)
  have hA : E.HasType K.U tI.reverse (as[bJ.nparams + j]'hjas)
      (liftN (tI.length - (p.pre + j)) (tI[p.pre + j]'(by omega))) := by
    rw [hasj]
    simp only [List.append_nil] at hLk
    have : Spec.var es.length (p.pre + j) = .bvar (tI.length - 1 - (p.pre + j)) := by
      simp [Spec.var, htl]
    rw [this]; exact HasType.bvar hLk
  have hty' := hty (bJ.nparams + j) (by omega) hjas _ hA
  have ef : (es[p.pre + j]'(by omega)).1 =
      (liftN (tI.length - (p.pre + j)) (tI[p.pre + j]'(by omega))).subst σ' := by
    rw [TelRaw.entry_type htel (p.pre + j) (by omega) (by show p.pre + j < tI.length; omega), subst_liftN_skip, hσ]
    congr 1
    funext i
    rw [entσ_take es .id (p.pre + j) i, htl]
  have eT : (esR[bJ.nparams + j]'(by omega)).2.1 = (es[p.pre + j]'(by omega)).2.1 := by
    have ht := List.getElem_of_eq hts (by simp [entArgs]; omega : bJ.nparams + j < (entArgs esR).length)
    simp only [entArgs, List.getElem_map] at ht
    rw [ht, hasj, hσ, var_entσ (by omega)]
  refine ⟨?_, Or.inl eT.symm, fun b hb => ?_⟩
  · rw [ef]; exact hty'
  · have hd := hFR (p.nf - 1 - j) b (by
      simp only [Fd]
      rw [dif_pos (by omega)]
      simpa [show p.nf - 1 - (p.nf - 1 - j) = j by omega] using hb)
    rw [hρR, show p.nf - 1 - j = esR.length - 1 - (bJ.nparams + j) by omega, var_entρ (by omega)] at hd
    obtain ⟨x', hx', he⟩ := hd
    exact Ent.weaken hx' he

/-- `aux_chainA` for a container that is not an η type. -/
theorem aux_chain (hP : P.Mono) {p : RuleP} (hp : p.Wf) {bJ : SBlock} {jJ qJ : Nat}
    (hnI : p.ctorI = (bJ.types[jJ]!).name) (hnC : p.ctorC = (iCtor bJ jJ qJ).name)
    (hnp : p.introPar.length = bJ.nparams) (hnf : p.nf = (iCtor bJ jJ qJ).fields.length)
    (hLs : p.ctorLs.length = bJ.uvars)
    (hT : ∀ O ls, P O (bJ.types[jJ]!).name ls = typeRow K bJ jJ O ls)
    (hC : ∀ O ls, P O (iCtor bJ jJ qJ).name ls = ctorRow bJ jJ (iCtor bJ jJ qJ) ls)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcT : E.constants (bJ.types[jJ]!).name = some ⟨bJ.uvars, (bJ.types[jJ]!).type⟩)
    (hcC : E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩)
    (hF : CtorFacts E bJ jJ qJ) (hidx : (iCtor bJ jJ qJ).idx.length = (bJ.types[jJ]!).indices.length)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    (hl : ¬bJ.level.inst (p.ctorLs.map (VLevel.inst ls)) ≈ .zero)
    (hnη : ¬K.etaT (bJ.types[jJ]!).name)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ') :
    Obs K (rowO K P) (p.intro.instL ls) σ' ρ'
      (mkChain (es.drop p.pre) (.cnil p.ctorI p.ctorC (p.ctorLs.map (VLevel.inst ls)))) :=
  (aux_chainA henv hΓ₀ hP hp hnI hnC hnp hnf hLs hT hC hE hI hv hcT hcC hF hidx hTT hls hl
    (fun h => absurd h hnη) htel).elim id fun h => absurd h.1 hnη

end AuxChain

section SoundAux
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- Soundness of the restored ι rule of an auxiliary member (M0), from its presentation, the container's rows and
constants, and the rows of the recursor. The container is not an η type (`hnη`). -/
theorem iota_soundAux (hP : P.Mono) {p : RuleP} (hp : p.Wf) {ps : List RuleP} (hmem : p ∈ ps)
    (hnd : (ps.map (·.ctorC)).Nodup) (hsame : ∀ p' ∈ ps, p'.pre = p.pre ∧ p'.nidx = p.nidx)
    {bJ : SBlock} {jJ qJ : Nat}
    (hnI : p.ctorI = (bJ.types[jJ]!).name) (hnC : p.ctorC = (iCtor bJ jJ qJ).name)
    (hnp : p.introPar.length = bJ.nparams) (hnf : p.nf = (iCtor bJ jJ qJ).fields.length)
    (hLs : p.ctorLs.length = bJ.uvars)
    (hT : ∀ O ls, P O (bJ.types[jJ]!).name ls = typeRow K bJ jJ O ls)
    (hC : ∀ O ls, P O (iCtor bJ jJ qJ).name ls = ctorRow bJ jJ (iCtor bJ jJ qJ) ls)
    (hR : ∀ O ls, P O p.recC ls = recRowP K ps O ls)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcT : E.constants (bJ.types[jJ]!).name = some ⟨bJ.uvars, (bJ.types[jJ]!).type⟩)
    (hcC : E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩)
    (hcR : E.constants p.recC = some ⟨p.uvars, Soulgem.forallTel p.recTel p.recRes⟩)
    (hF : CtorFacts E bJ jJ qJ) (hidx : (iCtor bJ jJ qJ).idx.length = (bJ.types[jJ]!).indices.length)
    (hl : ∀ ls : List VLevel, (∀ l ∈ ls, l.WF K.U) → ¬bJ.level.inst (p.ctorLs.map (VLevel.inst ls)) ≈ .zero)
    (hnη : ¬K.etaT (bJ.types[jJ]!).name)
    (hEK : E ≤ K.env) (hwf : p.df.WF E) (hdf : K.env.defeqs p.df) :
    DefeqSound K (rowO K P) p.df :=
  iota_soundP henv hΓ₀ hP hp hmem hnd hsame
    (fun O ls => by rw [hnC, hC, hnI, hnp, hnf]; rfl) hR hE hI hv hcR
    (fun {ls} hls _ {es σ' ρ'} htel =>
      aux_chain henv hΓ₀ hP hp hnI hnC hnp hnf hLs hT hC hE hI hv hcT hcC hF hidx
        (telTyped_of_hasType hI hE trivial hwf.1) hls (hl ls hls) hnη htel)
    hEK hwf hdf

end SoundAux

#print axioms Lean4Lean.VEnv.Glued.aux_chain
end Glued
end VEnv
end Lean4Lean
