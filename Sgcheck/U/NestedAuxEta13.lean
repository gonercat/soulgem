module

public import Sgcheck.U.NestedAuxEta12
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # η containers: the constructor application is typed at the container's type -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

section IntroTy
variable {K : Base} {P : RowKind}

theorem aux_introTy {kp : Soulgem.Spec.KProfile} {p : RuleP} (_hp : p.Wf) {bJ : SBlock} {jJ qJ : Nat}
    (hnI : p.ctorI = (bJ.types[jJ]!).name) (hnC : p.ctorC = (iCtor bJ jJ qJ).name)
    (hnp : p.introPar.length = bJ.nparams) (hnf : p.nf = (iCtor bJ jJ qJ).fields.length)
    (hLs : p.ctorLs.length = bJ.uvars) (hid : (iCtor bJ jJ qJ).idx = [])
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain)
    (hcC : E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩)
    (hF : CtorFacts E bJ jJ qJ)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {ls' : List VLevel} (hbl : blockLs kp bJ ls' = p.ctorLs.map (VLevel.inst ls)) :
    E.HasType K.U (p.tel.map (VExpr.instL ls)).reverse (p.intro.instL ls)
      (appN (.const p.ctorI (p.ctorLs.map (VLevel.inst ls))) (p.introPar.map (VExpr.instL ls))) := by
  let tI := p.tel.map (VExpr.instL ls)
  let lsJ := p.ctorLs.map (VLevel.inst ls)
  have hlsJwf : ∀ l ∈ lsJ, l.WF K.U := by
    intro l hl'
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
    exact VLevel.WF.inst hls
  have hlsJlen : lsJ.length = bJ.uvars := by simp [lsJ, hLs]
  have hTTl := hTT.instL hls
  have hΓ : OnCtx tI.reverse (E.IsType K.U) := by
    have := TelTyped.ctx hTTl trivial
    simpa using this
  let as : List VExpr := p.asArgs (p.pre + p.nf) ls
  have hasl : as.length = bJ.nparams + (iCtor bJ jJ qJ).fields.length := by
    simp [as, RuleP.asArgs, hnp, Spec.vars, hnf]
  have hintroE : p.intro.instL ls = appN (.const (iCtor bJ jJ qJ).name lsJ) as := by
    show (appN (.const p.ctorC p.ctorLs) (p.introPar ++ Spec.vars (p.pre + p.nf) p.pre p.nf)).instL ls = _
    rw [instL_appN, List.map_append, vars_instL, ← hnC]; rfl
  have hbody : E.HasType K.U tI.reverse (p.lb.instL ls) (p.res.instL ls) := by
    have := TelTyped.body hTTl; simpa [tI] using this
  rw [RuleP.lb_app] at hbody
  obtain ⟨A', B', -, hi⟩ := HasType.app_inv hE hΓ (show E.HasType K.U tI.reverse
    (.app _ (p.intro.instL ls)) _ from hbody)
  have hresJ := ctor_type_instL (kp := kp) hF ls'
  rw [hbl] at hresJ
  have hc0 : (Soulgem.forallTel (ctorTel kp bJ jJ qJ ls')
      ((bJ.indApp jJ (bJ.nparams + (iCtor bJ jJ qJ).fields.length) (iCtor bJ jJ qJ).idx).instL lsJ)).ClosedN 0 := by
    have hh : (Soulgem.forallTel (ctorTel kp bJ jJ qJ ls')
        ((bJ.indApp jJ (bJ.nparams + (iCtor bJ jJ qJ).fields.length) (iCtor bJ jJ qJ).idx).instL (blockLs kp bJ ls'))).ClosedN 0 := by
      rw [← ctor_type_instL hF ls']; rw [hbl]; exact (hE.closedC hcC).instL
    rwa [hbl] at hh
  have hhead : E.HasType K.U tI.reverse (.const (iCtor bJ jJ qJ).name lsJ)
      ((Soulgem.forallTel (ctorTel kp bJ jJ qJ ls')
        ((bJ.indApp jJ (bJ.nparams + (iCtor bJ jJ qJ).fields.length) (iCtor bJ jJ qJ).idx).instL lsJ)).subst .id) := by
    rw [subst_id, ← hresJ]; exact HasType.const hcC hlsJwf hlsJlen
  rw [hintroE] at hi
  obtain ⟨u, hu⟩ := hasType_appN_res_sort hI hE hΓ as (ctorTel kp bJ jJ qJ ls') _ _ .id
    (by rw [hasl]; simp [ctorTel, hF.plen]) hi hhead
  have e1 : (ownLevels bJ.uvars).map (VLevel.inst lsJ) = lsJ := ownLevels_inst hlsJlen
  have hn : bJ.nparams ≤ bJ.nparams + (iCtor bJ jJ qJ).fields.length := by omega
  have e2 : as.take bJ.nparams = p.introPar.map (VExpr.instL ls) := by
    simp only [as, RuleP.asArgs]
    rw [← hnp, ← List.length_map (f := VExpr.instL ls)]
    exact List.take_left' rfl
  rw [hid, indApp_tσ bJ lsJ hasl hn, e1, e2, ← hnI] at hu
  rw [hintroE]
  exact IsDefEq.defeqDF hu hi

end IntroTy
section SoundA
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

theorem iota_soundA {kp : Soulgem.Spec.KProfile} (hP : P.Mono) {p : RuleP} (hp : p.Wf) {ps : List RuleP} (hmem : p ∈ ps)
    (hnd : (ps.map (·.ctorC)).Nodup) (hsame : ∀ p' ∈ ps, p'.pre = p.pre ∧ p'.nidx = p.nidx)
    (hone : ∀ p' ∈ ps, K.etaT p'.ctorI → p' = p)
    {bJ : SBlock} {jJ qJ : Nat} {c : SCtor} (hc : bJ.etaCtor? kp = some c)
    (hnI : p.ctorI = (bJ.types[jJ]!).name) (hnC : p.ctorC = (iCtor bJ jJ qJ).name)
    (hjJ : jJ < bJ.ntypes) (hqJ : qJ < (bJ.types[jJ]!).ctors.length)
    (hnp : p.introPar.length = bJ.nparams) (hnf : p.nf = (iCtor bJ jJ qJ).fields.length)
    (hLs : p.ctorLs.length = bJ.uvars) {nb : Nat} (hD : AuxParsPre p nb) (hn : nb ≤ p.pre)
    (hT : ∀ O ls, P O (bJ.types[jJ]!).name ls = typeRow K bJ jJ O ls)
    (hC : ∀ O ls, P O (iCtor bJ jJ qJ).name ls = ctorRow bJ jJ (iCtor bJ jJ qJ) ls)
    (hR : ∀ O ls, P O p.recC ls = recRowA K ps O ls)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcT : E.constants (bJ.types[jJ]!).name = some ⟨bJ.uvars, (bJ.types[jJ]!).type⟩)
    (hcC : E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩)
    (hcR : E.constants p.recC = some ⟨p.uvars, Soulgem.forallTel p.recTel p.recRes⟩)
    (hF : CtorFacts E bJ jJ qJ) (hidx : (iCtor bJ jJ qJ).idx.length = (bJ.types[jJ]!).indices.length)
    (hl : ∀ ls : List VLevel, (∀ l ∈ ls, l.WF K.U) → ¬bJ.level.inst (p.ctorLs.map (VLevel.inst ls)) ≈ .zero)
    (hη : K.etaT p.ctorI → ∃ E', E' ≤ K.env ∧ SBlock.EtaEnv kp E' bJ c ∧ SBlock.CtxOK E' bJ bJ.params.reverse bJ.nparams)
    (hEK : E ≤ K.env) (hwf : p.df.WF E) (hdf : K.env.defeqs p.df) :
    DefeqSound K (rowO K P) p.df := by
  have hL : TelTyped E p.uvars [] p.tel p.lb p.res := telTyped_of_hasType hI hE trivial hwf.1
  have hRt : TelTyped E p.uvars [] p.tel p.rhs p.res := telTyped_of_hasType hI hE trivial hwf.2
  have hCq : ∀ O ls, P O p.ctorC ls = ctorRowG p.ctorI p.ctorC p.introPar.length p.nf ls :=
    fun O ls => by rw [hnC, hC, hnI, hnp, hnf]; rfl
  have hfld : AuxFieldsOK K P p := aux_fieldsOK henv hΓ₀ hp hnI hnC hjJ hqJ hnp hnf hLs hD hn hE hI hv hEK hcC hF hL hc hη
  have hj0 : jJ = 0 := by
    obtain ⟨t, ht, -⟩ := SBlock.etaCtor_facts hc
    have : bJ.ntypes = 1 := by simp [SBlock.ntypes, ht]
    omega
  subst hj0
  have hind : (bJ.types[0]!).indices = [] := by
    obtain ⟨t, ht, hi0, -⟩ := SBlock.etaCtor_facts hc
    rw [getElem!_pos bJ.types 0 (by simp [ht])]; simp [ht, hi0]
  have hηI : K.etaT (bJ.types[0]!).name → (bJ.types[0]!).indices = [] := fun _ => hind
  have hid : (iCtor bJ 0 qJ).idx = [] :=
    List.length_eq_zero_iff.1 (by rw [hidx, hind]; rfl)
  intro E' hE' hv' hle' hwf' ls' hls' hlen'
  refine defeqSound_tel (O := rowO K P) (tel := p.tel) (lb := p.lb) (rb := p.rhs) (res := p.res)
    henv hΓ₀ ⟨rfl, rfl, rfl⟩ hdf (TelTyped.mono hEK hL) ?_ ?_ hE' hv' hle' hwf' hls' hlen'
  · intro ls hls hlen es σ' ρ' y htel hy
    exact iota_fwdA henv hΓ₀ hP hp hmem hnd hsame hCq hR hone hfld hE hv hRt hls hlen htel hy
  · intro ls hls hlen es σ' ρ' y htel hy hreal
    have hlsJwf : ∀ l ∈ p.ctorLs.map (VLevel.inst ls), l.WF K.U := by
      intro l hl'
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
      exact VLevel.WF.inst hls
    obtain ⟨ls1, hls1wf, -, hbl⟩ := blockLs_surj (kp := kp) (b := bJ) hlsJwf (by simp [hLs])
    have hch := aux_chainA (kp := kp) henv hΓ₀ hP hp hnI hnC hnp hnf hLs hT hC hE hI hv hcT hcC hF hidx hL hls
      (hl ls hls) hηI htel
    have hch' : Obs K (rowO K P) (p.intro.instL ls) σ' ρ'
        (mkChain (es.drop p.pre) (.cnil p.ctorI p.ctorC (p.ctorLs.map (VLevel.inst ls)))) ∨
      (K.etaT p.ctorI ∧ ∀ f ∈ es.drop p.pre, ∀ t ∈ f.2.2, Ent K [] t) := by
      rcases hch with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr ⟨by rw [hnI]; exact h1, h2⟩
    exact Down.self (iota_bwdA henv hΓ₀ hP hp hmem hR hE hI hv hcR hL hls hlen htel
      (aux_introTy (kp := kp) hp hnI hnC hnp hnf hLs hid hE hI hcC hF hL hls hbl) hch' hy hreal)

end SoundA
#print axioms aux_introTy
#print axioms iota_soundA
end Lean4Lean.VEnv.Glued
