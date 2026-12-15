import Sgcheck.U.NestedAuxEta6

/-! # Forward ι for an auxiliary member whose container may be an η type -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

/-- The field facts of the η row (M2): a row's fields are convertible to the left side's, given the shared entries are
and the row's major is the left side's constructor application. -/
def AuxFieldsOK (K : Base) (P : RowKind) (p : RuleP) : Prop :=
  ∀ {ls ls0 : List VLevel}, (∀ l ∈ ls, l.WF K.U) → (∀ l ∈ ls0, l.WF K.U) → List.Forall₂ (· ≈ ·) ls0 ls →
  ∀ {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv},
    TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ' →
  ∀ {esPre fE : List (VExpr × VExpr × List Tok)} {maj : VExpr × VExpr × List Tok} {σ'' : Subst} {ρ'' : SEnv},
    esPre.length = p.pre → K.etaT p.ctorI →
    TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls0)) .id ρnil (esPre ++ fE) σ'' ρ'' →
    K.env.HasType K.U K.Γ maj.2.1 maj.1 → maj.2.1 = (p.intro.instL ls0).subst σ'' →
    TyEq K K.Γ maj.1 (appN (.const p.ctorI (p.ctorLs.map (VLevel.inst ls0)))
      (p.introPar.map fun e => (e.instL ls0).subst σ'')) →
    (∀ i < p.pre, TmEq K (esPre[i]!).1 (esPre[i]!).2.1 (es[i]!).2.1) →
    TmEq K maj.1 maj.2.1 ((p.intro.instL ls).subst σ') →
    ∀ a, a < p.nf → TmEq K (fE[a]!).1 (fE[a]!).2.1 (es[p.pre + a]!).2.1

section IotaFwdA
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

theorem iota_fwdA (hP : P.Mono) {p : RuleP} (hp : p.Wf) {ps : List RuleP} (hmem : p ∈ ps)
    (hnd : (ps.map (·.ctorC)).Nodup) (hsame : ∀ p' ∈ ps, p'.pre = p.pre ∧ p'.nidx = p.nidx)
    (hCq : ∀ O ls, P O p.ctorC ls = ctorRowG p.ctorI p.ctorC p.introPar.length p.nf ls)
    (hR : ∀ O ls, P O p.recC ls = recRowA K ps O ls)
    (hone : ∀ p' ∈ ps, K.etaT p'.ctorI → p' = p) (hfld : AuxFieldsOK K P p)
    {envC : VEnv} (hC : envC.Ordered) (hvC : Valid K (rowO K P) envC)
    {res : VExpr} (hTr : TelTyped envC p.uvars [] p.tel p.rhs res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = p.uvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hy : Raw K (rowO K P) (p.lb.instL ls) σ' ρ' y) :
    Obs K (rowO K P) (p.rhs.instL ls) σ' ρ' y := by
  have hesl : es.length = p.pre + p.nf := by
    rw [TelRaw.length_eq htel, List.length_map]; exact p.tel_length hp
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  have hlb : p.lb.instL ls = appN (.const p.recC ls)
      ((Spec.vars es.length 0 p.pre ++ p.idx.map (VExpr.instL ls)) ++ [p.intro.instL ls]) := by
    show (appN (.const p.recC (VLevel.params p.uvars))
      (Spec.vars (p.pre + p.nf) 0 p.pre ++ p.idx ++ [p.intro])).instL ls = _
    rw [appN_snoc, hesl]
    show VExpr.app (VExpr.instL ls (appN _ _)) _ = _
    rw [instL_appN, List.map_append, vars_instL]
    show VExpr.app (appN (.const _ ((VLevel.params p.uvars).map (VLevel.inst ls))) _) _ = _
    rw [VLevel.inst_map_id hlen, appN_snoc]
  rw [hlb] at hy
  obtain ⟨es', hf, hF⟩ := (raw_appN _ _ _).1 hy
  obtain ⟨⟨ls0, hls0, e0, hp0⟩, -⟩ := (rowO_fix hP _ _ _).1 hf
  rw [hR] at hp0
  rcases hp0 with hp0 | hp2
  · obtain ⟨p', hp', esPre, esIdx, maj, fE, y0, σ'', ρ'', heq, hlP, hlI, htel2, hent, hy0⟩ := hp0
    obtain ⟨hpre', hnid'⟩ := hsame p' hp'
    obtain ⟨rfl, rfl⟩ := lamN_inj heq (by
      rw [forall₂_len hF]; simp [Spec.vars, hlP, hlI, hpre', hnid', hp.idxLen])
    obtain ⟨hF1, hFm⟩ := forall₂_append_split hF (by simp [Spec.vars, hlP, hlI, hpre', hnid', hp.idxLen])
    obtain ⟨hFpre, -⟩ := forall₂_append_split hF1 (by simp [Spec.vars, hlP, hpre'])
    cases hFm with
    | cons hmaj _ =>
      -- the row arguments against the telescope's
      have e1 : ∀ L (h : L < es.length), (Spec.var es.length L).subst σ' = (es[L]'h).2.1 := fun L h => by
        rw [hσ]; exact var_entσ h _
      have e2 : ∀ L (h : L < es.length), Raw K (rowO K P) (Spec.var es.length L) σ' ρ' = (· ∈ (es[L]'h).2.2) :=
        fun L h => by rw [hρ]; exact var_entρ h _
      have esplit : es = (es.drop 0).take p.pre ++ (es.drop p.pre).take p.nf := by
        have h1 : (es.drop p.pre).take p.nf = es.drop p.pre :=
          List.take_of_length_le (by rw [List.length_drop]; omega)
        rw [List.drop_zero, h1, List.take_append_drop]
      have hrelP : ∀ {esPre fE : List (VExpr × VExpr × List Tok)},
          List.Forall₂ (RelP K) esPre ((es.drop 0).take p.pre) →
          List.Forall₂ (RelP K) fE ((es.drop p.pre).take p.nf) →
          List.Forall₂ (RelP K) (esPre ++ fE) es := fun h1 h2 => by
        have := forall₂_append_intro h1 h2
        rwa [← esplit] at this
      -- the major's chain fixes the constructor and its fields
      obtain ⟨X, hX, hXe⟩ := Down.ent henv hΓ₀ hmaj.2 hent
      have hintro : p.intro.instL ls = appN (.const p.ctorC (p.ctorLs.map (VLevel.inst ls)))
          (p.introPar.map (VExpr.instL ls) ++ Spec.vars es.length p.pre p.nf) := by
        show (appN _ _).instL ls = _
        rw [instL_appN, List.map_append, vars_instL, hesl]; rfl
      have hmem' : ∀ z ∈ X, ChainOf (fun e a => TmEq K e.1 e.2.1 (a.subst σ') ∧
          ∀ b ∈ e.2.2, Down K (Raw K (rowO K P) a σ' ρ') b)
          (fun z => ∃ L, z = .cnil p.ctorI p.ctorC L)
          (Spec.vars es.length p.pre p.nf) z := by
        intro z hz
        have h := hX z hz
        rw [hintro] at h
        obtain ⟨es2, hf2, hF2⟩ := (raw_appN _ _ _).1 h
        obtain ⟨⟨L0, -, -, hp2⟩, -⟩ := (rowO_fix hP _ _ _).1 hf2
        rw [hCq] at hp2
        obtain ⟨esP, esF, heq2, hlP2, hlF2⟩ := hp2
        obtain ⟨rfl, rfl⟩ := lamN_inj heq2 (by rw [forall₂_len hF2]; simp [Spec.vars, hlP2, hlF2])
        obtain ⟨-, hF2'⟩ := forall₂_append_split hF2 (by simp [Spec.vars, hlP2])
        exact ⟨esF, _, rfl, ⟨L0, rfl⟩, hF2'⟩
      obtain ⟨⟨_, -, ⟨L', hz⟩⟩, hfields⟩ := ent_chain_inv henv hΓ₀ (fun e a h => h.2)
        (fun z ⟨L, hz⟩ D t x r h => by rw [hz] at h; exact nomatch h) fE _ X hmem' hXe
      simp only [Tok.cnil.injEq] at hz
      obtain rfl : p' = p := eq_of_mem_nodup_map hnd hp' hmem hz.2.1
      have hS1 : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
          esPre ((es.drop 0).take p'.pre) :=
        forall₂_vars es p'.pre 0 esPre (by omega) (fun x i h _ hr => by
          rw [e1 _ h] at hr; rw [e2 _ h] at hr; exact hr) hFpre
      have hS2 : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
          fE ((es.drop p'.pre).take p'.nf) :=
        forall₂_vars es p'.nf p'.pre fE (by omega) (fun x i h _ hr => by
          obtain ⟨⟨e', ⟨hr1, -⟩, hTy, hTm⟩, hx⟩ := hr
          rw [e1 _ h] at hr1; dsimp only at hx; rw [e2 _ h] at hx
          exact ⟨hTm.trans (TmEq.conv hTy.symm hr1), hx⟩) hfields
      exact iota_fwd_tailP henv hΓ₀ hC hvC hTr hls hls0 e0 htel htel2
        (hrelP (forall₂_imp (fun _ _ h => ⟨.inl h.1, h.2⟩) hS1)
          (forall₂_imp (fun _ _ h => ⟨.inl h.1, h.2⟩) hS2)) hy0

  · obtain ⟨p', hp', hηJ, esPre, esIdx, maj, fE, y0, σ'', ρ'', heq, hlP, hlI, htel2, hnil, hmajT, hmajC, hmajTy, hy0⟩ := hp2
    obtain rfl : p = p' := (hone p' hp' hηJ).symm
    obtain ⟨rfl, rfl⟩ := lamN_inj heq (by
      rw [forall₂_len hF]; simp [Spec.vars, hlP, hlI, hp.idxLen])
    obtain ⟨hF1, hFm⟩ := forall₂_append_split hF (by simp [Spec.vars, hlP, hlI, hp.idxLen])
    obtain ⟨hFpre, -⟩ := forall₂_append_split hF1 (by simp [Spec.vars, hlP])
    cases hFm with
    | cons hmaj _ =>
      have e1 : ∀ L (h : L < es.length), (Spec.var es.length L).subst σ' = (es[L]'h).2.1 := fun L h => by
        rw [hσ]; exact var_entσ h _
      have e2 : ∀ L (h : L < es.length), Raw K (rowO K P) (Spec.var es.length L) σ' ρ' = (· ∈ (es[L]'h).2.2) :=
        fun L h => by rw [hρ]; exact var_entρ h _
      have esplit : es = (es.drop 0).take p.pre ++ (es.drop p.pre).take p.nf := by
        have h1 : (es.drop p.pre).take p.nf = es.drop p.pre :=
          List.take_of_length_le (by rw [List.length_drop]; omega)
        rw [List.drop_zero, h1, List.take_append_drop]
      have hrelP : ∀ {esPre fE : List (VExpr × VExpr × List Tok)},
          List.Forall₂ (RelP K) esPre ((es.drop 0).take p.pre) →
          List.Forall₂ (RelP K) fE ((es.drop p.pre).take p.nf) →
          List.Forall₂ (RelP K) (esPre ++ fE) es := fun h1 h2 => by
        have := forall₂_append_intro h1 h2
        rwa [← esplit] at this
      have hS1 : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
          esPre ((es.drop 0).take p.pre) :=
        forall₂_vars es p.pre 0 esPre (by omega) (fun x i h _ hr => by
          rw [e1 _ h] at hr; rw [e2 _ h] at hr; exact hr) hFpre
      have hP1 : ∀ i < p.pre, TmEq K (esPre[i]!).1 (esPre[i]!).2.1 (es[i]!).2.1 := by
        intro i hi
        have hr := forall₂_getElem hS1 i (by omega) (by simp; omega)
        simp only [List.getElem_take, List.getElem_drop] at hr
        rw [getElem!_pos esPre i (by omega), getElem!_pos es i (by omega)]
        simpa using hr.1
      have hfl : fE.length = p.nf := by
        have := TelRaw.length_eq htel2
        simp only [List.length_append, List.length_map] at this
        rw [p.tel_length hp] at this
        omega
      have hfields := hfld hls hls0 e0 htel hlP hηJ htel2 hmajT hmajC hmajTy hP1 hmaj.1
      have hS2 : List.Forall₂ (RelP K) fE ((es.drop p.pre).take p.nf) := by
        refine forall₂_of_get (by simp [hfl]; omega) fun a h1 h2 => ?_
        have ha : a < p.nf := hfl ▸ h1
        have hm := hfields a ha
        rw [getElem!_pos fE a h1, getElem!_pos es (p.pre + a) (by omega)] at hm
        refine ⟨.inl ?_, fun t ht => ?_⟩
        · simpa [List.getElem_take, List.getElem_drop] using hm
        · exact ⟨[], nofun, hnil _ (List.getElem_mem h1) t ht⟩
      exact iota_fwd_tailP henv hΓ₀ hC hvC hTr hls hls0 e0 htel htel2
        (hrelP (forall₂_imp (fun _ _ h => ⟨.inl h.1, h.2⟩) hS1) hS2) hy0

end IotaFwdA
#print axioms iota_fwdA
end Lean4Lean.VEnv.Glued
