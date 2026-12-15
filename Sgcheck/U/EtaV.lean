import Sgcheck.U.EtaN

/-! # S1: today's projection `projV` equals `projVM 0` (the lemma `projV_defeq_projVM0`)

Both read field `i` of a major `y` through the block's recursor and differ in the motive's body only: `motV` (today's)
against `Mmot`'s `ty.subst (rhoF ..)` (`projVM 0`). The proof is a strong induction on `i` showing the motives equal
(`mot_defeq`), then congruence of the recursor application in the motive. A field that `projV` computes through
`etaFieldTy` (D2) is converted to the substituted type by η on the motive's variable (S1's rule), ι and β. -/

namespace Lean4Lean.VEnv.EtaTyped
open Lean4Lean VExpr Soulgem Lean4Lean.VEnv.Infer Lean4Lean.VEnv.Glued

/-- Arguments `ts` against `ts'`, equal one after another at the binders of `tel`, `σ` the left arguments so far. -/
inductive TelArgsEq (E : VEnv) (U : Nat) (Γ : List VExpr) :
    List VExpr → Subst → List VExpr → List VExpr → Subst → Prop where
  | nil {σ : Subst} : TelArgsEq E U Γ [] σ [] [] σ
  | cons {A : VExpr} {tel : List VExpr} {σ σ' : Subst} {t t' : VExpr} {ts ts' : List VExpr} :
      E.IsDefEq U Γ t t' (A.subst σ) → TelArgsEq E U Γ tel (σ.cons t) ts ts' σ' →
      TelArgsEq E U Γ (A :: tel) σ (t :: ts) (t' :: ts') σ'

variable {E : VEnv} {U : Nat} {Γ : List VExpr}

theorem TelArgs.toEq {tel : List VExpr} {σ σ' : Subst} {ts : List VExpr} (h : TelArgs E U Γ tel σ ts σ') :
    TelArgsEq E U Γ tel σ ts ts σ' := by
  induction h with
  | nil => exact .nil
  | cons ht _ ih => exact .cons ht ih

theorem TelArgsEq.append {tel1 tel2 : List VExpr} {σ σ' σ'' : Subst} {ts1 ts1' ts2 ts2' : List VExpr}
    (h1 : TelArgsEq E U Γ tel1 σ ts1 ts1' σ') (h2 : TelArgsEq E U Γ tel2 σ' ts2 ts2' σ'') :
    TelArgsEq E U Γ (tel1 ++ tel2) σ (ts1 ++ ts2) (ts1' ++ ts2') σ'' := by
  induction h1 with
  | nil => exact h2
  | cons ht _ ih => exact .cons ht (ih h2)

/-- Congruence of an application in all its arguments. -/
theorem defeq_appN_args {f f' res : VExpr} {tel : List VExpr} {σ σ' : Subst} {ts ts' : List VExpr}
    (htel : TelArgsEq E U Γ tel σ ts ts' σ') :
    E.IsDefEq U Γ f f' ((forallTel tel res).subst σ) →
    E.IsDefEq U Γ (appN f ts) (appN f' ts') (res.subst σ') := by
  induction htel generalizing f f' with
  | nil => exact id
  | @cons A tel σ σ' t t' ts ts' ht _ ih =>
    intro hf
    have h := IsDefEq.appDF hf ht
    rw [inst_subst_lift] at h
    exact ih h

end Lean4Lean.VEnv.EtaTyped

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Lean4Lean.VEnv.EtaTyped Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor}

/-- The recursor of an η block applied to the parameters, congruent in the motive and the major. -/
theorem recCongr {E : VEnv} (henv : E.Ordered) (F : EtaFacts b c) (hc : b.etaCtor? = some c)
    (hrec : E.constants (b.recName 0) = some ⟨b.recUvars, b.recType 0⟩) {Γ : List VExpr} {d : Nat}
    (hΓ : b.ParamCtx Γ d)
    (hP : ∀ i < b.nparams, E.IsType b.uvars (b.params.take i).reverse b.params[i]! ∧
      AnnOK E b.uvars (b.params.take i).reverse b.params[i]!) {u : VLevel} (hu : u.WF b.uvars)
    {M1 M2 mn z1 z2 : VExpr} (hM : E.IsDefEq b.uvars Γ M1 M2 (.forallE (b.Sd d) (.sort u)))
    (hmn : E.HasType b.uvars Γ mn (forallTel (b.etaFields c d) (.app (M1.liftN c.fields.length 0) (b.mkTm c d))))
    (hz : E.IsDefEq b.uvars Γ z1 z2 (b.Sd d)) :
    E.IsDefEq b.uvars Γ (appN (.const (b.recName 0) (u :: ownLevels b.uvars)) (vars d 0 b.nparams ++ [M1, mn, z1]))
      (appN (.const (b.recName 0) (u :: ownLevels b.uvars)) (vars d 0 b.nparams ++ [M2, mn, z2])) (.app M1 z1) := by
  have hd := hΓ.2.1
  have hls := ownLevels_wf b.uvars u hu
  have hlen : (u :: ownLevels b.uvars).length = b.recUvars := by simp [recUvars, F.large, ownLevels]
  have hc0 := VEnv.IsDefEq.constDF (Γ := Γ) hrec hls hls hlen (lvs_refl _)
  rw [recType_eta hc, instL_forallTel'] at hc0
  have hT1 := paramArgs henv F hΓ hP u
  have e1 : (tσ .id (vars d 0 b.nparams)).cons M1 = tσ .id (vars d 0 b.nparams ++ [M1]) := tσ_snoc ..
  have e2 : (tσ .id (vars d 0 b.nparams ++ [M1])).cons mn = tσ .id (vars d 0 b.nparams ++ [M1, mn]) := by
    rw [tσ_snoc]; simp
  have hT2 : TelArgsEq E b.uvars Γ ([b.motiveTy 0, b.minorTy 0 c (b.nparams + 1),
        appN (b.tconst 0) (vars (b.nparams + 2) 0 b.nparams)].map (VExpr.instL (u :: ownLevels b.uvars)))
      (tσ .id (vars d 0 b.nparams)) [M1, mn, z1] [M2, mn, z2]
      ((((tσ .id (vars d 0 b.nparams)).cons M1).cons mn).cons z1) := by
    refine .cons (by rw [tel_motive F hd u]; exact hM) (.cons ?_ (.cons ?_ .nil))
    · rw [e1, tel_minor F hd M1 u]; exact hmn
    · rw [e1, e2, tel_major F hd M1 mn u]; exact hz
  have hT := hT1.toEq.append hT2
  have hc1 : E.IsDefEq b.uvars Γ (.const (b.recName 0) (u :: ownLevels b.uvars))
      (.const (b.recName 0) (u :: ownLevels b.uvars))
      (forallTel (((List.range b.nparams).map (fun i => b.binder b.params[i]!)).map
          (VExpr.instL (u :: ownLevels b.uvars)) ++
        [b.motiveTy 0, b.minorTy 0 c (b.nparams + 1),
          appN (b.tconst 0) (vars (b.nparams + 2) 0 b.nparams)].map (VExpr.instL (u :: ownLevels b.uvars)))
        ((VExpr.app (var (b.nparams + 3) b.nparams) (var (b.nparams + 3) (b.nparams + 2))).instL
          (u :: ownLevels b.uvars))) := by
    have h0 := hc0
    simp only [List.map_cons, List.map_nil, List.map_append, List.append_assoc, List.cons_append,
      List.nil_append] at h0 ⊢
    exact h0
  have := defeq_appN_args (res := ((VExpr.app (var (b.nparams + 3) b.nparams) (var (b.nparams + 3) (b.nparams + 2))).instL
    (u :: ownLevels b.uvars))) hT (by rw [VExpr.subst_id, ← spec_forallTel_eq]; exact hc1)
  have e3 : (tσ .id (vars d 0 b.nparams ++ [M1, mn])).cons z1 = tσ .id (vars d 0 b.nparams ++ [M1, mn, z1]) := by
    rw [tσ_snoc]; simp
  rw [e1, e2, e3, tel_res F M1 mn z1 u] at this
  exact this

theorem Sd_subst_ps {d : Nat} (hd : b.nparams ≤ d) (rest : List VExpr) :
    (b.Sd (b.nparams + rest.length)).subst (tσ .id (vars d 0 b.nparams ++ rest)) = b.Sd d := by
  simp only [Sd, VExpr.subst]
  rw [subst_appN']
  have := subst_vars_ps hd rest
  rw [this]
  rfl

theorem telArgs_mono {E E' : VEnv} (hle : E ≤ E') {U : Nat} {Γ : List VExpr} {tel : List VExpr} {σ σ' : VExpr.Subst}
    {ts : List VExpr} (h : TelArgs E U Γ tel σ ts σ') : TelArgs E' U Γ tel σ ts σ' := by
  induction h with
  | nil => exact .nil
  | cons ht _ ih => exact .cons (ht.mono hle) ih

/-- The environment facts S1's structure-η rule `rS` needs: the block's η facts at a stage `env₁`, the rule in a
larger ordered environment `env`, its typing at `env₁`. -/
structure S1Ctx (env₁ env : VEnv) (b : SBlock) (c : SCtor) (rS : VDefEq) : Prop where
  H : EtaEnv env₁ b c
  hle : env₁ ≤ env
  henv : env.Ordered
  hS : b.etaRuleS = some rS
  hdf : env.defeqs rS
  hwf : rS.WF env₁
  hctx : CtxOK env₁ b b.params.reverse b.nparams

/-- A parameter variable has the parameter's declared (annotated) type. -/
theorem param_var_ann {E : VEnv} (H : EtaBase E b c) {Γ : List VExpr} {d : Nat} (hΓ : b.ParamCtx Γ d)
    {k : Nat} (hk : k < b.nparams) :
    E.HasType b.uvars Γ (var d k) ((b.params[k]!).liftN (d - k) 0) := by
  have h1 := param_var_typed H.ordered hΓ H.hP hk
  obtain ⟨u, hu⟩ := (H.hP k hk).2
  obtain ⟨u', hc⟩ := conv_weak H hΓ hk ⟨u, hu⟩
  exact .defeqDF hc.symm h1

theorem paramArgs_ann {E : VEnv} (H : EtaBase E b c) {Γ : List VExpr} {d : Nat} (hΓ : b.ParamCtx Γ d) :
    TelArgs E b.uvars Γ b.params .id (vars d 0 b.nparams) (tσ .id (vars d 0 b.nparams)) := by
  have hd := hΓ.2.1
  refine TelArgs.of_get _ _ _ (by simp [vars, nparams]) fun a h1 h2 => ?_
  have ha : a < b.nparams := by simpa [nparams] using h1
  rw [(getElem!_pos b.params a h1).symm, take_vars d _ _ (Nat.le_of_lt ha),
    subst_ps_prefix (by omega) (H.facts.pclosed a ha), vars_getElem _ _ _ _ (by simpa [vars] using h2)]
  have := param_var_ann H hΓ ha
  simpa using this

/-- S1's η rule at a major `y` in any parameter context: `y ≡ mk ps (projVM 0 y 0) … (projVM 0 y (nf-1))`. -/
theorem eta_inst {env₁ env : VEnv} {rS : VDefEq} (C : S1Ctx env₁ env b c rS) {Γ : List VExpr} {d : Nat}
    (hΓ : b.ParamCtx Γ d) (hok : OnCtx Γ (env₁.IsType b.uvars)) {y : VExpr}
    (hy : env₁.HasType b.uvars Γ y (b.Sd d)) :
    env.IsDefEq b.uvars Γ y (appN (.const c.name (ownLevels b.uvars)) (vars d 0 b.nparams ++
      (List.range c.fields.length).map (b.projVM 0 c d y))) (b.Sd d) := by
  have hd := hΓ.2.1
  have hrS := etaRuleS_eq C.H.hc
  rw [C.hS] at hrS
  obtain rfl := Option.some.inj hrS
  have hwf := C.hwf
  obtain ⟨h1, h2⟩ := C.hwf
  simp only [spec_lamTel_eq, spec_forallTel_eq] at h1 h2
  have tl := telTyped_of_hasType C.H.inj C.H.ordered (U := b.uvars) (Γ := []) trivial h1
  have tr := telTyped_of_hasType C.H.inj C.H.ordered (U := b.uvars) (Γ := []) trivial h2
  have hext := (VEnv.IsDefEq.extra0 C.hdf ⟨hwf.1.mono C.hle, hwf.2.mono C.hle⟩).weak0 C.henv (Γ := Γ)
  simp only [spec_lamTel_eq, spec_forallTel_eq] at hext
  have hT1 := paramArgs_ann C.H.toEtaBase hΓ
  have eS : (b.Sd b.nparams).subst (tσ .id (vars d 0 b.nparams)) = b.Sd d := by
    simpa using Sd_subst_ps hd (b := b) []
  have hT2 : TelArgs env₁ b.uvars Γ [b.Sd b.nparams] (tσ .id (vars d 0 b.nparams)) [y]
      ((tσ .id (vars d 0 b.nparams)).cons y) := .cons (by rw [eS]; exact hy) .nil
  have hT := hT1.append hT2
  have hbl := beta_tel C.H.ordered hok hT .nil tl
  have hbr := beta_tel C.H.ordered hok hT .nil tr
  rw [VExpr.subst_id] at hbl hbr
  have hch := defeq_appN_tel (telArgs_mono C.hle hT) (by rw [VExpr.subst_id]; exact hext)
  have hmain := ((hbl.mono C.hle).symm.trans hch).trans (hbr.mono C.hle)
  have eσ : (tσ .id (vars d 0 b.nparams)).cons y = tσ .id (vars d 0 b.nparams ++ [y]) := tσ_snoc ..
  rw [eσ] at hmain
  have hx : (var (b.nparams + 1) b.nparams).subst (tσ .id (vars d 0 b.nparams ++ [y])) = y := by
    have hv : var (b.nparams + 1) b.nparams = .bvar 0 := by simp [var]
    rw [hv]
    show tσ .id (vars d 0 b.nparams ++ [y]) 0 = y
    rw [tσ_ps]; simp
  have hres : (b.Sd (b.nparams + 1)).subst (tσ .id (vars d 0 b.nparams ++ [y])) = b.Sd d := by
    simpa using Sd_subst_ps hd (b := b) [y]
  have hmk : (appN (.const c.name (ownLevels b.uvars)) (vars (b.nparams + 1) 0 b.nparams ++
      (List.range c.fields.length).map (b.projVM 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams)))).subst
        (tσ .id (vars d 0 b.nparams ++ [y])) =
      appN (.const c.name (ownLevels b.uvars)) (vars d 0 b.nparams ++
        (List.range c.fields.length).map (b.projVM 0 c d y)) := by
    rw [subst_appN']
    simp only [VExpr.subst, List.map_append, List.map_map]
    have h1 := subst_vars_ps hd [y]
    simp only [List.length_singleton] at h1
    rw [h1]
    congr 2
    refine List.map_congr_left fun a ha => ?_
    have ha' : a < c.fields.length := List.mem_range.1 ha
    exact projVM_subst_nat C.H C.H.hc C.hctx ha' hd y
  rw [hx, hmk, hres] at hmain
  exact hmain

end SBlock
end Soulgem.Spec
