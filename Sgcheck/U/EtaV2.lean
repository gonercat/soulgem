module

public import Sgcheck.U.EtaV
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # The minor of `etaFieldTy` at the constructor's fields -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Lean4Lean.VEnv.EtaTyped Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor}

theorem place_psiA {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) {i : Nat} (hi : i < c.fields.length) :
    b.place' (b.nparams + i) d (d + c.fields.length) (c.fields[i]!).ty = (c.fields[i]!).ty.subst (b.psiA c d i) := by
  have hcl := F.fclosed i hi
  unfold place' Spec.place
  rw [remap_eq_subst, spec_subst0]
  refine Lean4Lean.VEnv.Glued.subst_congr_closed hcl fun k hk => ?_
  simp only [psiA, σ1]
  by_cases hka : k < i
  · rw [ite_eq_left hka, ite_eq_right (by omega)]; congr 1; omega
  · rw [ite_eq_right hka, ite_eq_left (by omega)]; congr 1; omega


theorem tsub_e' {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) {a : Nat} (ha : a < c.fields.length)
    (h : a < (b.etaFields c d).length) (ts : List VExpr) (hts : a ≤ ts.length) :
    ((b.etaFields c d)[a]).subst (tσ .id (ts.take a)) =
      (consumeAnn (c.fields[a]!).ty).subst (tσ .id (vars d 0 b.nparams ++ ts.take a)) := by
  rw [← etaField_eq_subst F hd ha h, VExpr.subst_subst]
  have hl : (ts.take a).length = a := by simp; omega
  refine Lean4Lean.VEnv.Glued.subst_congr_closed (closedN_consumeAnn _ (F.fclosed a ha)) fun k hk => ?_
  simp only [VExpr.Subst.comp]
  rw [liftN_subst_apply, tσ_ps]
  by_cases hka : k < a
  · rw [ite_eq_left hka, dite_eq_left (by omega)]
    simp only [VExpr.subst]
    rw [tσ_apply, dite_eq_left (by omega)]
  · rw [ite_eq_right hka, dite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [VExpr.liftN, liftVar, VExpr.subst]
    rw [ite_eq_right (Nat.not_lt_zero _), tσ_apply, dite_eq_right (by omega)]
    simp only [var, hl, VExpr.Subst.id]
    congr 1; omega

theorem projVM_ann {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaEnv kp E b c) {Γ : List VExpr} {d : Nat} {y : VExpr}
    (hΓ : b.ParamCtx Γ d) (hok : OnCtx Γ (E.IsType b.uvars)) (hy : E.HasType b.uvars Γ y (b.Sd d))
    {a : Nat} (ha : a < c.fields.length) :
    E.HasType b.uvars Γ (b.projVM kp 0 c d y a) ((consumeAnn (c.fields[a]!).ty).subst (b.rhoH kp c d y a)) := by
  have h1 := projAt_of_pieces H.toEtaBase ha (pieces_all H a ha) hΓ hok hy
  have W := seH H.toEtaBase (i := a) (by omega) (fun j hj => projAt_of_pieces H.toEtaBase (by omega)
    (pieces_all H j (by omega))) hΓ hok hy
  obtain ⟨hA, v, hv0⟩ := H.hFt a ha
  have hret := H.inj.retype H.ordered W.wf hv0 hA
  have hsub := hret.substDF H.ordered W.wf hok W
  exact .defeqDF hsub h1

theorem tσ_rhoH {kp : Soulgem.Spec.KProfile} {d : Nat} (hd : b.nparams ≤ d) (y : VExpr) {a : Nat} (ha : a ≤ c.fields.length) :
    ∀ k < b.nparams + a, tσ .id (vars d 0 b.nparams ++
      (((List.range c.fields.length).map (b.projVM kp 0 c d y)).take a)) k = b.rhoH kp c d y a k := by
  intro k hk
  have hl : (((List.range c.fields.length).map (b.projVM kp 0 c d y)).take a).length = a := by simp; omega
  rw [tσ_ps]
  simp only [rhoH]
  by_cases hka : k < a
  · rw [dite_eq_left (by omega), ite_eq_left hka, List.getElem_reverse]
    simp only [List.getElem_take, List.getElem_map, List.getElem_range, List.length_take, List.length_map,
      List.length_range]
    congr 2; omega
  · rw [dite_eq_right (by omega), ite_eq_right hka, hl, ite_eq_left (by omega)]
    simp only [var]; congr 1; omega

theorem projArgs {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaEnv kp E b c) {Γ : List VExpr} {d : Nat} {y : VExpr}
    (hΓ : b.ParamCtx Γ d) (hok : OnCtx Γ (E.IsType b.uvars)) (hy : E.HasType b.uvars Γ y (b.Sd d)) :
    TelArgs E b.uvars Γ (b.etaFields c d) .id ((List.range c.fields.length).map (b.projVM kp 0 c d y))
      (tσ .id ((List.range c.fields.length).map (b.projVM kp 0 c d y))) := by
  refine TelArgs.of_get _ _ _ (by simp [etaFields]) fun a h1 h2 => ?_
  have h3 : a < c.fields.length := by simpa [etaFields] using h1
  have hl : a ≤ ((List.range c.fields.length).map (b.projVM kp 0 c d y)).length := by simp; omega
  rw [tsub_e' H.facts hΓ.2.1 h3 h1 _ hl]
  have := projVM_ann H hΓ hok hy h3
  have e : (consumeAnn (c.fields[a]!).ty).subst (tσ .id (vars d 0 b.nparams ++
      (((List.range c.fields.length).map (b.projVM kp 0 c d y)).take a))) =
      (consumeAnn (c.fields[a]!).ty).subst (b.rhoH kp c d y a) :=
    Lean4Lean.VEnv.Glued.subst_congr_closed (closedN_consumeAnn _ (H.facts.fclosed a h3))
      (tσ_rhoH hΓ.2.1 y (by omega))
  rw [e]
  simpa using this

theorem res_subst2 {d : Nat} (hd : b.nparams ≤ d) (M : VExpr) (ts : List VExpr) (hlen : ts.length = c.fields.length) :
    ((M.liftN c.fields.length 0).app (b.mkTm c d)).subst (tσ .id ts) =
      M.app (appN (.const c.name (ownLevels b.uvars)) (vars d 0 b.nparams ++ ts)) := by
  simp only [VExpr.subst]
  congr 1
  · rw [Lean4Lean.VEnv.Glued.subst_liftN_skip]
    have : (fun i => tσ .id ts (i + c.fields.length)) = VExpr.Subst.id := by
      funext i; rw [tσ_apply, dite_eq_right (by omega), hlen]; simp [VExpr.Subst.id]
    rw [this, VExpr.subst_id]
  · unfold mkTm
    rw [subst_appN']
    simp only [VExpr.subst]
    congr 1
    rw [List.map_append]
    congr 1
    · apply List.ext_getElem (by simp [vars])
      intro k h1 h2
      simp only [List.getElem_map]
      rw [vars_getElem _ _ _ _ (by simpa [vars] using h1), vars_getElem _ _ _ _ (by simpa [vars] using h1)]
      have hk : k < b.nparams := by simpa [vars] using h1
      simp only [var, Nat.zero_add]
      rw [VExpr.subst, tσ_apply, dite_eq_right (by omega), hlen]
      simp only [VExpr.Subst.id]; congr 1; omega
    · apply List.ext_getElem (by simp [vars, hlen])
      intro k h1 h2
      simp only [List.getElem_map]
      rw [vars_getElem _ _ _ _ (by simpa [vars] using h1)]
      have hk : k < c.fields.length := by simpa [vars] using h1
      simp only [var]
      rw [VExpr.subst, tσ_apply, dite_eq_left (by omega), List.getElem_reverse]
      congr 1; omega

theorem body_subst {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) (y : VExpr) {i : Nat} (hi : i < c.fields.length) :
    ((c.fields[i]!).ty.subst (b.psiA c d i)).subst (tσ .id ((List.range c.fields.length).map (b.projVM kp 0 c d y))) =
      (c.fields[i]!).ty.subst (b.rhoH kp c d y i) := by
  rw [VExpr.subst_subst]
  have hlen : ((List.range c.fields.length).map (b.projVM kp 0 c d y)).length = c.fields.length := by simp
  refine Lean4Lean.VEnv.Glued.subst_congr_closed (F.fclosed i hi) fun k hk => ?_
  simp only [VExpr.Subst.comp, psiA, rhoH]
  by_cases hka : k < i
  · rw [ite_eq_left hka, ite_eq_left hka, VExpr.subst, tσ_apply, dite_eq_left (by omega), List.getElem_reverse]
    simp only [List.getElem_map, List.getElem_range, hlen]
    congr 1; omega
  · rw [ite_eq_right hka, ite_eq_right hka, VExpr.subst, tσ_apply, dite_eq_right (by omega), hlen]
    simp only [VExpr.Subst.id]; congr 1; omega

theorem etaFieldTy_conv {kp : Soulgem.Spec.KProfile} {env₁ env : VEnv} {rS : VDefEq} (C : S1Ctx kp env₁ env b c rS) {Γ : List VExpr} {d : Nat}
    {y : VExpr} (hΓ : b.ParamCtx Γ d) (hok : OnCtx Γ (env₁.IsType b.uvars))
    (hy : env₁.HasType b.uvars Γ y (b.Sd d)) {i : Nat} (hi : i < c.fields.length) :
    env.IsDefEq b.uvars Γ (b.etaFieldTy c d y i) ((c.fields[i]!).ty.subst (b.rhoH kp c d y i))
      (.sort (c.fields[i]!).sort) := by
  have H := C.H
  have hnd := hΓ.2.1
  have hS := hy.isType H.ordered hok
  have hh : CtxOK env₁ b Γ d := ⟨hΓ, hok, hS⟩
  obtain ⟨hF, -⟩ := pieces_all H i hi hΓ hok hS
  obtain ⟨u0, hSu⟩ := hS
  have hu := hF.sort_r H.ordered (show OnCtx (b.Sd d :: Γ) (env₁.IsType b.uvars) from ⟨hok, _, hSu⟩)
  have hsu : (VLevel.succ (c.fields[i]!).sort).WF b.uvars := hu
  have hsort : env₁.HasType b.uvars (b.Sd d :: Γ) (.sort (c.fields[i]!).sort) (.sort (.succ (c.fields[i]!).sort)) :=
    .sortDF hu hu rfl
  have hM0 : env₁.HasType b.uvars Γ (.lam (b.Sd d) (.sort (c.fields[i]!).sort))
      (.forallE (b.Sd d) (.sort (.succ (c.fields[i]!).sort))) := .lamDF hSu hsort
  have hΦ := phi_ok H.toEtaBase hh
  have hlenF : (b.etaFields c d).length = c.fields.length := by simp [etaFields]
  have hbody : env₁.HasType b.uvars ((b.etaFields c d).reverse ++ Γ)
      (b.place' (b.nparams + i) d (d + c.fields.length) (c.fields[i]!).ty) (.sort (c.fields[i]!).sort) := by
    rw [place_psiA H.facts hnd hi]
    exact VEnv.HasType.subst H.ordered (seP H.toEtaBase hh i (by omega)) (H.hFt i hi).1 hΦ.2.1
  have hmn : env₁.HasType b.uvars Γ
      (lamTel (b.etaFields c d) (b.place' (b.nparams + i) d (d + c.fields.length) (c.fields[i]!).ty))
      (forallTel (b.etaFields c d) (.app ((VExpr.lam (b.Sd d) (.sort (c.fields[i]!).sort)).liftN c.fields.length 0)
        (b.mkTm c d))) := by
    rw [spec_lamTel_eq, spec_forallTel_eq]
    refine hasType_lamTel (telTyped_of_ctx _ Γ (fun a ha => ?_) ?_)
    · have := (fieldsSubstEq H.ordered H.inj H.facts hΓ hok H.hFt (a + 1) (by omega)).1
      rw [fctx_succ b c d Γ (by omega)] at this
      exact this.2
    · have hsortΦ : env₁.HasType b.uvars (b.Sd (d + c.fields.length) :: ((b.etaFields c d).reverse ++ Γ))
          (.sort (c.fields[i]!).sort) (.sort (.succ (c.fields[i]!).sort)) := .sortDF hu hu rfl
      have hβ := VEnv.IsDefEq.beta hsortΦ (H.mkTyped hh)
      have eM : (VExpr.lam (b.Sd d) (.sort (c.fields[i]!).sort)).liftN c.fields.length 0 =
          .lam (b.Sd (d + c.fields.length)) (.sort (c.fields[i]!).sort) := by
        simp [VExpr.liftN, Sd_liftN d hnd]
      rw [eM]
      exact .defeqDF hβ.symm hbody
  have hlenT : ((List.range c.fields.length).map (b.projVM kp 0 c d y)).length = c.fields.length := by simp
  have hts : ∀ a (h : a < c.fields.length), env₁.HasType b.uvars Γ
      ((((List.range c.fields.length).map (b.projVM kp 0 c d y)))[a]'(by omega))
      ((c.fields[a]!).ty.subst (tσ .id (vars d 0 b.nparams ++
        (((List.range c.fields.length).map (b.projVM kp 0 c d y)).take a)))) := by
    intro a h'
    rw [tsub_proj H.facts H.hc hnd y h']
    simp only [List.getElem_map, List.getElem_range]
    exact projVM0_typedE H hΓ hok hy h'
  have hPe : ∀ k < b.nparams, env.IsType b.uvars (b.params.take k).reverse b.params[k]! ∧
      AnnOK env b.uvars (b.params.take k).reverse b.params[k]! := fun k hk =>
    ⟨(H.hP k hk).1.elim fun u hu => ⟨u, hu.mono C.hle⟩, (H.hP k hk).2.elim fun u hu => ⟨u, hu.mono C.hle⟩⟩
  have hbeta : ∀ x, env₁.HasType b.uvars Γ x (b.Sd d) → env₁.IsDefEq b.uvars Γ
      ((VExpr.lam (b.Sd d) (.sort (c.fields[i]!).sort)).app x) (.sort (c.fields[i]!).sort)
      (.sort (.succ (c.fields[i]!).sort)) := fun x hx => by
    simpa [VExpr.inst] using VEnv.IsDefEq.beta hsort hx
  have hmk := ctorApp_typed H.toEtaBase H.ctorFacts H.ctorC hΓ _ hlenT hts
  have e1 := recCongr C.henv H.facts H.hc (C.hle.constants H.recC) hΓ hPe hsu (hM0.mono C.hle) (hmn.mono C.hle)
    (eta_inst C hΓ hok hy)
  have e2 := iotaApp H.ordered H.inj H.facts H.hc H.iota hΓ hok H.hP hsu hlenT hM0 hmn hts
  have hmn' := hmn
  simp only [spec_lamTel_eq, spec_forallTel_eq] at hmn'
  have tt := telTyped_of_hasType H.inj H.ordered hok hmn'
  have hb := beta_tel H.ordered hok (projArgs H hΓ hok hy) (VEnv.Ctx.SubstEq.id H.ordered hok) tt
  rw [VExpr.subst_id, res_subst2 hnd _ _ hlenT] at hb
  have eb : (b.place' (b.nparams + i) d (d + c.fields.length) (c.fields[i]!).ty).subst (tσ .id ((List.range c.fields.length).map (b.projVM kp 0 c d y))) = (c.fields[i]!).ty.subst (b.rhoH kp c d y i) := by
    rw [place_psiA H.facts hnd hi, body_subst H.facts hnd y hi]
  rw [eb] at hb
  rw [← spec_lamTel_eq] at hb
  have r1 := VEnv.IsDefEq.defeqDF ((hbeta y hy).mono C.hle) e1
  have r2 := VEnv.IsDefEq.defeqDF (hbeta _ hmk) e2
  have r3 := VEnv.IsDefEq.defeqDF (hbeta _ hmk) hb
  exact r1.trans ((r2.trans r3).mono C.hle)


/-! ## Today's motive and the induction -/

/-- The body of the motive `projV` uses for field `i`, by cases of `projV`'s definition. -/
def motV (kp : Soulgem.Spec.KProfile) (b : SBlock) (c : SCtor) (d i : Nat) : VExpr :=
  let n := b.nparams
  let f := c.fields[i]!
  if !c.fieldDep i then b.place' (n + i) d (d + 1) f.ty
  else if b.largeK kp && b.level.isNeverZero && !c.substField i then b.etaFieldTy c (d + 1) (var (d + 1) d) i
  else subst (fun j => if j < i then b.projV kp c (d + 1) (var (d + 1) d) (i - 1 - j)
      else var (d + 1) (n - 1 - (j - i))) f.ty

theorem projV_eq {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) (y : VExpr) (d i : Nat) :
    b.projV kp c d y i = appN (.const (b.recName 0) ((c.fields[i]!).sort :: ownLevels b.uvars))
      (vars d 0 b.nparams ++ [.lam (b.Sd d) (b.motV kp c d i), b.mnTm c d i, y]) := by
  rw [projV]
  simp only [F.large, ite_true, motV, mnTm, Sd, dite_eq_ite]

/-- The substitution of field `i`'s context by `projV` of the earlier fields. -/
def rhoV (kp : Soulgem.Spec.KProfile) (b : SBlock) (c : SCtor) (D : Nat) (y : VExpr) (a : Nat) : VExpr.Subst := fun k =>
  if k < a then b.projV kp c D y (a - 1 - k) else .bvar ((k - a) + (D - b.nparams))

theorem rhoV_tail {kp : Soulgem.Spec.KProfile} (D : Nat) (y : VExpr) (a : Nat) : (b.rhoV kp c D y (a + 1)).tail = b.rhoV kp c D y a := by
  funext k
  simp only [VExpr.Subst.tail, rhoV]
  by_cases h : k < a
  · rw [ite_eq_left (by omega), ite_eq_left h, show a + 1 - 1 - (k + 1) = a - 1 - k by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h]; congr 1; omega

/-- `projV` of field `j` is `projVM 0` of it, at every context and major. -/
def PV (kp : Soulgem.Spec.KProfile) (env₁ env : VEnv) (b : SBlock) (c : SCtor) (j : Nat) : Prop :=
  ∀ {Γ : List VExpr} {d : Nat} {y : VExpr}, b.ParamCtx Γ d → OnCtx Γ (env₁.IsType b.uvars) →
    env₁.HasType b.uvars Γ y (b.Sd d) →
    env.IsDefEq b.uvars Γ (b.projV kp c d y j) (b.projVM kp 0 c d y j) ((c.fields[j]!).ty.subst (b.rhoH kp c d y j))

theorem seV {kp : Soulgem.Spec.KProfile} {env₁ env : VEnv} {rS : VDefEq} (C : S1Ctx kp env₁ env b c rS) {i : Nat} (hi : i ≤ c.fields.length)
    (IH : ∀ j < i, PV kp env₁ env b c j) {Γ : List VExpr} {d : Nat} {y : VExpr} (hΓ : b.ParamCtx Γ d)
    (hok : OnCtx Γ (env₁.IsType b.uvars)) (hy : env₁.HasType b.uvars Γ y (b.Sd d)) :
    VEnv.Ctx.SubstEq env b.uvars Γ (b.rhoV kp c d y i) (b.rhoH kp c d y i) (b.fieldCtx c i) := by
  have hok' : OnCtx Γ (env.IsType b.uvars) := OnCtx.mono (fun ⟨u, hu⟩ => ⟨u, hu.mono C.hle⟩) hok
  induction i with
  | zero =>
    have := paramSubst hΓ hok'
    simp only [fieldCtx, List.take_zero, List.map_nil, List.append_nil]
    have e : b.rhoV kp c d y 0 = fun k => VExpr.bvar (k + (d - b.nparams)) := by funext k; simp [rhoV]
    have e' : b.rhoH kp c d y 0 = fun k => VExpr.bvar (k + (d - b.nparams)) := by funext k; simp [rhoH]
    rw [e, e']; exact this
  | succ a ih =>
    have ha : a < c.fields.length := by omega
    have W := ih (by omega) (fun j hj => IH j (by omega))
    rw [fieldCtx_succ b c ha]
    refine .cons (by rw [rhoV_tail, rhoH_tail]; exact W) ((C.H.hFt a ha).1.mono C.hle) ?_
    rw [rhoV_tail]
    have h1 := IH a (by omega) hΓ hok hy
    have hsub := ((C.H.hFt a ha).1.mono C.hle).substDF C.henv W.wf hok' W
    simp only [rhoV, rhoH, VExpr.Subst.head]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show a + 1 - 1 - 0 = a by omega]
    exact .defeqDF hsub.symm h1

theorem projV_conv {kp : Soulgem.Spec.KProfile} {env₁ env : VEnv} {rS : VDefEq} (C : S1Ctx kp env₁ env b c rS) :
    ∀ i, i < c.fields.length → PV kp env₁ env b c i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro hi Γ d y hΓ hok hy
  have H := C.H
  have hnd := hΓ.2.1
  have hS := hy.isType H.ordered hok
  have hh : CtxOK env₁ b Γ d := ⟨hΓ, hok, hS⟩
  have hok' : OnCtx Γ (env.IsType b.uvars) := OnCtx.mono (fun ⟨u, hu⟩ => ⟨u, hu.mono C.hle⟩) hok
  obtain ⟨hF, hmn⟩ := pieces_all H i hi hΓ hok hS
  obtain ⟨hcons, hz⟩ := ctxOK_cons H.toEtaBase hh
  obtain ⟨u0, hSu⟩ := hS
  have hu := hF.sort_r H.ordered (show OnCtx (b.Sd d :: Γ) (env₁.IsType b.uvars) from ⟨hok, _, hSu⟩)
  have hPe : ∀ k < b.nparams, env.IsType b.uvars (b.params.take k).reverse b.params[k]! ∧
      AnnOK env b.uvars (b.params.take k).reverse b.params[k]! := fun k hk =>
    ⟨(H.hP k hk).1.elim fun u hu => ⟨u, hu.mono C.hle⟩, (H.hP k hk).2.elim fun u hu => ⟨u, hu.mono C.hle⟩⟩
  have eF : (c.fields[i]!).ty.subst (b.rhoF kp c d i) = (c.fields[i]!).ty.subst (b.rhoH kp c (d + 1) (var (d + 1) d) i) := by
    rw [rhoF_eq, subst_rhoG_eq_rhoH (by omega) _ (H.facts.fclosed i hi)]
  have hmot : env.IsDefEq b.uvars (b.Sd d :: Γ) (b.motV kp c d i) ((c.fields[i]!).ty.subst (b.rhoF kp c d i))
      (.sort (c.fields[i]!).sort) := by
    unfold motV
    by_cases hdep : c.fieldDep i = false
    · have e := F_eq (kp := kp) d i c hnd (H.facts.fclosed i hi)
      simp only [hdep, Bool.not_false, ite_true] at e ⊢
      rw [e]
      exact hF.mono C.hle
    · by_cases hD2 : (b.largeK kp && b.level.isNeverZero && !c.substField i) = true
      · simp only [hdep, hD2, ite_true]
        rw [eF]
        exact etaFieldTy_conv C (paramCtx_cons _ hΓ) hcons.2.1 hz hi
      · have hd2 : (b.largeK kp && b.level.isNeverZero && !c.substField i) = false := by simpa using hD2
        simp only [hdep, hd2, ite_false, Bool.false_eq_true]
        have W := seV C (i := i) (by omega) (fun j hj => ih j hj (by omega)) (paramCtx_cons _ hΓ) hcons.2.1 hz
        have hok'' : OnCtx (b.Sd d :: Γ) (env.IsType b.uvars) := OnCtx.mono (fun ⟨u, hu⟩ => ⟨u, hu.mono C.hle⟩) hcons.2.1
        have hsub := ((H.hFt i hi).1.mono C.hle).substDF C.henv W.wf hok'' W
        have e1 : subst (fun j => if j < i then b.projV kp c (d + 1) (var (d + 1) d) (i - 1 - j)
            else var (d + 1) (b.nparams - 1 - (j - i))) (c.fields[i]!).ty =
            (c.fields[i]!).ty.subst (b.rhoV kp c (d + 1) (var (d + 1) d) i) := by
          rw [spec_subst0]
          refine Lean4Lean.VEnv.Glued.subst_congr_closed (H.facts.fclosed i hi) fun k hk => ?_
          simp only [rhoV, var]
          by_cases hki : k < i
          · rw [ite_eq_left hki, ite_eq_left hki]
          · rw [ite_eq_right hki, ite_eq_right hki]; congr 1; omega
        rw [e1, eF]
        simpa using hsub
  have hMot : env.IsDefEq b.uvars Γ (.lam (b.Sd d) (b.motV kp c d i)) (b.Mmot kp c d i)
      (.forallE (b.Sd d) (.sort (c.fields[i]!).sort)) := .lamDF (hSu.mono C.hle) hmot
  have hmnE := hmn
  have hrc := recCongr C.henv H.facts H.hc (C.hle.constants H.recC) hΓ hPe hu hMot.symm (hmn.mono C.hle)
    (hy.mono C.hle)
  rw [← projV_eq H.facts y d i, ← projVM_rec H.hc H.facts hi hnd y] at hrc
  have hF' := hF.mono C.hle
  have hβ := VEnv.IsDefEq.beta hF' (hy.mono C.hle)
  have e : (c.fields[i]!).ty.subst (b.rhoH kp c d y i) = ((c.fields[i]!).ty.subst (b.rhoF kp c d i)).inst y := by
    rw [Mmot_inst H.hc H.facts hi hnd, subst_rhoG_eq_rhoH hnd y (H.facts.fclosed i hi)]
  rw [e]
  exact .defeqDF hβ hrc.symm

end SBlock
#print axioms Soulgem.Spec.SBlock.projV_conv
end Soulgem.Spec
