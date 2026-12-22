module

public import Sgcheck.U.EtaTyped
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level
public import Sgcheck.U.GluedCtor

@[expose] public section

/-! # Typing of `projVM 0`, part 2: the induction on the field index -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor}

/-- The substitution turning field `i`'s type into its type at the major `y` under `D` binders. -/
def rhoG (kp : Soulgem.Spec.KProfile) (b : SBlock) (c : SCtor) (D : Nat) (y : VExpr) (i : Nat) : VExpr.Subst := fun k =>
  if k < i then b.projVM kp 0 c D y (i - 1 - k) else var D (b.nparams - 1 - (k - i))

theorem rhoF_eq {kp : Soulgem.Spec.KProfile} (d i : Nat) : b.rhoF kp c d i = b.rhoG kp c (d + 1) (var (d + 1) d) i := rfl

theorem fieldTy_eq {kp : Soulgem.Spec.KProfile} (d D i : Nat) (hcl : (c.fields[i]!).ty.ClosedN (b.nparams + i)) (y : VExpr) :
    (if !c.fieldDep i then b.place' (b.nparams + i) d D (c.fields[i]!).ty
      else subst (fun k => if h : k < i then
          have : i - 1 - k < i := by omega
          (b.projVM kp) 0 c D y (i - 1 - k)
        else var D (b.nparams - 1 - (k - i))) (c.fields[i]!).ty) =
      (c.fields[i]!).ty.subst (b.rhoG kp c D y i) := by
  split
  · rename_i hnd
    have hnd' : ∀ j < i, hasVar (c.fields[i]!).ty j = false := by
      intro j hj
      simp [SCtor.fieldDep] at hnd
      simpa using hnd j hj
    unfold place' Spec.place
    rw [remap_eq_subst]
    have := subst_congr_hasVar (c.fields[i]!).ty 0 (fun x => .bvar (D - 1 - b.σ1 d (b.nparams + i - 1 - x)))
      (b.rhoG kp c D y i) (fun v hv => by
        rw [Nat.add_zero] at hv
        have hv1 : ¬ v < i := fun h => by rw [hnd' v h] at hv; cases hv
        have hv2 := hasVar_lt _ _ _ hcl hv
        simp only [rhoG, hv1, ite_false, var, σ1]
        rw [ite_eq_left (by omega)]
        congr 1; omega)
    rw [spec_subst0]
    exact this
  · rw [spec_subst0]
    congr 1

theorem fieldAt_eq {kp : Soulgem.Spec.KProfile} (d i : Nat) (hcl : (c.fields[i]!).ty.ClosedN (b.nparams + i)) (y : VExpr) :
    b.fieldAt kp c d y i = (c.fields[i]!).ty.subst (b.rhoG kp c d y i) := by
  rw [← fieldTy_eq d d i hcl y]
  unfold fieldAt
  simp only [dite_eq_ite]


/-- The motive of `projVM 0` at the major's variable, as a term. -/
def Mmot (kp : Soulgem.Spec.KProfile) (b : SBlock) (c : SCtor) (d i : Nat) : VExpr :=
  .lam (b.Sd d) ((c.fields[i]!).ty.subst (b.rhoF kp c d i))

/-- The minor premise of `projVM 0`. -/
def mnTm (b : SBlock) (c : SCtor) (d i : Nat) : VExpr :=
  lamTel (b.etaFields c d) (var (d + c.fields.length) (d + i))

theorem projVM_rec {kp : Soulgem.Spec.KProfile} (hc : b.etaCtor? kp = some c) (F : EtaFacts kp b c) {i : Nat} (hi : i < c.fields.length) {d : Nat}
    (hd : b.nparams ≤ d) (y : VExpr) :
    b.projVM kp 0 c d y i = appN (.const (b.recName 0) ((c.fields[i]!).sort :: ownLevels b.uvars))
      (vars d 0 b.nparams ++ [b.Mmot kp c d i, b.mnTm c d i, y]) := by
  rw [projVM_eq hc d i hd (F.fclosed i hi)]
  simp only [projFn, Mmot, mnTm, Sd, appN, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem Sd_lift (d : Nat) {t : Nat} (h : t + b.nparams ≤ d) : (b.Sd d).liftN 1 t = b.Sd (d + 1) := by
  unfold Sd
  rw [liftN_appN, vars_lift d b.nparams t h]; rfl

theorem Mmot_succ {kp : Soulgem.Spec.KProfile} (hc : b.etaCtor? kp = some c) (F : EtaFacts kp b c) {i : Nat} (hi : i < c.fields.length) {d : Nat}
    (hd : b.nparams ≤ d) : (b.Mmot kp c d i).liftN 1 0 = b.Mmot kp c (d + 1) i := by
  have hFi := F.fclosed i hi
  unfold Mmot
  simp only [VExpr.liftN]
  rw [Sd_lift d (by omega)]
  congr 1
  rw [← VExpr.lift'_consN_skipN, VExpr.lift'_subst]
  refine Lean4Lean.VEnv.Glued.subst_congr_closed hFi fun k hk => ?_
  simp only [VExpr.Subst.lift_r, rhoF]
  by_cases hki : k < i
  · simp only [hki, ite_true]
    rw [projVM_eq hc (d + 1) _ (by omega) (F.fclosed _ (by omega)), projVM_eq hc (d + 2) _ (by omega) (F.fclosed _ (by omega))]
    simp only [VExpr.lift'_consN_skipN, VExpr.liftN, var]
    rw [projFn_succ hc F.fclosed (i - 1 - k) (by omega) (d + 1) 1 (by omega)]
    simp [liftVar]
  · simp only [hki, ite_false]
    rw [VExpr.lift'_consN_skipN]
    exact liftN_var (d + 1) _ 1 (by omega)

theorem Mmot_liftN {kp : Soulgem.Spec.KProfile} (hc : b.etaCtor? kp = some c) (F : EtaFacts kp b c) {i : Nat} (hi : i < c.fields.length) {d : Nat}
    (hd : b.nparams ≤ d) : ∀ k, (b.Mmot kp c d i).liftN k 0 = b.Mmot kp c (d + k) i
  | 0 => by simp
  | k + 1 => by
    rw [← VExpr.liftN_liftN, Mmot_liftN hc F hi hd k]
    exact Mmot_succ hc F hi (by omega)

theorem Mmot_inst {kp : Soulgem.Spec.KProfile} (hc : b.etaCtor? kp = some c) (F : EtaFacts kp b c) {i : Nat} (hi : i < c.fields.length) {d : Nat}
    (hd : b.nparams ≤ d) (w : VExpr) :
    ((c.fields[i]!).ty.subst (b.rhoF kp c d i)).inst w = (c.fields[i]!).ty.subst (b.rhoG kp c d w i) := by
  rw [VExpr.inst_eq, VExpr.subst_subst]
  refine Lean4Lean.VEnv.Glued.subst_congr_closed (F.fclosed i hi) fun k hk => ?_
  simp only [VExpr.Subst.comp, rhoF, rhoG]
  by_cases hki : k < i
  · simp only [hki, ite_true]
    rw [projVM_eq hc (d + 1) _ (by omega) (F.fclosed _ (by omega)), projVM_eq hc d _ hd (F.fclosed _ (by omega))]
    simp only [VExpr.subst, var]
    rw [projFn_succ hc F.fclosed (i - 1 - k) (by omega) d 0 (by omega), ← VExpr.inst_eq, VExpr.inst_liftN]
    rw [show d + 1 - 1 - d = 0 by omega]
    rfl
  · simp only [hki, ite_false]
    simp only [var, VExpr.subst, VExpr.Subst.one]
    obtain ⟨j, hj⟩ : ∃ j, d + 1 - 1 - (b.nparams - 1 - (k - i)) = j + 1 := ⟨d - 1 - (b.nparams - 1 - (k - i)), by omega⟩
    rw [hj]
    show VExpr.bvar j = _
    congr 1; omega


/-! ## The environment's facts, and the substitutions -/

/-- A context the typing reads: the parameters, the block's type applied to them, a well-formed context. -/
def CtxOK (E : VEnv) (b : SBlock) (Γ : List VExpr) (d : Nat) : Prop :=
  b.ParamCtx Γ d ∧ OnCtx Γ (E.IsType b.uvars) ∧ E.IsType b.uvars Γ (b.Sd d)

/-- What `projVM 0`'s typing reads of the environment: the recursor, the ι rule, the parameters and the fields. -/
structure EtaBase (kp : Soulgem.Spec.KProfile) (E : VEnv) (b : SBlock) (c : SCtor) : Prop where
  ordered : E.Ordered
  inj : E.InjChain
  facts : EtaFacts kp b c
  hc : b.etaCtor? kp = some c
  recC : E.constants (b.recName 0) = some ⟨b.recUvars kp, b.recType kp 0⟩
  iota : E.defeqs (b.iota kp 0 0)
  hP : ∀ i < b.nparams, E.IsType b.uvars (b.params.take i).reverse b.params[i]! ∧
    AnnOK E b.uvars (b.params.take i).reverse b.params[i]!
  hFt : ∀ a < c.fields.length,
    E.HasType b.uvars (b.fieldCtx c a) (c.fields[a]!).ty (.sort (c.fields[a]!).sort) ∧
    AnnOK E b.uvars (b.fieldCtx c a) (c.fields[a]!).ty

structure EtaEnv (kp : Soulgem.Spec.KProfile) (E : VEnv) (b : SBlock) (c : SCtor) : Prop extends EtaBase kp E b c where
  ctorFacts : CtorFacts E b 0 0
  ctorC : E.constants c.name = some ⟨b.uvars, c.type⟩
  mkTyped : ∀ {Γ : List VExpr} {d : Nat}, CtxOK E b Γ d →
    E.HasType b.uvars ((b.etaFields c d).reverse ++ Γ) (b.mkTm c d) (b.Sd (d + c.fields.length))

/-- The same substitution with the parameter part written as a shift, which is what `paramSubst` gives. -/
def rhoH (kp : Soulgem.Spec.KProfile) (b : SBlock) (c : SCtor) (D : Nat) (y : VExpr) (a : Nat) : VExpr.Subst := fun k =>
  if k < a then b.projVM kp 0 c D y (a - 1 - k) else .bvar ((k - a) + (D - b.nparams))

theorem rhoH_tail {kp : Soulgem.Spec.KProfile} (D : Nat) (y : VExpr) (a : Nat) : (b.rhoH kp c D y (a + 1)).tail = b.rhoH kp c D y a := by
  funext k
  simp only [VExpr.Subst.tail, rhoH]
  by_cases h : k < a
  · rw [ite_eq_left (by omega), ite_eq_left h, show a + 1 - 1 - (k + 1) = a - 1 - k by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h]; congr 1; omega

theorem subst_rhoG_eq_rhoH {kp : Soulgem.Spec.KProfile} {D : Nat} (hD : b.nparams ≤ D) (y : VExpr) {a : Nat} {X : VExpr}
    (hX : X.ClosedN (b.nparams + a)) : X.subst (b.rhoG kp c D y a) = X.subst (b.rhoH kp c D y a) := by
  refine Lean4Lean.VEnv.Glued.subst_congr_closed hX fun k hk => ?_
  simp only [rhoG, rhoH]
  by_cases h : k < a
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [var]
    congr 1; omega

/-- `projVM 0` at field `j` is typed, in every context. -/
def ProjAt (kp : Soulgem.Spec.KProfile) (E : VEnv) (b : SBlock) (c : SCtor) (j : Nat) : Prop :=
  ∀ {Γ : List VExpr} {d : Nat} {y : VExpr}, b.ParamCtx Γ d → OnCtx Γ (E.IsType b.uvars) →
    E.HasType b.uvars Γ y (b.Sd d) → E.HasType b.uvars Γ (b.projVM kp 0 c d y j) ((c.fields[j]!).ty.subst (b.rhoH kp c d y j))

theorem seH {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {i : Nat} (hi : i ≤ c.fields.length)
    (hproj : ∀ j < i, ProjAt kp E b c j) {Γ : List VExpr} {d : Nat} {y : VExpr} (hΓ : b.ParamCtx Γ d)
    (hok : OnCtx Γ (E.IsType b.uvars)) (hy : E.HasType b.uvars Γ y (b.Sd d)) :
    VEnv.Ctx.SubstEq E b.uvars Γ (b.rhoH kp c d y i) (b.rhoH kp c d y i) (b.fieldCtx c i) := by
  induction i with
  | zero =>
    have := paramSubst hΓ hok
    simp only [fieldCtx, List.take_zero, List.map_nil, List.append_nil]
    have e : b.rhoH kp c d y 0 = fun k => VExpr.bvar (k + (d - b.nparams)) := by funext k; simp [rhoH]
    rw [e]; exact this
  | succ a ih =>
    have ha : a < c.fields.length := by omega
    have W := ih (by omega) (fun j hj => hproj j (by omega))
    rw [fieldCtx_succ b c ha]
    refine .cons (by rw [rhoH_tail]; exact W) (H.hFt a ha).1 ?_
    rw [rhoH_tail]
    have := hproj a (by omega) hΓ hok hy
    simp only [rhoH, VExpr.Subst.head]
    rw [ite_eq_left (by omega), show a + 1 - 1 - 0 = a by omega]
    exact this


/-- The two typed pieces of field `i`'s projection, in every context: the motive's body and the minor premise. -/
def Pieces (kp : Soulgem.Spec.KProfile) (E : VEnv) (b : SBlock) (c : SCtor) (i : Nat) : Prop :=
  ∀ {Γ : List VExpr} {d : Nat}, b.ParamCtx Γ d → OnCtx Γ (E.IsType b.uvars) → E.IsType b.uvars Γ (b.Sd d) →
    E.HasType b.uvars (b.Sd d :: Γ) ((c.fields[i]!).ty.subst (b.rhoF kp c d i)) (.sort (c.fields[i]!).sort) ∧
    E.HasType b.uvars Γ (b.mnTm c d i)
      (forallTel (b.etaFields c d) (.app ((b.Mmot kp c d i).liftN c.fields.length 0) (b.mkTm c d)))

theorem projAt_of_pieces {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {i : Nat} (hi : i < c.fields.length)
    (hP : Pieces kp E b c i) : ProjAt kp E b c i := by
  intro Γ d y hΓ hok hy
  have hS := hy.isType H.ordered hok
  obtain ⟨hF, hmn⟩ := hP hΓ hok hS
  obtain ⟨u0, hSu⟩ := hS
  have hu := hF.sort_r H.ordered (show OnCtx (b.Sd d :: Γ) (E.IsType b.uvars) from ⟨hok, _, hSu⟩)
  have hM : E.HasType b.uvars Γ (b.Mmot kp c d i) (.forallE (b.Sd d) (.sort (c.fields[i]!).sort)) := .lamDF hSu hF
  have hrec := recApp H.ordered H.facts H.hc H.recC hΓ H.hP hu hM hmn hy
  have hβ := VEnv.IsDefEq.beta hF hy
  have e : (c.fields[i]!).ty.subst (b.rhoH kp c d y i) = ((c.fields[i]!).ty.subst (b.rhoF kp c d i)).inst y := by
    rw [Mmot_inst H.hc H.facts hi hΓ.2.1, subst_rhoG_eq_rhoH hΓ.2.1 y (H.facts.fclosed i hi)]
  rw [projVM_rec H.hc H.facts hi hΓ.2.1, e]
  exact .defeqDF hβ hrec


/-! ## The context of the η fields -/

theorem fctx_full (d : Nat) (Γ : List VExpr) : b.fctx c d Γ c.fields.length = (b.etaFields c d).reverse ++ Γ := by
  have hlen : (b.etaFields c d).length = c.fields.length := by simp [etaFields]
  unfold fctx
  rw [List.take_of_length_le (by omega)]

theorem Sd_liftN (d : Nat) (hd : b.nparams ≤ d) : ∀ k, (b.Sd d).liftN k 0 = b.Sd (d + k)
  | 0 => by simp
  | k + 1 => by
    rw [← VExpr.liftN_liftN, Sd_liftN d hd k]
    exact Sd_lift (d + k) (by omega)

theorem phi_ok {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {Γ : List VExpr} {d : Nat} (h : CtxOK E b Γ d) :
    CtxOK E b ((b.etaFields c d).reverse ++ Γ) (d + c.fields.length) := by
  obtain ⟨hΓ, hok, hS⟩ := h
  have hlen : (b.etaFields c d).length = c.fields.length := by simp [etaFields]
  refine ⟨⟨by simp [hlen, hΓ.1]; omega, by have := hΓ.2.1; omega, ?_⟩, ?_, ?_⟩
  · have h1 := hΓ.2.2
    have e : d + c.fields.length - b.nparams = (d - b.nparams) + c.fields.length := by have := hΓ.2.1; omega
    rw [e, List.drop_append, List.drop_eq_nil_of_le (by simp [hlen]), List.nil_append]
    simp only [List.length_reverse, hlen, Nat.add_sub_cancel]
    exact h1
  · have := (fieldsSubstEq H.ordered H.inj H.facts hΓ hok H.hFt c.fields.length (Nat.le_refl _)).1
    rwa [fctx_full] at this
  · obtain ⟨u, hu⟩ := hS
    refine ⟨u, ?_⟩
    have := hu.weakN H.ordered (n := (b.etaFields c d).reverse.length) (k := 0) (.zero (b.etaFields c d).reverse rfl)
    simpa [hlen, Sd_liftN d hΓ.2.1, VExpr.liftN] using this


/-! ## The fields as variables -/

theorem liftN_subst0 (e : VExpr) (σ : VExpr.Subst) : ∀ m, (e.subst σ).liftN m 0 = e.subst (fun k => (σ k).liftN m 0)
  | 0 => by simp
  | m + 1 => by
    rw [VExpr.liftN_succ, liftN_subst0 e σ m, VExpr.lift_eq_lift']
    have := VExpr.lift'_subst (e := e) (σ := fun k => (σ k).liftN m 0) (ρ := .skip .refl)
    rw [this]
    congr 1; funext k
    simp only [VExpr.Subst.lift_r]
    rw [VExpr.liftN_succ, VExpr.lift_eq_lift']

def psiA (b : SBlock) (c : SCtor) (d a : Nat) : VExpr.Subst := fun k =>
  if k < a then .bvar (c.fields.length - a + k) else .bvar ((k - a) + (d + c.fields.length - b.nparams))

theorem psiA_tail (d a : Nat) (ha : a + 1 ≤ c.fields.length) : (b.psiA c d (a + 1)).tail = b.psiA c d a := by
  funext k
  simp only [VExpr.Subst.tail, psiA]
  by_cases h : k < a
  · rw [ite_eq_left (by omega), ite_eq_left h]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right h]; congr 1; omega

theorem psi_eta {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {d : Nat} (hd : b.nparams ≤ d) {a : Nat} (ha : a < c.fields.length)
    (h : a < (b.etaFields c d).length) :
    ((b.etaFields c d)[a]).liftN (c.fields.length - a) 0 = (consumeAnn (c.fields[a]!).ty).subst (b.psiA c d a) := by
  rw [← etaField_eq_subst F hd ha h, liftN_subst0]
  refine Lean4Lean.VEnv.Glued.subst_congr_closed (closedN_consumeAnn _ (F.fclosed a ha)) fun k hk => ?_
  rw [liftN_subst_apply]
  simp only [psiA]
  by_cases hka : k < a
  · rw [ite_eq_left hka, ite_eq_left hka]; simp [VExpr.liftN, liftVar]
  · rw [ite_eq_right hka, ite_eq_right hka]
    simp only [VExpr.liftN, liftVar]
    simp; omega


theorem fieldVar_typed {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {Γ : List VExpr} {d : Nat} (h : CtxOK E b Γ d) {a : Nat}
    (ha : a < c.fields.length)
    (W : VEnv.Ctx.SubstEq E b.uvars ((b.etaFields c d).reverse ++ Γ) (b.psiA c d a) (b.psiA c d a) (b.fieldCtx c a)) :
    E.HasType b.uvars ((b.etaFields c d).reverse ++ Γ) (var (d + c.fields.length) (d + a))
      ((c.fields[a]!).ty.subst (b.psiA c d a)) ∧
    E.HasType b.uvars ((b.etaFields c d).reverse ++ Γ) (var (d + c.fields.length) (d + a))
      ((consumeAnn (c.fields[a]!).ty).subst (b.psiA c d a)) := by
  have hlen : (b.etaFields c d).length = c.fields.length := by simp [etaFields]
  have hlt : a < (b.etaFields c d).length := by omega
  have hlk := lookup_rev_eq (b.etaFields c d) Γ a hlt
  have hv := (phi_ok H h).2.1
  have hvar : (var (d + c.fields.length) (d + a)) = .bvar ((b.etaFields c d).length - 1 - a) := by
    simp only [var, hlen]; congr 1; omega
  rw [hvar]
  have e2 : (b.etaFields c d).length - a = c.fields.length - a := by omega
  rw [e2] at hlk
  have hb : E.HasType b.uvars ((b.etaFields c d).reverse ++ Γ) (.bvar ((b.etaFields c d).length - 1 - a))
      ((consumeAnn (c.fields[a]!).ty).subst (b.psiA c d a)) := by
    rw [← psi_eta H.facts h.1.2.1 ha hlt]
    exact .bvar hlk
  obtain ⟨hA, v, hv0⟩ := H.hFt a ha
  have hret := H.inj.retype H.ordered W.wf hv0 hA
  have hsub := hret.substDF H.ordered W.wf hv W
  exact ⟨.defeqDF hsub.symm hb, hb⟩


theorem psiA_zero (d : Nat) : b.psiA c d 0 = fun k => .bvar (k + (d + c.fields.length - b.nparams)) := by
  funext k; simp [psiA]

theorem seP {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {Γ : List VExpr} {d : Nat} (h : CtxOK E b Γ d) :
    ∀ a ≤ c.fields.length, VEnv.Ctx.SubstEq E b.uvars ((b.etaFields c d).reverse ++ Γ) (b.psiA c d a)
      (b.psiA c d a) (b.fieldCtx c a)
  | 0, _ => by
    have hΦ := phi_ok H h
    have := paramSubst hΦ.1 hΦ.2.1
    simp only [fieldCtx, List.take_zero, List.map_nil, List.append_nil]
    rw [psiA_zero]
    exact this
  | a + 1, ha => by
    have ha' : a < c.fields.length := by omega
    have W := seP H h a (by omega)
    rw [fieldCtx_succ b c ha']
    refine .cons (by rw [psiA_tail d a ha]; exact W) (H.hFt a ha').1 ?_
    rw [psiA_tail d a ha]
    have := (fieldVar_typed H h ha' W).1
    have e : (b.psiA c d (a + 1)).head = var (d + c.fields.length) (d + a) := by
      simp only [VExpr.Subst.head, psiA, var]; rw [ite_eq_left (by omega)]; congr 1; omega
    rw [e]
    exact this


/-! ## Substitutions at the η fields' variables -/

theorem tσ_take (D d nf a : Nat) (ha : a ≤ nf) (j : Nat) :
    tσ .id ((vars D d nf).take a) j = if j < a then var D (d + (a - 1 - j)) else .bvar (j - a) := by
  have hl : ((vars D d nf).take a).length = a := by simp [vars]; omega
  rw [tσ_apply]
  by_cases hj : j < a
  · rw [dite_eq_left (by omega), ite_eq_left hj]
    rw [List.getElem_reverse]
    simp only [vars, List.getElem_take, List.getElem_map, List.getElem_range, List.length_take, List.length_map,
      List.length_range]
    congr 2; omega
  · rw [dite_eq_right (by omega), ite_eq_right hj]
    simp only [hl, VExpr.Subst.id]

theorem tsub_f {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {D d : Nat} (hD : D = d + c.fields.length) (hd : b.nparams ≤ d)
    {a : Nat} (ha : a < c.fields.length) :
    (c.fields[a]!).ty.subst (tσ .id (vars D 0 b.nparams ++ (vars D d c.fields.length).take a)) =
      (c.fields[a]!).ty.subst (b.psiA c d a) := by
  refine Lean4Lean.VEnv.Glued.subst_congr_closed (F.fclosed a ha) fun k hk => ?_
  have hl : ((vars D d c.fields.length).take a).length = a := by simp [vars]; omega
  rw [tσ_ps]
  simp only [psiA]
  by_cases hka : k < a
  · rw [dite_eq_left (by omega), ite_eq_left hka]
    rw [List.getElem_reverse]
    simp only [vars, List.getElem_take, List.getElem_map, List.getElem_range, List.length_take, List.length_map,
      List.length_range, var]
    congr 1; omega
  · rw [dite_eq_right (by omega), ite_eq_right hka, hl, ite_eq_left (by omega)]
    simp only [var]; congr 1; omega


theorem tsub_e {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) {D d : Nat} (hD : D = d + c.fields.length) (hd : b.nparams ≤ d)
    {a : Nat} (ha : a < c.fields.length) (h : a < (b.etaFields c D).length) :
    ((b.etaFields c D)[a]).subst (tσ .id ((vars D d c.fields.length).take a)) =
      (consumeAnn (c.fields[a]!).ty).subst (b.psiA c d a) := by
  rw [← etaField_eq_subst F (by omega) ha h, VExpr.subst_subst]
  refine Lean4Lean.VEnv.Glued.subst_congr_closed (closedN_consumeAnn _ (F.fclosed a ha)) fun k hk => ?_
  simp only [VExpr.Subst.comp]
  rw [liftN_subst_apply]
  simp only [psiA]
  by_cases hka : k < a
  · rw [ite_eq_left hka, ite_eq_left hka]
    simp only [VExpr.subst]
    rw [tσ_take D d c.fields.length a (by omega), ite_eq_left hka]
    simp only [var]; congr 1; omega
  · rw [ite_eq_right hka, ite_eq_right hka]
    simp only [VExpr.liftN, liftVar, VExpr.subst]
    rw [ite_eq_right (Nat.not_lt_zero _)]
    rw [tσ_take D d c.fields.length a (by omega), ite_eq_right (by omega)]
    congr 1; omega

theorem res_subst {D d : Nat} (hD : D = d + c.fields.length) (hd : b.nparams ≤ d) (M : VExpr) :
    ((M.liftN c.fields.length 0).app (b.mkTm c D)).subst (tσ .id (vars D d c.fields.length)) =
      M.app (b.mkTm c d) := by
  have hl : (vars D d c.fields.length).length = c.fields.length := by simp [vars]
  simp only [VExpr.subst]
  congr 1
  · rw [Lean4Lean.VEnv.Glued.subst_liftN_skip]
    have : (fun i => tσ .id (vars D d c.fields.length) (i + c.fields.length)) = VExpr.Subst.id := by
      funext i; rw [tσ_apply, dite_eq_right (by omega), hl]; simp [VExpr.Subst.id]
    rw [this, VExpr.subst_id]
  · unfold mkTm
    rw [subst_appN']
    simp only [VExpr.subst]
    subst hD
    congr 1
    rw [List.map_append]
    congr 1
    · apply List.ext_getElem (by simp [vars])
      intro k h1 h2
      simp only [List.getElem_map]
      rw [vars_getElem _ _ _ _ (by simpa [vars] using h1), vars_getElem _ _ _ _ (by simpa [vars] using h1)]
      have hk : k < b.nparams := by simpa [vars] using h1
      simp only [var, Nat.zero_add]
      rw [VExpr.subst, tσ_apply, dite_eq_right (by omega), hl]
      simp only [VExpr.Subst.id]; congr 1; omega
    · apply List.ext_getElem (by simp [vars])
      intro k h1 h2
      simp only [List.getElem_map]
      rw [vars_getElem _ _ _ _ (by simpa [vars] using h1), vars_getElem _ _ _ _ (by simpa [vars] using h1)]
      have hk : k < c.fields.length := by simpa [vars] using h1
      simp only [var]
      rw [VExpr.subst, tσ_apply, dite_eq_left (by omega), List.getElem_reverse]
      simp only [vars, List.getElem_map, List.getElem_range, List.length_map, List.length_range, var]
      congr 2 <;> omega


/-! ## ι at the η fields' variables -/

/-- In `Φ` (the η fields over `Γ`), `projVM 0` of the constructor applied to the field variables is the field. -/
def IotaAt (kp : Soulgem.Spec.KProfile) (E : VEnv) (b : SBlock) (c : SCtor) (a : Nat) : Prop :=
  ∀ {Γ : List VExpr} {d : Nat}, CtxOK E b Γ d →
    E.IsDefEq b.uvars ((b.etaFields c d).reverse ++ Γ) (b.projVM kp 0 c (d + c.fields.length) (b.mkTm c d) a)
      (var (d + c.fields.length) (d + a)) ((c.fields[a]!).ty.subst (b.rhoH kp c (d + c.fields.length) (b.mkTm c d) a))

theorem arg_typed {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {Γ : List VExpr} (hok : OnCtx Γ (E.IsType b.uvars))
    {M a S T : VExpr} (hM : E.HasType b.uvars Γ M (.forallE S T)) (hty : E.IsType b.uvars Γ (.app M a)) :
    E.HasType b.uvars Γ a S := by
  obtain ⟨u, hu⟩ := hty
  obtain ⟨A', B', hf, ha⟩ := VEnv.HasType.app_inv H.ordered hok hu
  obtain ⟨w, hw⟩ := H.inj.uniq H.ordered hok hf hM
  obtain ⟨⟨v, hv⟩, -⟩ := H.inj.forallE_inv' H.ordered hok ⟨_, hw⟩
  exact .defeqDF hv ha

theorem iotaAt_gen {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {a : Nat} (ha : a < c.fields.length)
    (hP : Pieces kp E b c a) {Φ : List VExpr} {d : Nat} (hnd : b.nparams ≤ d) (hΦ : CtxOK E b Φ (d + c.fields.length))
    (hv1 : ∀ a' (_h' : a' < c.fields.length), E.HasType b.uvars Φ (var (d + c.fields.length) (d + a'))
      ((c.fields[a']!).ty.subst (b.psiA c d a')))
    (hv2 : ∀ a' (_h' : a' < c.fields.length), E.HasType b.uvars Φ (var (d + c.fields.length) (d + a'))
      ((consumeAnn (c.fields[a']!).ty).subst (b.psiA c d a'))) :
    E.IsDefEq b.uvars Φ (b.projVM kp 0 c (d + c.fields.length) (b.mkTm c d) a)
      (var (d + c.fields.length) (d + a)) ((c.fields[a]!).ty.subst (b.rhoH kp c (d + c.fields.length) (b.mkTm c d) a)) := by
  have hlen : (vars (d + c.fields.length) d c.fields.length).length = c.fields.length := by simp [vars]
  obtain ⟨hF, hmn⟩ := hP hΦ.1 hΦ.2.1 hΦ.2.2
  obtain ⟨u0, hSu⟩ := hΦ.2.2
  have hu := hF.sort_r H.ordered (show OnCtx (b.Sd (d + c.fields.length) :: Φ)
    (E.IsType b.uvars) from ⟨hΦ.2.1, _, hSu⟩)
  have hM : E.HasType b.uvars Φ (b.Mmot kp c (d + c.fields.length) a)
      (.forallE (b.Sd (d + c.fields.length)) (.sort (c.fields[a]!).sort)) := .lamDF hSu hF
  have hvar : ∀ a' (h' : a' < c.fields.length), (vars (d + c.fields.length) d c.fields.length)[a']'(by simpa [vars] using h')
      = var (d + c.fields.length) (d + a') := fun a' h' => vars_getElem _ _ _ _ _
  have hts : ∀ a' (h' : a' < c.fields.length), E.HasType b.uvars Φ
      ((vars (d + c.fields.length) d c.fields.length)[a']'(by simpa [vars] using h'))
      ((c.fields[a']!).ty.subst (tσ .id (vars (d + c.fields.length) 0 b.nparams ++
        (vars (d + c.fields.length) d c.fields.length).take a'))) := by
    intro a' h'
    rw [tsub_f H.facts rfl hnd h', hvar a' h']
    exact hv1 a' h'
  have hio := iotaApp H.ordered H.inj H.facts H.hc H.iota hΦ.1 hΦ.2.1 H.hP hu hlen hM hmn hts
  have hmn' := hmn
  simp only [mnTm, spec_lamTel_eq, spec_forallTel_eq] at hmn'
  have tt := telTyped_of_hasType H.inj H.ordered hΦ.2.1 hmn'
  have targs : VEnv.EtaTyped.TelArgs E b.uvars Φ (b.etaFields c (d + c.fields.length)) .id
      (vars (d + c.fields.length) d c.fields.length)
      (tσ .id (vars (d + c.fields.length) d c.fields.length)) := by
    refine VEnv.EtaTyped.TelArgs.of_get _ _ _ (by simp [etaFields, hlen]) fun a' h1 h2 => ?_
    have h3 : a' < c.fields.length := by simpa [etaFields] using h1
    rw [tsub_e H.facts rfl hnd h3 h1, hvar a' h3]
    exact hv2 a' h3
  have hb := VEnv.EtaTyped.beta_tel H.ordered hΦ.2.1 targs (VEnv.Ctx.SubstEq.id H.ordered hΦ.2.1) tt
  rw [VExpr.subst_id] at hb
  have ebody : (var (d + c.fields.length + c.fields.length) (d + c.fields.length + a)).subst
      (tσ .id (vars (d + c.fields.length) d c.fields.length)) = var (d + c.fields.length) (d + a) := by
    simp only [var, VExpr.subst]
    rw [tσ_apply, dite_eq_left (by omega), List.getElem_reverse, vars_getElem _ _ _ _ _]
    simp only [var]; congr 1; omega
  rw [ebody, res_subst rfl hnd] at hb
  have hmk := arg_typed H hΦ.2.1 hM (VEnv.IsDefEq.isType H.ordered hΦ.2.1 hio)
  have hβ := VEnv.IsDefEq.beta hF hmk
  have e : (c.fields[a]!).ty.subst (b.rhoH kp c (d + c.fields.length) (b.mkTm c d) a) =
      ((c.fields[a]!).ty.subst (b.rhoF kp c (d + c.fields.length) a)).inst (b.mkTm c d) := by
    rw [Mmot_inst H.hc H.facts ha (by omega), subst_rhoG_eq_rhoH (by omega) _ (H.facts.fclosed a ha)]
  rw [projVM_rec H.hc H.facts ha (by omega), e]
  have hb2 : E.IsDefEq b.uvars Φ
      (appN (b.mnTm c (d + c.fields.length) a) (vars (d + c.fields.length) d c.fields.length))
      (var (d + c.fields.length) (d + a)) ((b.Mmot kp c (d + c.fields.length) a).app (b.mkTm c d)) := by
    simpa only [mnTm, spec_lamTel_eq, spec_appN_eq] using hb
  exact .defeqDF hβ (hio.trans hb2)

theorem iotaAt_of_pieces {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {a : Nat} (ha : a < c.fields.length)
    (hP : Pieces kp E b c a) : IotaAt kp E b c a := by
  intro Γ d h
  have hΦ := phi_ok H h
  exact iotaAt_gen H ha hP h.1.2.1 hΦ
    (fun a' h' => (fieldVar_typed H h h' (seP H h a' (by omega))).1)
    (fun a' h' => (fieldVar_typed H h h' (seP H h a' (by omega))).2)


/-! ## The induction on the field index -/

theorem paramCtx_cons {Γ : List VExpr} {d : Nat} (A : VExpr) (hΓ : b.ParamCtx Γ d) : b.ParamCtx (A :: Γ) (d + 1) := by
  obtain ⟨h1, h2, h3⟩ := hΓ
  refine ⟨by simp [h1], by omega, ?_⟩
  rw [show d + 1 - b.nparams = (d - b.nparams) + 1 by omega, List.drop_succ_cons]
  exact h3

theorem ctxOK_cons {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {Γ : List VExpr} {d : Nat} (h : CtxOK E b Γ d) :
    CtxOK E b (b.Sd d :: Γ) (d + 1) ∧ E.HasType b.uvars (b.Sd d :: Γ) (var (d + 1) d) (b.Sd (d + 1)) := by
  obtain ⟨hΓ, hok, hS⟩ := h
  have hok' : OnCtx (b.Sd d :: Γ) (E.IsType b.uvars) := ⟨hok, hS⟩
  have hz : E.HasType b.uvars (b.Sd d :: Γ) (var (d + 1) d) (b.Sd (d + 1)) := by
    have : var (d + 1) d = .bvar 0 := by simp [var]
    rw [this, ← Sd_lift d (t := 0) (by have := hΓ.2.1; omega)]
    exact .bvar .zero
  refine ⟨⟨paramCtx_cons _ hΓ, hok', ?_⟩, hz⟩
  obtain ⟨u, hu⟩ := hS
  refine ⟨u, ?_⟩
  have := hu.weakN H.ordered (n := 1) (k := 0) (.zero [b.Sd d] rfl)
  simpa [Sd_liftN d hΓ.2.1 1, VExpr.liftN] using this

theorem sePair {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {i : Nat} (hi : i ≤ c.fields.length)
    (hio : ∀ j < i, IotaAt kp E b c j) {Γ : List VExpr} {d : Nat} (h : CtxOK E b Γ d) :
    VEnv.Ctx.SubstEq E b.uvars ((b.etaFields c d).reverse ++ Γ)
      (b.rhoH kp c (d + c.fields.length) (b.mkTm c d) i) (b.psiA c d i) (b.fieldCtx c i) := by
  induction i with
  | zero =>
    have hΦ := phi_ok H h
    have := paramSubst hΦ.1 hΦ.2.1
    simp only [fieldCtx, List.take_zero, List.map_nil, List.append_nil]
    have e1 : b.rhoH kp c (d + c.fields.length) (b.mkTm c d) 0 = fun k => VExpr.bvar (k + (d + c.fields.length - b.nparams)) := by
      funext k; simp [rhoH]
    rw [e1, psiA_zero]
    exact this
  | succ a ih =>
    have ha : a < c.fields.length := by omega
    have W := ih (by omega) (fun j hj => hio j (by omega))
    rw [fieldCtx_succ b c ha]
    refine .cons (by rw [rhoH_tail, psiA_tail _ _ hi]; exact W) (H.hFt a ha).1 ?_
    rw [rhoH_tail]
    have := hio a (by omega) h
    have e : (b.psiA c d (a + 1)).head = var (d + c.fields.length) (d + a) := by
      simp only [VExpr.Subst.head, psiA, var]; rw [ite_eq_left (by omega)]; congr 1; omega
    rw [e]
    simpa only [VExpr.Subst.head, rhoH, Nat.add_sub_cancel, ite_eq_left (Nat.succ_pos a), Nat.sub_zero,
      show a + 1 - 1 - 0 = a from rfl] using this


/-! ## The constructor applied to the field variables is a major -/

theorem onCtx_params {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) :
    ∀ i ≤ b.nparams, OnCtx (b.params.take i).reverse (E.IsType b.uvars)
  | 0, _ => trivial
  | i + 1, hi => by
    have hl : i < b.params.length := by simp [nparams] at hi; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
    refine ⟨onCtx_params H i (by omega), ?_⟩
    simpa [getElem!_pos b.params i hl] using (H.hP i (by omega)).1

theorem conv_weak {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {Γ : List VExpr} {d : Nat} (hΓ : b.ParamCtx Γ d) {k : Nat}
    (hk : k < b.nparams) {A : VExpr}
    (hA : ∃ u, E.IsDefEq b.uvars (b.params.take k).reverse A (consumeAnn b.params[k]!) (.sort u)) :
    ∃ u, E.IsDefEq b.uvars Γ (A.liftN (d - k) 0) ((consumeAnn b.params[k]!).liftN (d - k) 0) (.sort u) := by
  obtain ⟨As, hΓeq, hlen⟩ := hΓ.split hk
  have hkd : k < d := by have := hΓ.2.1; omega
  obtain ⟨u, htr⟩ := hA
  have hw := htr.weakN H.ordered (n := d - k) (k := 0) (Γ' := Γ) (by
    rw [hΓeq]
    have := Ctx.LiftN.zero (n := d - k) (Γ := (b.params.take k).reverse) (As ++ [b.params[k]!])
      (by simp [hlen]; omega)
    simpa using this)
  exact ⟨_, by simpa [VExpr.liftN] using hw⟩

theorem param_conv {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) (hCF : CtorFacts E b 0 0) {Γ : List VExpr} {d : Nat}
    (hΓ : b.ParamCtx Γ d) {k : Nat} (hk : k < b.nparams) :
    ∃ u, E.IsDefEq b.uvars Γ ((((iCtor b 0 0).paramTys b.nparams)[k]!).liftN (d - k) 0)
      ((consumeAnn b.params[k]!).liftN (d - k) 0) (.sort u) := by
  obtain ⟨u, hcp⟩ := hCF.cparams k hk
  obtain ⟨v, hv⟩ := (H.hP k hk).2
  have hret := H.inj.retype H.ordered (onCtx_params H k (by omega)) hv hcp.hasType.2
  exact conv_weak H hΓ hk ⟨_, hcp.trans hret⟩

theorem ctxClosed_params {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) : ∀ i ≤ b.nparams, CtxClosed (b.params.take i).reverse
  | 0, _ => trivial
  | i + 1, hi => by
    have hl : i < b.params.length := by simp [nparams] at hi; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
    refine ⟨ctxClosed_params F i (by omega), ?_⟩
    have := F.pclosed i (by omega)
    rw [getElem!_pos b.params i hl] at this
    show (b.params[i]).ClosedN (b.params.take i).reverse.length
    rwa [List.length_reverse, List.length_take, Nat.min_eq_left (by omega)]

/-! ## The block's type applied to the parameters is a type -/

theorem sd_typed {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c)
    (hcS : E.constants (b.types[0]!).name = some ⟨b.uvars, (b.types[0]!).type⟩)
    (hTy : DefEqTy E b.uvars [] (b.types[0]!).type (forallTel (b.params ++ (b.types[0]!).indices) (.sort b.level)))
    {Γ : List VExpr} {d : Nat} (hΓ : b.ParamCtx Γ d) :
    E.IsType b.uvars Γ (b.Sd d) := by
  have hnd := hΓ.2.1
  have hls : ∀ l ∈ ownLevels b.uvars, l.WF b.uvars := fun l hl =>
    ownLevels_wf b.uvars .zero (by simp [VLevel.WF]) l (List.mem_cons_of_mem _ hl)
  have hconst := VEnv.IsDefEq.constDF (Γ := Γ) hcS hls hls (by simp [ownLevels]) (lvs_refl _)
  obtain ⟨u, hT⟩ := hTy
  have hlw := (hT.levelWF (W := trivial)).1
  have hinst : ((b.types[0]!).type).instL (ownLevels b.uvars) = (b.types[0]!).type := by
    simpa [ownLevels, VLevel.params] using hlw.instL_id
  have e : ({ uvars := b.uvars, type := (b.types[0]!).type } : VConstant).type.instL (ownLevels b.uvars) =
      (b.types[0]!).type := hinst
  rw [e] at hconst
  have hc1 := VEnv.IsDefEq.defeqDF (hT.weak0 H.ordered (Γ := Γ)) hconst
  have hti : (b.types[0]!).indices = [] := H.facts.tidx
  rw [hti, List.append_nil] at hc1
  have targs : VEnv.EtaTyped.TelArgs E b.uvars Γ b.params .id (vars d 0 b.nparams) (tσ .id (vars d 0 b.nparams)) := by
    refine VEnv.EtaTyped.TelArgs.of_get _ _ _ (by simp [vars, nparams]) fun k h1 h2 => ?_
    have hk : k < b.nparams := by simpa [vars] using h2
    obtain ⟨u1, hu⟩ := conv_weak H hΓ hk (A := b.params[k]!) (H.hP k hk).2
    have hv := param_var_typed H.ordered hΓ H.hP hk
    have := VEnv.IsDefEq.defeqDF hu.symm hv
    have hcl := H.facts.pclosed k hk
    rw [getElem!_pos b.params k h1] at hu hcl this
    rw [take_vars _ _ _ (by omega), subst_ps_prefix (by omega) hcl, vars_getElem _ _ _ _ h2, Nat.zero_add]
    exact this
  have := VEnv.EtaTyped.hasType_appN_tel (res := .sort b.level) targs (by
    rw [VExpr.subst_id, ← spec_forallTel_eq]; exact hc1)
  exact ⟨_, by simpa [Sd, spec_appN_eq] using this⟩

theorem fieldArgs_typed {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {Γ : List VExpr} {d : Nat} (h : CtxOK E b Γ d) :
    ∀ a' (h' : a' < c.fields.length), E.HasType b.uvars ((b.etaFields c d).reverse ++ Γ)
      ((vars (d + c.fields.length) d c.fields.length)[a']'(by simpa [vars] using h'))
      ((c.fields[a']!).ty.subst (tσ .id (vars (d + c.fields.length) 0 b.nparams ++
        (vars (d + c.fields.length) d c.fields.length).take a'))) := by
  intro a' h'
  rw [tsub_f H.facts rfl h.1.2.1 h', vars_getElem _ _ _ _ _]
  exact (fieldVar_typed H h h' (seP H h a' (by omega))).1

theorem ctorApp_typed {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) (hCF : CtorFacts E b 0 0)
    (hcc : E.constants c.name = some ⟨b.uvars, c.type⟩) {Γ : List VExpr} {D : Nat} (hΦ1 : b.ParamCtx Γ D)
    (ts : List VExpr) (hlen : ts.length = c.fields.length)
    (hts : ∀ a' (h' : a' < c.fields.length), E.HasType b.uvars Γ (ts[a']'(by omega))
      ((c.fields[a']!).ty.subst (tσ .id (vars D 0 b.nparams ++ ts.take a')))) :
    E.HasType b.uvars Γ (appN (.const c.name (ownLevels b.uvars)) (vars D 0 b.nparams ++ ts))
      (b.Sd D) := by
  have hnd := hΦ1.2.1
  have hCe : iCtor b 0 0 = c := iCtor_eta H.facts
  have hls : ∀ l ∈ ownLevels b.uvars, l.WF b.uvars := fun l hl =>
    ownLevels_wf b.uvars .zero (by simp [VLevel.WF]) l (List.mem_cons_of_mem _ hl)
  have hconst := VEnv.IsDefEq.constDF (Γ := Γ) hcc hls hls (by simp [ownLevels])
    (lvs_refl _)
  obtain ⟨uT, hT⟩ := hCF.typed
  rw [hCe] at hT
  have hlw := (hT.levelWF (W := trivial)).1
  have hinst : (c.type).instL (ownLevels b.uvars) = c.type := by
    simpa [ownLevels, VLevel.params] using hlw.instL_id
  have hshape := hCF.shape
  rw [hCe] at hshape
  have hplen : (c.paramTys b.nparams).length = b.nparams := by have := hCF.plen; rwa [hCe] at this
  have hcpar : ∀ k < b.nparams, DefEqTy E b.uvars (b.params.take k).reverse (c.paramTys b.nparams)[k]! b.params[k]! := by
    have := hCF.cparams; rwa [hCe] at this
  have hconst' : E.HasType b.uvars Γ (.const c.name (ownLevels b.uvars)) c.type := by
    have e : ({ uvars := b.uvars, type := c.type } : VConstant).type.instL (ownLevels b.uvars) = c.type := hinst
    rw [e] at hconst
    exact hconst
  have targs1 : VEnv.EtaTyped.TelArgs E b.uvars Γ (c.paramTys b.nparams) .id
      (vars D 0 b.nparams) (tσ .id (vars D 0 b.nparams)) := by
    refine VEnv.EtaTyped.TelArgs.of_get _ _ _ (by rw [hplen]; simp [vars]) fun k h1 h2 => ?_
    have hk : k < b.nparams := by simpa [vars] using h2
    obtain ⟨u, hu⟩ := param_conv H hCF hΦ1 hk
    rw [hCe] at hu
    have hclos : ((c.paramTys b.nparams)[k]!).ClosedN k := by
      obtain ⟨u', hcp⟩ := hcpar k hk
      have := hcp.closedN H.ordered (ctxClosed_params H.facts k (by omega))
      simpa [List.length_take, Nat.min_eq_left (show k ≤ b.params.length by simp [nparams] at hk ⊢; omega)] using this
    rw [getElem!_pos _ k h1] at hclos hu
    rw [take_vars _ _ _ (by omega), subst_ps_prefix (by omega) hclos]
    have hv := param_var_typed H.ordered hΦ1 H.hP hk
    have := VEnv.IsDefEq.defeqDF hu.symm hv
    rw [vars_getElem _ _ _ _ h2, Nat.zero_add]
    exact this
  have targs2 : VEnv.EtaTyped.TelArgs E b.uvars Γ (c.fields.map (·.ty))
      (tσ .id (vars D 0 b.nparams)) ts
      (tσ (tσ .id (vars D 0 b.nparams)) ts) := by
    refine VEnv.EtaTyped.TelArgs.of_get _ _ _ (by simp [hlen]) fun a' h1 h2 => ?_
    have h3 : a' < c.fields.length := by simpa using h1
    simp only [List.getElem_map]
    rw [← tσ_append_aux]
    rw [← getElem!_pos c.fields a' h3]
    exact hts a' h3
  have tall := targs1.append targs2
  rw [← tσ_append_aux] at tall
  have hf : E.HasType b.uvars Γ (.const c.name (ownLevels b.uvars))
      ((Soulgem.forallTel (c.paramTys b.nparams ++ c.fields.map (·.ty))
        (b.indApp 0 (b.nparams + c.fields.length) c.idx)).subst .id) := by
    rw [VExpr.subst_id, ← spec_forallTel_eq, Soulgem.BlockModel.forallTel_append, ← hshape]
    exact hconst'
  have := VEnv.EtaTyped.hasType_appN_tel tall hf
  have hres : (b.indApp 0 (b.nparams + c.fields.length) c.idx).subst
      (tσ .id (vars D 0 b.nparams ++ ts)) =
      b.Sd D := by
    have hidx : c.idx = [] := H.facts.idx
    simp only [SBlock.indApp, hidx, List.append_nil, subst_appN', Sd, VExpr.subst]
    have := subst_vars_ps (d := D) (n := b.nparams) hnd ts
    rw [hlen] at this
    rw [this]
  rw [hres] at this
  simpa [spec_appN_eq] using this


theorem mk_typed {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) (hCF : CtorFacts E b 0 0)
    (hcc : E.constants c.name = some ⟨b.uvars, c.type⟩) {Γ : List VExpr} {d : Nat} (h : CtxOK E b Γ d) :
    E.HasType b.uvars ((b.etaFields c d).reverse ++ Γ) (b.mkTm c d) (b.Sd (d + c.fields.length)) := by
  have hlen : (vars (d + c.fields.length) d c.fields.length).length = c.fields.length := by simp [vars]
  exact ctorApp_typed H hCF hcc (phi_ok H h).1 _ hlen (fieldArgs_typed H h)

/-! ## `EtaBase` from the block's well-formedness -/

theorem tel_levelWF {E : VEnv} {U : Nat} {As : List VExpr}
    (h : ∀ i (hi : i < As.length), E.IsType U ((As.take i).reverse) As[i]) :
    ∀ i (hi : i < As.length), As[i].LevelWF U := by
  have hc : ∀ i ≤ As.length, OnCtx (As.take i).reverse fun _ A => A.LevelWF U := by
    intro i
    induction i with
    | zero => intro _; trivial
    | succ i ih =>
      intro hi
      have hl : i < As.length := hi
      rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      refine ⟨ih (by omega), ?_⟩
      obtain ⟨_, hT⟩ := h i hl
      exact (hT.levelWF (ih (by omega))).1
  intro i hi
  obtain ⟨_, hT⟩ := h i hi
  exact (hT.levelWF (hc i (by omega))).1

theorem etaBase_of_blockAt {kp : Soulgem.Spec.KProfile} {E : VEnv} (hc : b.etaCtor? kp = some c) (hB : Lean4Lean.VEnv.Glued.BlockAt kp b E)
    (henv : E.Ordered) (hI : E.InjChain) (hiota : E.defeqs (b.iota kp 0 0)) :
    EtaBase kp E b c ∧ CtorFacts E b 0 0 ∧ E.constants c.name = some ⟨b.uvars, c.type⟩ := by
  obtain ⟨env₀, envT, env₂, env₃, hwf, hwt, h2, h3, h3E⟩ := hB
  obtain ⟨t, ht, hi, hl, hcs, hf⟩ := etaCtor_facts hc
  have hnt : b.ntypes = 1 := by simp [ntypes, ht]
  have hq : 0 < (b.types[0]!).ctors.length := by simp [ht, hcs]
  have hTE : envT ≤ E := ((addFold_spec h2).2.2.1.trans (addFold_spec h3).2.2.1).trans h3E
  have hCF := ctorFacts hwf hwt hTE (by omega) hq
  have hCe : iCtor b 0 0 = c := by simp [iCtor, ht, hcs]
  have hcmem : c ∈ b.ctors := by simp [ctors, ht, hcs]
  have hcc : E.constants c.name = some ⟨b.uvars, c.type⟩ :=
    (((addFold_spec h3).2.2.1).trans h3E).constants (addFold_get h2 (List.mem_map.mpr ⟨c, hcmem, rfl⟩))
  have hrec : E.constants (b.recName 0) = some ⟨b.recUvars kp, b.recType kp 0⟩ :=
    h3E.constants (addFold_get h3 (List.mem_map.mpr ⟨0, List.mem_range.2 (by omega), rfl⟩))
  have hidx : c.idx = [] := by
    have := (hwf.syn.ctors 0 (by omega) c (by simp [ht, hcs])).idx_len
    simpa [ht, hi] using this
  have hlv := tel_levelWF (E := E) (U := b.uvars) (fun i hi => by simpa using hCF.midOK i hi)
  have hCFc : ∀ a < c.fields.length, E.HasType b.uvars (b.fieldCtx c a) (c.fields[a]!).ty (.sort (c.fields[a]!).sort) ∧
      AnnOK E b.uvars (b.fieldCtx c a) (c.fields[a]!).ty := by
    have := hCF.fields; rwa [hCe] at this
  have hfac : EtaFacts kp b c := by
    refine ⟨hnt, by simp [ht, hcs], hl, hidx, by simp [ht, hi], recFields_nil hc, ?_, ?_, ?_, ?_⟩
    · intro a ha
      have := hCF.fclosed henv (a := a) (by rw [hCe]; exact ha)
      rwa [hCe] at this
    · intro a ha
      have hlen : b.nparams + a < (b.params ++ (iCtor b 0 0).fields.map (·.ty)).length := by
        rw [hCe]; simp [nparams]; omega
      have := hlv _ hlen
      rw [List.getElem_append_right (by simp [nparams]), List.getElem_map] at this
      simpa [nparams, hCe, getElem!_pos c.fields a ha] using this
    · intro k hk
      have := hCF.pclosed henv hk
      exact this
    · intro k hk
      have hlen : k < (b.params ++ (iCtor b 0 0).fields.map (·.ty)).length := by simp [nparams] at hk ⊢; omega
      have := hlv _ hlen
      rw [List.getElem_append_left (by simpa [nparams] using hk)] at this
      simpa [getElem!_pos b.params k (by simpa [nparams] using hk)] using this
  refine ⟨⟨henv, hI, hfac, hc, hrec, hiota, hCF.params, hCFc⟩, hCF, hcc⟩

theorem pieces_F {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaBase kp E b c) {i : Nat} (hi : i < c.fields.length)
    (hproj : ∀ j < i, ProjAt kp E b c j) {Γ : List VExpr} {d : Nat} (h : CtxOK E b Γ d) :
    E.HasType b.uvars (b.Sd d :: Γ) ((c.fields[i]!).ty.subst (b.rhoF kp c d i)) (.sort (c.fields[i]!).sort) := by
  obtain ⟨hcons, hz⟩ := ctxOK_cons H h
  have W := seH H (i := i) (by omega) hproj hcons.1 hcons.2.1 hz
  have := VEnv.HasType.subst H.ordered W (H.hFt i hi).1 hcons.2.1
  rw [rhoF_eq, subst_rhoG_eq_rhoH (by have := h.1.2.1; omega) _ (H.facts.fclosed i hi)]
  exact this

theorem pieces_all {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaEnv kp E b c) : ∀ i, i < c.fields.length → Pieces kp E b c i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro hi Γ d hΓ hok hS
  have h : CtxOK E b Γ d := ⟨hΓ, hok, hS⟩
  have hnd := hΓ.2.1
  have hproj : ∀ j < i, ProjAt kp E b c j := fun j hj => projAt_of_pieces H.toEtaBase (by omega) (ih j hj (by omega))
  have hio : ∀ j < i, IotaAt kp E b c j := fun j hj => iotaAt_of_pieces H.toEtaBase (by omega) (ih j hj (by omega))
  refine ⟨pieces_F H.toEtaBase hi hproj h, ?_⟩
  have hΦ := phi_ok H.toEtaBase h
  have hlen : (b.etaFields c d).length = c.fields.length := by simp [etaFields]
  rw [Mmot_liftN H.hc H.facts hi hnd, mnTm, spec_lamTel_eq, spec_forallTel_eq]
  refine hasType_lamTel (telTyped_of_ctx _ Γ (fun a ha => ?_) ?_)
  · have := (fieldsSubstEq H.ordered H.inj H.facts hΓ hok H.hFt (a + 1) (by omega)).1
    rw [fctx_succ b c d Γ (by omega)] at this
    exact this.2
  · have hv := (fieldVar_typed H.toEtaBase h hi (seP H.toEtaBase h i (by omega))).1
    have pair := sePair H.toEtaBase (i := i) (by omega) hio h
    have hsub := (H.hFt i hi).1.substDF H.ordered pair.wf hΦ.2.1 pair
    have hF' := pieces_F H.toEtaBase hi hproj hΦ
    have hβ := VEnv.IsDefEq.beta hF' (H.mkTyped h)
    have e : (c.fields[i]!).ty.subst (b.rhoH kp c (d + c.fields.length) (b.mkTm c d) i) =
        ((c.fields[i]!).ty.subst (b.rhoF kp c (d + c.fields.length) i)).inst (b.mkTm c d) := by
      rw [Mmot_inst H.hc H.facts hi (by omega), subst_rhoG_eq_rhoH (by omega) _ (H.facts.fclosed i hi)]
    rw [e] at hsub
    exact .defeqDF (hsub.symm.trans hβ.symm) hv


theorem projVM0_typedE {kp : Soulgem.Spec.KProfile} {E : VEnv} (H : EtaEnv kp E b c) {Γ : List VExpr} {d : Nat} {y : VExpr}
    (hΓ : b.ParamCtx Γ d) (hok : OnCtx Γ (E.IsType b.uvars)) (hy : E.HasType b.uvars Γ y (b.Sd d))
    {i : Nat} (hi : i < c.fields.length) :
    E.HasType b.uvars Γ (b.projVM kp 0 c d y i) (b.fieldAt kp c d y i) := by
  have := projAt_of_pieces H.toEtaBase hi (pieces_all H i hi) hΓ hok hy
  rw [fieldAt_eq d i (H.facts.fclosed i hi) y, subst_rhoG_eq_rhoH hΓ.2.1 y (H.facts.fclosed i hi)]
  exact this

theorem projVM0_typed {kp : Soulgem.Spec.KProfile} {env₀ env₁ : VEnv} {c : SCtor} (hwf : b.WF env₀)
    (hadd : b.add kp env₀ = some env₁) (hc : b.etaCtor? kp = some c) (henv₁ : env₁.Ordered) (hI : env₁.InjChain)
    {Γ : List VExpr} {d : Nat} {y : VExpr} (hΓ : b.ParamCtx Γ d) (hΓok : OnCtx Γ (env₁.IsType b.uvars))
    (hy : env₁.HasType b.uvars Γ y (appN (.const (b.types[0]!).name (ownLevels b.uvars)) (vars d 0 b.nparams)))
    {i : Nat} (hi : i < c.fields.length) :
    env₁.HasType b.uvars Γ (b.projVM kp 0 c d y i) (b.fieldAt kp c d y i) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec hadd
  obtain ⟨t, ht, -, -, hcs, -⟩ := etaCtor_facts hc
  have hB : BlockAt kp b (iotaFold kp b e₃) := ⟨_, e₁, e₂, e₃, hwf, h1, h2, h3, le_iotaFold b e₃⟩
  have hiota := iota_mem_iotaFold (kp := kp) b e₃ (d := 0) (q := 0) (by simp [ntypes, ht]) (by simp [ht, hcs])
  obtain ⟨Hb, hCF, hcc⟩ := etaBase_of_blockAt hc hB henv₁ hI hiota
  exact projVM0_typedE ⟨Hb, hCF, hcc, fun h => mk_typed Hb hCF hcc h⟩ hΓ hΓok hy hi

/-! ## The `projVM 0` rule is well-formed -/

theorem tsub_proj {kp : Soulgem.Spec.KProfile} (F : EtaFacts kp b c) (_hc : b.etaCtor? kp = some c) {D : Nat} (_hD : b.nparams ≤ D) (y : VExpr)
    {a : Nat} (ha : a < c.fields.length) :
    (c.fields[a]!).ty.subst (tσ .id (vars D 0 b.nparams ++
      (((List.range c.fields.length).map (b.projVM kp 0 c D y)).take a))) = b.fieldAt kp c D y a := by
  rw [fieldAt_eq D a (F.fclosed a ha) y]
  have hl : (((List.range c.fields.length).map (b.projVM kp 0 c D y)).take a).length = a := by simp; omega
  refine Lean4Lean.VEnv.Glued.subst_congr_closed (F.fclosed a ha) fun k hk => ?_
  rw [tσ_ps]
  simp only [rhoG]
  by_cases hka : k < a
  · rw [dite_eq_left (by omega), ite_eq_left hka, List.getElem_reverse]
    simp only [List.getElem_take, List.getElem_map, List.getElem_range, List.length_take, List.length_map,
      List.length_range]
    congr 2; omega
  · rw [dite_eq_right (by omega), ite_eq_right hka, hl, ite_eq_left (by omega)]

theorem etaRuleS_eq {kp : Soulgem.Spec.KProfile} (hc : b.etaCtor? kp = some c) : b.etaRuleS kp = some
    { uvars := b.uvars,
      lhs := lamTel (b.params ++ [b.Sd b.nparams]) (var (b.nparams + 1) b.nparams),
      rhs := lamTel (b.params ++ [b.Sd b.nparams]) (appN (.const c.name (ownLevels b.uvars))
        (vars (b.nparams + 1) 0 b.nparams ++
          (List.range c.fields.length).map (b.projVM kp 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams)))),
      type := forallTel (b.params ++ [b.Sd b.nparams]) (b.Sd (b.nparams + 1)) } := by
  unfold etaRuleS
  rw [hc]
  rfl

open Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested in
theorem etaRuleS_wf {kp : Soulgem.Spec.KProfile} {env₀ env₁ : VEnv} {rS : VDefEq} (hwf : b.WF env₀)
    (hadd : b.add kp env₀ = some env₁) (hS : b.etaRuleS kp = some rS) (henv₁ : env₁.Ordered) (hI : env₁.InjChain) :
    rS.WF env₁ := by
  obtain ⟨c, hc⟩ : ∃ c, b.etaCtor? kp = some c := by
    cases h : b.etaCtor? kp with
    | none => simp [etaRuleS, h] at hS
    | some c => exact ⟨c, rfl⟩
  rw [etaRuleS_eq hc] at hS
  cases hS
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec hadd
  obtain ⟨t, ht, -, -, hcs, -⟩ := etaCtor_facts hc
  have hB : BlockAt kp b (iotaFold kp b e₃) := ⟨_, e₁, e₂, e₃, hwf, h1, h2, h3, le_iotaFold b e₃⟩
  have hiota := iota_mem_iotaFold (kp := kp) b e₃ (d := 0) (q := 0) (by simp [ntypes, ht]) (by simp [ht, hcs])
  obtain ⟨Hb, hCF, hcc⟩ := etaBase_of_blockAt hc hB henv₁ hI hiota
  have hTe : e₁ ≤ iotaFold kp b e₃ := ((addFold_spec h2).2.2.1.trans (addFold_spec h3).2.2.1).trans (le_iotaFold b e₃)
  have hcS : (iotaFold kp b e₃).constants (b.types[0]!).name = some ⟨b.uvars, (b.types[0]!).type⟩ := by
    rw [withTypes_eq] at h1
    have hmem : ((b.types[0]!).name, ({ uvars := b.uvars, type := (b.types[0]!).type } : VConstant)) ∈ typeConsts b :=
      List.mem_map.mpr ⟨b.types[0]!, by simp [ht], rfl⟩
    exact hTe.constants (addFold_get h1 hmem)
  have h0T : env₀ ≤ e₁ := by
    have h := h1
    rw [withTypes_eq] at h
    exact (addFold_spec h).2.2.1
  have h0E : env₀ ≤ iotaFold kp b e₃ := h0T.trans hTe
  have hTy : DefEqTy (iotaFold kp b e₃) b.uvars [] (b.types[0]!).type
      (forallTel (b.params ++ (b.types[0]!).indices) (.sort b.level)) := by
    obtain ⟨-, ⟨u, hu⟩⟩ := hwf.types (b.types[0]!) (by simp [ht])
    exact ⟨u, hu.mono h0E⟩
  have hPC : b.ParamCtx b.params.reverse b.nparams := ⟨by simp [nparams], Nat.le_refl _, by simp⟩
  have hok0 : OnCtx b.params.reverse ((iotaFold kp b e₃).IsType b.uvars) := by
    have := onCtx_params Hb b.nparams (Nat.le_refl _)
    rwa [show b.nparams = b.params.length from rfl, List.take_length] at this
  have hS0 := sd_typed Hb hcS hTy hPC
  have hctx : CtxOK (iotaFold kp b e₃) b b.params.reverse b.nparams := ⟨hPC, hok0, hS0⟩
  obtain ⟨hcons, hz⟩ := ctxOK_cons Hb hctx
  have H1 : ∀ a (ha : a < (b.params ++ [b.Sd b.nparams]).length),
      (iotaFold kp b e₃).IsType b.uvars (((b.params ++ [b.Sd b.nparams]).take a).reverse ++ [])
        (b.params ++ [b.Sd b.nparams])[a] := by
    intro a ha
    by_cases han : a < b.nparams
    · rw [List.take_append_of_le_length (by simp [nparams] at han ⊢; omega), List.append_nil,
        List.getElem_append_left (by simpa [nparams] using han)]
      have := (Hb.hP a han).1
      rwa [getElem!_pos b.params a (by simpa [nparams] using han)] at this
    · have han' : a = b.nparams := by simp [nparams] at ha han ⊢; omega
      subst han'
      have e1 : (b.params ++ [b.Sd b.params.length]).take b.params.length = b.params := by
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      simpa [nparams, e1] using hS0
  have hlenD : ((List.range c.fields.length).map (b.projVM kp 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams))).length
      = c.fields.length := by simp
  have hEE : EtaEnv kp (iotaFold kp b e₃) b c := ⟨Hb, hCF, hcc, fun h => mk_typed Hb hCF hcc h⟩
  have hPC' := paramCtx_cons (b.Sd b.nparams) hPC
  have H2r : (iotaFold kp b e₃).HasType b.uvars (b.Sd b.nparams :: b.params.reverse)
      (appN (.const c.name (ownLevels b.uvars)) (vars (b.nparams + 1) 0 b.nparams ++
        (List.range c.fields.length).map (b.projVM kp 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams))))
      (b.Sd (b.nparams + 1)) := by
    refine ctorApp_typed Hb hCF hcc hPC' _ hlenD fun a' h' => ?_
    rw [tsub_proj Hb.facts hc (by omega) _ h']
    simp only [List.getElem_map, List.getElem_range]
    exact projVM0_typedE hEE hPC' hcons.2.1 hz h'
  refine ⟨?_, ?_⟩
  · have := hasType_lamTel (telTyped_of_ctx (b.params ++ [b.Sd b.nparams]) [] H1 (by simpa [List.reverse_append] using hz))
    simpa only [spec_lamTel_eq, spec_forallTel_eq] using this
  · have := hasType_lamTel (telTyped_of_ctx (b.params ++ [b.Sd b.nparams]) [] H1 (by simpa [List.reverse_append] using H2r))
    simpa only [spec_lamTel_eq, spec_forallTel_eq] using this

end SBlock
end Soulgem.Spec
