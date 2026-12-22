module

public import Sgcheck.U.EtaCanon2
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Structure η: the uniform projections of a major -/


open Lean4Lean Lean4Lean.VEnv in
theorem seLvl {env : VEnv} {U U' : Nat} (hE : env.Ordered) {Γ₀ : List VExpr} (h0 : OnCtx Γ₀ (env.IsType U))
    {ls0 ls : List VLevel} (hwf0 : ∀ l ∈ ls0, l.WF U) (hwf : ∀ l ∈ ls, l.WF U)
    (eq : List.Forall₂ (· ≈ ·) ls0 ls) :
    ∀ {Γ : List VExpr}, OnCtx Γ (env.IsType U') → ∀ {σ σ' : VExpr.Subst},
      Ctx.SubstEq env U Γ₀ σ σ' (Γ.map (VExpr.instL ls0)) → Ctx.SubstEq env U Γ₀ σ σ' (Γ.map (VExpr.instL ls))
  | [], _, _, _, _ => .nil
  | A :: Γ, ⟨hΓ, hA⟩, σ, σ', W => by
    rw [List.map_cons] at W ⊢
    cases W with
    | cons hW hA0 hh =>
      have ih := seLvl hE h0 hwf0 hwf eq hΓ hW
      obtain ⟨u, hu⟩ := hA
      refine .cons (u := u.inst ls) ih ?_ ?_
      · exact (hu.instL hwf)
      · have hI := IsDefEq.instL_r hE hΓ hwf0 hwf eq hu
        have hI2 := hI.substDF hE hW.left.wf h0 hW.left
        exact .defeqDF (by simpa [VExpr.instL, VExpr.subst] using hI2) hh


open Lean4Lean Lean4Lean.VEnv in
theorem seSymm {env : VEnv} {U : Nat} (hE : env.Ordered) {Γ₀ : List VExpr} (h0 : OnCtx Γ₀ (env.IsType U))
    {σ σ' : VExpr.Subst} {Γ : List VExpr} (W : Ctx.SubstEq env U Γ₀ σ σ' Γ) : Ctx.SubstEq env U Γ₀ σ' σ Γ := by
  induction W with
  | nil => exact .nil
  | @cons σ σ' Γ A u hW hA hh ih =>
    refine .cons ih hA ?_
    have hAeq := hA.substDF hE hW.left.wf h0 hW
    exact .defeqDF hAeq hh.symm


open Lean4Lean Lean4Lean.VEnv in
theorem onCtx_levelWF {env : VEnv} {U : Nat} : ∀ {Γ : List VExpr}, OnCtx Γ (env.IsType U) →
    OnCtx Γ fun _ A => A.LevelWF U
  | [], _ => trivial
  | _A :: _Γ, ⟨h, _u, hu⟩ => ⟨onCtx_levelWF h, (hu.levelWF (onCtx_levelWF h)).1⟩

open Lean4Lean Lean4Lean.VEnv in
theorem levelWF_appN_const : ∀ (as : List VExpr) (f : VExpr) {U : Nat},
    (Glued.appN f as).LevelWF U → f.LevelWF U
  | [], _f, _, h => h
  | a :: as, f, _, h => (levelWF_appN_const as (.app f a) h).1

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor} {K : Base} {E : VEnv}

/-- The rule's `a`-th projection of a major, read at the substitution `σ` (the parameters, then the major). -/
def projm (kp : Soulgem.Spec.KProfile) (b : SBlock) (c : SCtor) (ls : List VLevel) (σ : VExpr.Subst) (a : Nat) : VExpr :=
  ((b.projVM kp 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams) a).instL ls).subst σ

/-- The projections `0 .. a-1` of a major, in order. -/
def projms (kp : Soulgem.Spec.KProfile) (b : SBlock) (c : SCtor) (ls : List VLevel) (σ : VExpr.Subst) (a : Nat) : List VExpr :=
  (List.range a).map (b.projm kp c ls σ)

theorem projms_length {kp : Soulgem.Spec.KProfile} (ls : List VLevel) (σ : VExpr.Subst) (a : Nat) : (b.projms kp c ls σ a).length = a := by
  simp [projms]

theorem rhoH_projm {kp : Soulgem.Spec.KProfile} (_F : EtaFacts kp b c) (ls : List VLevel) (σP : VExpr.Subst) (m : VExpr) (a : Nat) :
    ∀ k < b.nparams + a, (((b.rhoH kp c (b.nparams + 1) (var (b.nparams + 1) b.nparams) a) k).instL ls).subst
        (σP.cons m) = tσ σP (b.projms kp c ls (σP.cons m) a) k := by
  intro k hk
  have hl := projms_length (kp := kp) (b := b) (c := c) ls (σP.cons m) a
  rw [tσ_apply]
  simp only [hl, rhoH]
  by_cases h : k < a
  · simp only [h, ite_true, dite_eq_left h, projms]
    simp [List.getElem_reverse, List.getElem_map, List.getElem_range, projm]
  · simp only [h, ite_false]
    simp only [VExpr.instL, VExpr.subst, VExpr.Subst.cons]
    rw [show k - a + (b.nparams + 1 - b.nparams) = (k - a) + 1 by omega]
    rfl

theorem projm_typed {kp : Soulgem.Spec.KProfile} (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv kp E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) {σP : VExpr.Subst}
    (W0 : Ctx.SubstEq K.env K.U K.Γ σP σP (b.params.reverse.map (VExpr.instL ls))) {m : VExpr}
    (hm : K.env.HasType K.U K.Γ m (((b.Sd b.nparams).instL ls).subst σP)) {a : Nat} (ha : a < c.fields.length) :
    K.env.HasType K.U K.Γ (b.projm kp c ls (σP.cons m) a)
      (((c.fields[a]!).ty.instL ls).subst (tσ σP (b.projms kp c ls (σP.cons m) a))) := by
  obtain ⟨hcons, hz⟩ := ctxOK_cons H.toEtaBase hctx
  obtain ⟨uS, huS⟩ := hctx.2.2
  have Wm : Ctx.SubstEq K.env K.U K.Γ (σP.cons m) (σP.cons m) ((b.Sd b.nparams :: b.params.reverse).map (VExpr.instL ls)) :=
    .cons (u := uS.inst ls) W0 ((huS.instL hls).mono hle) hm
  have hty := projVM0_typedE H hcons.1 hcons.2.1 hz ha
  have hr1 := substK hKo hΓ₀ hle hls hty Wm
  rw [fieldAt_rhoH H.facts (Nat.le_succ _) _ ha, instL_subst_subst] at hr1
  rw [subst_congr_closed ((H.facts.fclosed a ha).instL (ls := ls)) (rhoH_projm H.facts ls σP m a)] at hr1
  exact hr1


def chainEnts (as : List (VExpr × VExpr)) (ts : List VExpr) : List (VExpr × VExpr × List Tok) :=
  as.map (fun p => (p.1, p.2, [])) ++ [(.sort .zero, .sort .zero, []), (.sort .zero, .sort .zero, [])] ++
    ts.map (fun t => (t, t, []))

theorem chainEnts_length (as : List (VExpr × VExpr)) (ts : List VExpr) :
    (chainEnts as ts).length = as.length + 2 + ts.length := by simp [chainEnts]; omega

theorem chainEnts_take {as : List (VExpr × VExpr)} {ts : List VExpr} {n : Nat} (h : as.length = n) :
    (chainEnts as ts).take n = as.map (fun p => (p.1, p.2, [])) := by
  subst h; simp [chainEnts]

theorem chainEnts_drop {as : List (VExpr × VExpr)} {ts : List VExpr} {n : Nat} (h : as.length = n) :
    (chainEnts as ts).drop (n + 2) = ts.map (fun t => (t, t, [])) := by
  subst h
  have e : chainEnts as ts = as.map (fun p => (p.1, p.2, [])) ++
      ([(.sort .zero, .sort .zero, []), (.sort .zero, .sort .zero, [])] ++ ts.map (fun t => (t, t, []))) := by
    simp [chainEnts]
  rw [e, List.drop_append]
  simp

theorem chainEnts_σ {as : List (VExpr × VExpr)} {ts : List VExpr} {n : Nat} (h : as.length = n) :
    entσ .id ((chainEnts as ts).take n ++ (chainEnts as ts).drop (n + 2)) = tσ .id (as.map Prod.snd ++ ts) := by
  rw [chainEnts_take h, chainEnts_drop h, entσ_eq_tσ]
  simp [entArgs, Function.comp_def]

theorem chainEnts_σP {as : List (VExpr × VExpr)} {ts : List VExpr} {n : Nat} (h : as.length = n) :
    entσ .id ((chainEnts as ts).take n) = tσ .id (as.map Prod.snd) := by
  rw [chainEnts_take h, entσ_eq_tσ]
  simp [entArgs, Function.comp_def]

/-- The constructor applied to a chain's parameters and field terms. -/
def mkAt (b : SBlock) (c : SCtor) (ls : List VLevel) (as : List (VExpr × VExpr)) (ts : List VExpr) : VExpr :=
  ((b.mkTm c b.nparams).instL ls).subst (tσ .id (as.map Prod.snd ++ ts))

theorem projm_mk {kp : Soulgem.Spec.KProfile} (H : EtaEnv kp E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls rls : List VLevel}
    (hrls : blockLs kp b rls = ls) {as : List (VExpr × VExpr)} {ts : List VExpr} (hA : as.length = b.nparams)
    (hT : ts.length = c.fields.length) {a : Nat} (ha : a < c.fields.length) :
    ((b.projB kp c a).instL ls).subst ((tσ .id (as.map Prod.snd)).cons (b.mkAt c ls as ts)) =
      ((b.projVM kp 0 c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a).instL ls).subst
        (tσ .id (as.map Prod.snd ++ ts)) := by
  have hes : (chainEnts as ts).length = b.nparams + 2 + c.fields.length := by
    rw [chainEnts_length, hA, hT]
  have := projVM_tau H hctx rls hes ha
  rw [hrls, chainEnts_σ hA, chainEnts_σP hA] at this
  rw [this]
  unfold mkAt mkA
  rw [hrls, chainEnts_σ hA]


theorem projms_succ {kp : Soulgem.Spec.KProfile} (ls : List VLevel) (σ : VExpr.Subst) (a : Nat) :
    b.projms kp c ls σ (a + 1) = b.projms kp c ls σ a ++ [b.projm kp c ls σ a] := by
  simp [projms, List.range_succ]

theorem projs_se {kp : Soulgem.Spec.KProfile} (_hKo : K.env.Ordered) (_hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv kp E b c) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) {σP : VExpr.Subst}
    (W0 : Ctx.SubstEq K.env K.U K.Γ σP σP (b.params.reverse.map (VExpr.instL ls))) {m : VExpr} {ts : List VExpr}
    (hts : ts.length = c.fields.length) {n : Nat} (hn : n ≤ c.fields.length)
    (ih : ∀ j (hj : j < n), K.env.IsDefEq K.U K.Γ (b.projm kp c ls (σP.cons m) j) (ts[j]'(by omega))
      (((c.fields[j]!).ty.instL ls).subst (tσ σP (b.projms kp c ls (σP.cons m) j)))) :
    Ctx.SubstEq K.env K.U K.Γ (tσ σP (b.projms kp c ls (σP.cons m) n)) (tσ σP (ts.take n))
      ((b.fieldCtx c n).map (VExpr.instL ls)) := by
  induction n with
  | zero => simpa [projms, fieldCtx, tσ] using W0
  | succ n ihn =>
    have hW := ihn (by omega) (fun j hj => ih j (by omega))
    have hnf : n < c.fields.length := by omega
    rw [fieldCtx_succ b c hnf, List.map_cons, projms_succ, ← tσ_snoc, List.take_add_one,
      List.getElem?_eq_getElem (by omega), Option.toList_some, ← tσ_snoc]
    exact .cons (u := ((c.fields[n]!).sort).inst ls) hW (((H.hFt n hnf).1.instL hls).mono hle) (ih n (by omega))


theorem chainEnts_psiA {as : List (VExpr × VExpr)} {ts : List VExpr} {n : Nat} (h : as.length = n) (a : Nat) :
    entσ .id ((chainEnts as ts).take n ++ ((chainEnts as ts).drop (n + 2)).take a) =
      tσ .id (as.map Prod.snd ++ ts.take a) := by
  rw [chainEnts_take h, chainEnts_drop h, entσ_eq_tσ, ← List.map_take]
  simp [entArgs, Function.comp_def]

theorem projm_chain {kp : Soulgem.Spec.KProfile} (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv kp E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls rls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) (hrls : blockLs kp b rls = ls) {σP : VExpr.Subst}
    (W0 : Ctx.SubstEq K.env K.U K.Γ σP σP (b.params.reverse.map (VExpr.instL ls))) {m : VExpr}
    {as : List (VExpr × VExpr)} {ts : List VExpr} (hA : as.length = b.nparams) (hT : ts.length = c.fields.length)
    (hsp : Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd)) σP (b.params.reverse.map (VExpr.instL ls)))
    (hmk : K.env.IsDefEq K.U K.Γ m (b.mkAt c ls as ts) (((b.Sd b.nparams).instL ls).subst σP))
    (hseA : ∀ a ≤ c.fields.length, Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd ++ ts.take a)) (tσ σP (ts.take a))
      ((b.fieldCtx c a).map (VExpr.instL ls))) :
    ∀ a (ha : a < c.fields.length), K.env.IsDefEq K.U K.Γ (b.projm kp c ls (σP.cons m) a) (ts[a]'(by omega))
      (((c.fields[a]!).ty.instL ls).subst (tσ σP (b.projms kp c ls (σP.cons m) a))) := by
  obtain ⟨hcons, hz⟩ := ctxOK_cons H.toEtaBase hctx
  obtain ⟨uS, huS⟩ := hctx.2.2
  have hse := hseA c.fields.length (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at hse
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
  intro ha
  have Qa := projs_se hKo hΓ₀ hle H hls W0 hT (by omega) (fun j hj => ih j hj (by omega)) (m := m)
  have Wsym := seSymm hKo hΓ₀ hsp
  have Wmix : Ctx.SubstEq K.env K.U K.Γ (σP.cons m) ((tσ .id (as.map Prod.snd)).cons (b.mkAt c ls as ts))
      ((b.Sd b.nparams :: b.params.reverse).map (VExpr.instL ls)) :=
    .cons (u := uS.inst ls) Wsym ((huS.instL hls).mono hle) hmk
  have hty := projVM0_typedE H hcons.1 hcons.2.1 hz ha
  have hr1 := substK hKo hΓ₀ hle hls hty Wmix
  rw [fieldAt_rhoH H.facts (Nat.le_succ _) _ ha, instL_subst_subst,
    subst_congr_closed ((H.facts.fclosed a ha).instL (ls := ls)) (rhoH_projm H.facts ls σP m a)] at hr1
  have hr2 := projm_mk H hctx hrls hA hT ha
  have hr3 := substK hKo hΓ₀ hle hls (iotaAt_raw H hctx ha) hse
  have e3 : ((var (b.nparams + c.fields.length) (b.nparams + a)).instL ls).subst (tσ σP ts) = ts[a]'(by omega) := by
    simp only [var, VExpr.instL, VExpr.subst]
    rw [tσ_apply, dite_eq_left (by omega)]
    simp only [List.getElem_reverse]
    congr 1; omega
  rw [e3, instL_subst_subst] at hr3
  have hprs := projPair_K hKo hΓ₀ hle hls H hctx hse.left (a := a) (by omega)
  have hpsi : (fun k => (((b.psiA c b.nparams a) k).instL ls).subst (tσ .id (as.map Prod.snd ++ ts))) =
      tσ .id (as.map Prod.snd ++ ts.take a) := by
    have := psiA_tau (kp := kp) (b := b) (c := c) rls (es := chainEnts as ts) (by rw [chainEnts_length, hA, hT]) (a := a) (by omega)
    rw [hrls, chainEnts_σ hA, chainEnts_psiA hA] at this; exact this
  rw [hpsi] at hprs
  have hTc := seTrans hKo hΓ₀ hprs (hseA a (by omega))
  have hFt := ((H.hFt a ha).1.instL hls).mono hle
  have hc1 := hFt.substDF hKo hTc.left.wf hΓ₀ hTc
  have hc2 := hFt.substDF hKo Qa.left.wf hΓ₀ Qa
  have hconvTy := hc1.trans hc2.symm
  have h3 := IsDefEq.defeqDF (by simpa [VExpr.instL, VExpr.subst] using hconvTy) hr3
  have hr2' : ((b.projVM kp 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams) a).instL ls).subst
      ((tσ .id (as.map Prod.snd)).cons (b.mkAt c ls as ts)) = _ := hr2
  rw [hr2'] at hr1
  have hg : (c.fields[a]?.getD default) = c.fields[a]! := by rw [getElem!_pos c.fields a ha, List.getElem?_eq_getElem ha]; rfl
  rw [hg] at h3
  exact hr1.trans h3


structure ChainData (K : Base) (E : VEnv) (b : SBlock) (c : SCtor) (ls : List VLevel) (σP : VExpr.Subst) (m : VExpr)
    (as : List (VExpr × VExpr)) (fE : List (VExpr × VExpr × List Tok)) : Prop where
  hA : as.length = b.nparams
  hT : fE.length = c.fields.length
  hsp : Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd)) σP (b.params.reverse.map (VExpr.instL ls))
  hmk : K.env.IsDefEq K.U K.Γ m (b.mkAt c ls as (fE.map (·.2.1))) (((b.Sd b.nparams).instL ls).subst σP)
  hseA : ∀ a ≤ c.fields.length, Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd ++ (fE.map (·.2.1)).take a))
    (tσ σP ((fE.map (·.2.1)).take a)) ((b.fieldCtx c a).map (VExpr.instL ls))
  hfty : ∀ (k : Nat) (hk : k < fE.length), K.env.HasType K.U K.Γ (fE[k]).2.1 (fE[k]).1 ∧
    TyEq K K.Γ (fE[k]).1 (((c.fields[k]!).ty.instL ls).subst (tσ .id (as.map Prod.snd ++ (fE.map (·.2.1)).take k)))
  hlev : ¬b.level.inst ls ≈ .zero

theorem chain_ty {kp : Soulgem.Spec.KProfile} (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv kp E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls rls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) (hrls : blockLs kp b rls = ls) {σP : VExpr.Subst}
    (W0 : Ctx.SubstEq K.env K.U K.Γ σP σP (b.params.reverse.map (VExpr.instL ls))) {m : VExpr}
    {as : List (VExpr × VExpr)} {fE : List (VExpr × VExpr × List Tok)} (hD : ChainData K E b c ls σP m as fE) :
    ∀ k (hk : k < c.fields.length), TyEq K K.Γ (fE[k]'(by rw [hD.hT]; exact hk)).1
      (((c.fields[k]!).ty.instL ls).subst (tσ σP (b.projms kp c ls (σP.cons m) k))) := by
  intro k hk
  have hT : (fE.map (·.2.1)).length = c.fields.length := by simp [hD.hT]
  have ih := projm_chain hKo hΓ₀ hle H hctx hls hrls W0 hD.hA hT hD.hsp hD.hmk hD.hseA
  have Qk := projs_se hKo hΓ₀ hle H hls W0 (m := m) hT (n := k) (by omega) (fun j hj => ih j (by omega))
  have hFt := ((H.hFt k hk).1.instL hls).mono hle
  have h1 := hFt.substDF hKo (hD.hseA k (by omega)).left.wf hΓ₀ (hD.hseA k (by omega))
  have h2 := hFt.substDF hKo Qk.left.wf hΓ₀ Qk
  have t1 : TyEq K K.Γ _ _ := .inr (.one (by simpa [VExpr.instL, VExpr.subst] using h1))
  have t2 : TyEq K K.Γ _ _ := .inr (.one (by simpa [VExpr.instL, VExpr.subst] using h2.symm))
  have hg : (c.fields[k]?.getD default) = c.fields[k]! := by rw [getElem!_pos c.fields k hk, List.getElem?_eq_getElem hk]; rfl
  rw [hg] at t1 t2
  exact TyEq.trans (hD.hfty k (by rw [hD.hT]; exact hk)).2 (TyEq.trans t1 t2)


theorem mkAt_eq {ls : List VLevel} (hls : ls.length = b.uvars) {as : List (VExpr × VExpr)} {ts : List VExpr}
    (hA : as.length = b.nparams) (hT : ts.length = c.fields.length) :
    b.mkAt c ls as ts = Glued.appN (.const c.name ls) (as.map Prod.snd ++ ts) := by
  have eL : b.mkTm c b.nparams = Lean4Lean.VEnv.Glued.appN (.const c.name (ownLevels b.uvars))
      (vars (b.nparams + c.fields.length) 0 b.nparams ++ vars (b.nparams + c.fields.length) b.nparams c.fields.length) := rfl
  unfold mkAt
  rw [eL, Glued.instL_appN, Glued.subst_appN]
  simp only [VExpr.instL, Lean4Lean.VEnv.Glued.ownLevels_inst hls]
  congr 1
  refine List.ext_getElem (by simp [vars, hA, hT]) fun i h1 h2 => ?_
  have hi : i < b.nparams + c.fields.length := by simpa [vars, List.length_map] using h1
  rw [List.getElem_map, List.getElem_map]
  have hv : (vars (b.nparams + c.fields.length) 0 b.nparams ++
      vars (b.nparams + c.fields.length) b.nparams c.fields.length)[i]'(by simp only [List.length_append, vars, List.length_map, List.length_range]; omega) =
      var (b.nparams + c.fields.length) i := by
    by_cases h : i < b.nparams
    · rw [List.getElem_append_left (by simpa [vars] using h), vars_getElem _ _ _ _ (by simpa [vars] using h)]
      simp
    · rw [List.getElem_append_right (by simpa [vars] using h), vars_getElem _ _ _ _ (by simp [vars]; omega)]
      simp [vars]; congr 1; omega
  have hl : (List.map Prod.snd as ++ ts).length = b.nparams + c.fields.length := by simp [hA, hT]
  have e1 : ((var (b.nparams + c.fields.length) i).instL ls).subst (tσ .id (List.map Prod.snd as ++ ts)) =
      (List.map Prod.snd as ++ ts)[i]'(by omega) := by
    simp only [var, VExpr.instL, VExpr.subst]
    rw [tσ_apply, dite_eq_left (by omega), List.getElem_reverse]
    congr 1; omega
  simp only [hv] at *
  exact e1


/-- A level list for the recursor's levels whose block levels are `L`. -/
def lsOf (kp : Soulgem.Spec.KProfile) (b : SBlock) (L : List VLevel) : List VLevel := if b.largeK kp then .zero :: L else L

theorem blockLs_lsOf {kp : Soulgem.Spec.KProfile} {L : List VLevel} (hL : L.length = b.uvars) : blockLs kp b (b.lsOf kp L) = L := by
  refine List.ext_getElem (by simp [blockLs, blockLevels, hL]) fun i h1 h2 => ?_
  simp only [blockLs, blockLevels, lsOf, List.getElem_map, List.getElem_range]
  by_cases hl : b.largeK kp <;> simp [hl, VLevel.inst, List.getD_eq_getElem?_getD] <;> simp [List.getElem?_eq_getElem h2]

theorem mk_lvl {kp : Soulgem.Spec.KProfile} (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv kp E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls L : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) (hL : ∀ l ∈ L, l.WF K.U) (hlen : ls.length = b.uvars)
    (eL : List.Forall₂ (· ≈ ·) L ls) {σP : VExpr.Subst} {as : List (VExpr × VExpr)} {ts : List VExpr}
    (hA : as.length = b.nparams) (hT : ts.length = c.fields.length)
    (hseL : Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd ++ ts)) (tσ .id (as.map Prod.snd ++ ts))
      ((b.fieldCtx c c.fields.length).map (VExpr.instL L)))
    (hspL : Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd)) (tσ .id (as.map Prod.snd))
      (b.params.reverse.map (VExpr.instL L)))
    (hsp : Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd)) σP (b.params.reverse.map (VExpr.instL ls))) :
    K.env.IsDefEq K.U K.Γ (Glued.appN (.const c.name L) (as.map Prod.snd ++ ts)) (b.mkAt c ls as ts)
      (((b.Sd b.nparams).instL ls).subst σP) := by
  have hLlen : L.length = b.uvars := by rw [← hlen]; exact (forall₂_length eL)
  have hI := IsDefEq.instL_r H.ordered (fieldCtx_ok H.toEtaBase _ (Nat.le_refl _)) hL hls eL (mkRaw_typed H hctx)
  have hI2 := (hI.mono hle).substDF hKo hseL.wf hΓ₀ hseL
  have hI3 : K.env.IsDefEq K.U K.Γ (b.mkAt c L as ts) (b.mkAt c ls as ts) _ := hI2
  rw [mkAt_eq hLlen hA hT] at hI3
  have hSd := Sd_tau (kp := kp) (b := b) (c := c) (b.lsOf kp L) (es := chainEnts as ts) (by rw [chainEnts_length, hA, hT])
  rw [blockLs_lsOf hLlen, chainEnts_σ hA, chainEnts_σP hA] at hSd
  obtain ⟨uS, huS⟩ := hctx.2.2
  have hIL := IsDefEq.instL_r H.ordered hctx.2.1 hL hls eL huS
  have hT1 := (hIL.mono hle).substDF hKo hspL.wf hΓ₀ hspL
  have hT2 := ((huS.instL hls).mono hle).substDF hKo hsp.left.wf hΓ₀ hsp
  have t1 : TyEq K K.Γ _ _ := .inr (.one (by simpa [VExpr.instL, VExpr.subst] using hT1))
  have t2 : TyEq K K.Γ _ _ := .inr (.one (by simpa [VExpr.instL, VExpr.subst] using hT2))
  rw [hSd] at hI3
  exact (TyEq.trans t1 t2).defeq hI3


theorem chain_pack {kp : Soulgem.Spec.KProfile} (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv kp E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {O : Oracle} {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = b.uvars) {esP : List (VExpr × VExpr × List Tok)}
    (hesP : esP.length = b.nparams)
    (_W0 : Ctx.SubstEq K.env K.U K.Γ (entσ .id esP) (entσ .id esP) (b.params.reverse.map (VExpr.instL ls)))
    (hη : K.etaT (b.types[0]!).name) {Pt : Tok → Prop}
    (hPt : ∀ τ, Pt τ → Down K (TT K O b (b.types[0]!).name c.name ls (Spec.vars esP.length 0 b.nparams)
      (entσ .id esP) (entρ ρnil esP)) τ)
    {m : VExpr} {y : Tok} (hy : RealAt K Pt m (((b.Sd b.nparams).instL ls).subst (entσ .id esP)) y) :
    ∃ (fE : List (VExpr × VExpr × List Tok)) (L : List VLevel) (as : List (VExpr × VExpr)) (l : VLevel),
      y = mkChain fE (.cnil (b.types[0]!).name c.name L) ∧ List.Forall₂ (· ≈ ·) L ls ∧
      ChainOK K Pt m (((b.Sd b.nparams).instL ls).subst (entσ .id esP)) fE (.cnil (b.types[0]!).name c.name L) ∧
      Pt (.ind (b.types[0]!).name l as) ∧ ChainData K E b c ls (entσ .id esP) m as fE := by
  obtain ⟨fE, L, rfl, hLls, hok⟩ := chain_data hKo hΓ₀ hPt hη hy
  obtain ⟨l, as, hl, hind, hal, hfl, hconv, hty⟩ :=
    chain_facts H.facts H.hc H.ctorFacts hle H.ctorC hη hok
  obtain ⟨ls0, es0, σ0, ρ0, hwf0, hls0, hT0, hrel, hargs, hlq⟩ := ind_rel hPt hind
  have hlen0 : es0.length = b.nparams := by
    have hidx : (b.types[0]!).indices.length = 0 := by rw [H.facts.tidx]; rfl
    rw [TelRaw.length_eq hT0]; simp only [List.length_map, List.length_append, nparams, hidx]; rfl
  have hL : ∀ l ∈ L, l.WF K.U := by
    have := (IsDefEq.levelWF hconv (onCtx_levelWF hΓ₀)).2.1
    exact levelWF_appN_const _ _ this
  have eL0 : List.Forall₂ (· ≈ ·) L ls0 := lvs_trans hLls (lvs_symm hls0)
  have hLlen : L.length = b.uvars := by rw [← hlen]; exact forall₂_length hLls
  obtain ⟨ts, hts⟩ : ∃ ts : List VExpr, ts = fE.map (·.2.1) := ⟨_, rfl⟩
  have hT : ts.length = c.fields.length := by simp [hts, hfl]
  have hpre : ∀ a ≤ c.fields.length, Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd ++ ts.take a))
      (tσ (entσ .id esP) (ts.take a)) ((b.fieldCtx c a).map (VExpr.instL ls0)) := by
    intro a ha
    have := chain_se hKo hΓ₀ hle H.toEtaBase hwf0 hL eL0 hT0 hrel hesP hargs hlen0 (ts.take a)
      (fun k hk => by
        have hk' : k < a := by simpa [List.length_take, hT, Nat.min_eq_left ha] using hk
        have hk2 : k < fE.length := by omega
        obtain ⟨h1, h2⟩ := hty k (by omega)
        have e : List.take k (List.take a ts) = List.map (fun x => x.snd.fst) (List.take k fE) := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hk'), hts, List.map_take]
        rw [e]
        refine ⟨(fE[k]).1, ?_, h2⟩
        simpa [hts] using h1) (by simp [hT]; omega)
    rwa [show (ts.take a).length = a by simp [hT]; omega] at this
  have hfc : ∀ a ≤ c.fields.length, OnCtx (b.fieldCtx c a) (K.env.IsType b.uvars) := fun a ha =>
    OnCtx.mono (fun ⟨u, hu⟩ => ⟨u, hu.mono hle⟩) (fieldCtx_ok H.toEtaBase a ha)
  have hpc : OnCtx b.params.reverse (K.env.IsType b.uvars) :=
    OnCtx.mono (fun ⟨u, hu⟩ => ⟨u, hu.mono hle⟩) hctx.2.1
  have hlsq : List.Forall₂ (· ≈ ·) ls0 ls := hls0
  have hLq : List.Forall₂ (· ≈ ·) ls0 L := lvs_symm eL0
  have hasP : Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd)) (entσ .id esP)
      (b.params.reverse.map (VExpr.instL ls0)) := by
    have W1 := asSE0 hKo hΓ₀ hle H.toEtaBase hwf0 hT0 hargs hlen0 b.nparams (Nat.le_refl _)
    have W2 := paramsRel hKo hΓ₀ hle H.toEtaBase hwf0 hT0 hrel hesP b.nparams (Nat.le_refl _)
    have W := seTrans hKo hΓ₀ W1 W2
    have hAs : as.length = b.nparams := hal
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega)] at W
    rwa [show b.params.take b.nparams = b.params from List.take_of_length_le (by simp [nparams])] at W
  have hsp := seLvl hKo hΓ₀ hwf0 hls hlsq hpc hasP
  have hspL := seLvl hKo hΓ₀ hwf0 hL hLq hpc hasP.left
  have hpreL : ∀ a ≤ c.fields.length, Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd ++ ts.take a))
      (tσ .id (as.map Prod.snd ++ ts.take a)) ((b.fieldCtx c a).map (VExpr.instL L)) := fun a ha =>
    seLvl hKo hΓ₀ hwf0 hL hLq (hfc a ha) (hpre a ha).left
  have hpreS : ∀ a ≤ c.fields.length, Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd ++ ts.take a))
      (tσ (entσ .id esP) (ts.take a)) ((b.fieldCtx c a).map (VExpr.instL ls)) := fun a ha =>
    seLvl hKo hΓ₀ hwf0 hls hlsq (hfc a ha) (hpre a ha)
  have hmkL := mk_lvl hKo hΓ₀ hle H hctx hls hL hlen hLls hal hT
      (by have := hpreL c.fields.length (Nat.le_refl _); rwa [List.take_of_length_le (by omega : ts.length ≤ c.fields.length)] at this)
      hspL hsp
  subst hts
  refine ⟨fE, L, as, l, rfl, hLls, hok, hind, ⟨hal, hfl, hsp, hconv.trans hmkL, hpreS, ?_, ?_⟩⟩
  · intro k hk
    obtain ⟨h1, h2⟩ := hty k hk
    refine ⟨h1, ?_⟩
    have hkf : k < c.fields.length := by omega
    have hI := IsDefEq.instL_r H.ordered (fieldCtx_ok H.toEtaBase k (Nat.le_of_lt hkf)) hL hls hLls (H.hFt k hkf).1
    have hI2 := (hI.mono hle).substDF hKo (hpreL k (Nat.le_of_lt hkf)).wf hΓ₀ (hpreL k (Nat.le_of_lt hkf))
    have t1 : TyEq K K.Γ _ _ := .inr (.one (by simpa [VExpr.instL, VExpr.subst] using hI2))
    have hg : (c.fields[k]?.getD default) = c.fields[k]! := by rw [getElem!_pos c.fields k hkf, List.getElem?_eq_getElem hkf]; rfl
    rw [hg] at t1
    rw [List.map_take] at h2
    exact TyEq.trans h2 t1
  · exact fun hz => hl (lv_trans hlq (lv_trans (VLevel.inst_congr lv_refl hlsq) hz))

end SBlock
end Soulgem.Spec
