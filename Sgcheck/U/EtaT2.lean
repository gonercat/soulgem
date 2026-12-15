import Sgcheck.U.EtaV2
import Sgcheck.U.EtaKind

/-! # The Spec-side lemmas of `EtaS1.lean`, proved (part 2)

The statements are those of `EtaS1.lean`, with the two facts the walk holds at the rule's stage added
as hypotheses (`env₁.Ordered`, `env₁.InjChain`). -/

namespace Soulgem.Spec
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Lean4Lean.VEnv.EtaTyped Soulgem.BlockModel Soulgem.Nested
namespace SBlock

variable {b : SBlock} {c : SCtor}

/-- At the stage `b.add` builds, with S1's rule present in a larger ordered environment, the context S1's lemmas read. -/
theorem s1ctx_of_add {env₀ env₁ env : VEnv} {rS : VDefEq} (hwf : b.WF env₀) (hadd : b.add env₀ = some env₁)
    (hle : env₁ ≤ env) (hc : b.etaCtor? = some c) (hS : b.etaRuleS = some rS) (hS' : env.defeqs rS)
    (henv : env.Ordered) (henv₁ : env₁.Ordered) (hI : env₁.InjChain) : S1Ctx env₁ env b c rS := by
  have hwfS := etaRuleS_wf hwf hadd hS henv₁ hI
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec hadd
  obtain ⟨t, ht, -, -, hcs, -⟩ := etaCtor_facts hc
  have hB : BlockAt b (iotaFold b e₃) := ⟨_, e₁, e₂, e₃, hwf, h1, h2, h3, le_iotaFold b e₃⟩
  have hiota := iota_mem_iotaFold b e₃ (d := 0) (q := 0) (by simp [ntypes, ht]) (by simp [ht, hcs])
  obtain ⟨H, hctx⟩ := etaStage hc hB henv₁ hI hiota
  exact ⟨H, hle, henv, hS, hS', hwfS, hctx⟩

end SBlock

open SBlock in
/-- (b, c) With S1's rule present, today's projection equals S1's at field `i`'s type. -/
theorem projV_defeq_projVM0 {env₀ env₁ env : VEnv} {b : SBlock} {c : SCtor} {rS : VDefEq}
    (henv₁ : env₁.Ordered) (hI : env₁.InjChain)
    (henv : env.Ordered) (hwf : b.WF env₀) (hadd : b.add env₀ = some env₁) (hle : env₁ ≤ env)
    (hc : b.etaCtor? = some c) (hS : b.etaRuleS = some rS) (hS' : env.defeqs rS)
    {Γ : List VExpr} {d : Nat} {y : VExpr} (hΓ : b.ParamCtx Γ d) (hΓok : OnCtx Γ (env₁.IsType b.uvars))
    (hy : env₁.HasType b.uvars Γ y
      (appN (.const (b.types[0]!).name (ownLevels b.uvars)) (vars d 0 b.nparams)))
    {i : Nat} (hi : i < c.fields.length) :
    env.IsDefEq b.uvars Γ (b.projV c d y i) (b.projVM 0 c d y i) (b.fieldAt c d y i) := by
  have C := s1ctx_of_add hwf hadd hle hc hS hS' henv henv₁ hI
  have := projV_conv C i hi hΓ hΓok hy
  rw [fieldAt_eq d i (C.H.facts.fclosed i hi) y, subst_rhoG_eq_rhoH hΓ.2.1 y (C.H.facts.fclosed i hi)]
  exact this

#print axioms projV_defeq_projVM0

end Soulgem.Spec

/-! # S1, part 3: today's rule is derivable from S1's (`etaRule_derivable`)

Both rules are `λ ps x, x ≡ λ ps x, mk ps (proj_a x)_a`; they differ in the projection (`projV` against `projVM 0`),
which `projV_defeq_projVM0` equates. -/

namespace Lean4Lean.VEnv.EtaTyped
open Lean4Lean VExpr Soulgem Lean4Lean.VEnv.Infer Lean4Lean.VEnv.Glued

theorem TelArgsEq.of_get {E : VEnv} {U : Nat} {Γ : List VExpr} :
    ∀ (tel ts ts' : List VExpr) (σ : Subst), tel.length = ts.length → ts.length = ts'.length →
    (∀ a (h : a < tel.length) (h' : a < ts.length) (h'' : a < ts'.length),
      E.IsDefEq U Γ ts[a] ts'[a] (tel[a].subst (tσ σ (ts.take a)))) → TelArgsEq E U Γ tel σ ts ts' (tσ σ ts)
  | [], [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | _, _ :: _, [], _, _, h, _ => by simp at h
  | [], [], _ :: _, _, _, h, _ => by simp at h
  | A :: tel, t :: ts, t' :: ts', σ, h, h2, H => by
    have h0 := H 0 (by simp) (by simp) (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, tσ, List.foldl_nil] at h0
    refine .cons h0 ?_
    exact TelArgsEq.of_get tel ts ts' (σ.cons t) (by simpa using h) (by simpa using h2)
      fun a ha ha' ha'' => by
        have := H (a + 1) (by simpa using ha) (by simpa using ha') (by simpa using ha'')
        simp only [List.getElem_cons_succ, List.take_succ_cons, tσ, List.foldl_cons] at this
        exact this

theorem defeq_lamTel {E : VEnv} {U : Nat} {body body' res : VExpr} : ∀ (tel Γ0 : List VExpr),
    (∀ a (h : a < tel.length), E.IsType U ((tel.take a).reverse ++ Γ0) tel[a]) →
    E.IsDefEq U (tel.reverse ++ Γ0) body body' res →
    E.IsDefEq U Γ0 (lamTelE tel body) (lamTelE tel body') (Soulgem.forallTel tel res)
  | [], _, _, h => by simpa [lamTelE, Soulgem.forallTel] using h
  | A :: tel, Γ0, H, h => by
    obtain ⟨u, hA⟩ := H 0 (by simp)
    refine .lamDF hA (defeq_lamTel tel (A :: Γ0) (fun a ha => ?_) (by simpa using h))
    have := H (a + 1) (by simpa using ha)
    simp only [List.getElem_cons_succ, List.take_succ_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] at this
    exact this

end Lean4Lean.VEnv.EtaTyped

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Lean4Lean.VEnv.EtaTyped Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor}

/-- The constructor applied to the parameters is congruent in its field arguments (`ctorApp_typed` for two lists). -/
theorem ctorApp_defeq {env₁ env : VEnv} (H : EtaEnv env₁ b c) (hle : env₁ ≤ env) {Γ : List VExpr} {D : Nat}
    (hΦ1 : b.ParamCtx Γ D) (ts ts' : List VExpr) (hlen : ts.length = c.fields.length)
    (hlen' : ts'.length = c.fields.length)
    (hts : ∀ a' (h' : a' < c.fields.length), env.IsDefEq b.uvars Γ (ts[a']'(by omega)) (ts'[a']'(by omega))
      ((c.fields[a']!).ty.subst (tσ .id (vars D 0 b.nparams ++ ts.take a')))) :
    env.IsDefEq b.uvars Γ (appN (.const c.name (ownLevels b.uvars)) (vars D 0 b.nparams ++ ts))
      (appN (.const c.name (ownLevels b.uvars)) (vars D 0 b.nparams ++ ts')) (b.Sd D) := by
  have hnd := hΦ1.2.1
  have hCF := H.ctorFacts
  have hcc := H.ctorC
  have hCe : iCtor b 0 0 = c := iCtor_eta H.facts
  have hls : ∀ l ∈ ownLevels b.uvars, l.WF b.uvars := fun l hl =>
    ownLevels_wf b.uvars .zero (by simp [VLevel.WF]) l (List.mem_cons_of_mem _ hl)
  have hconst := VEnv.IsDefEq.constDF (Γ := Γ) hcc hls hls (by simp [ownLevels]) (lvs_refl _)
  obtain ⟨uT, hT⟩ := hCF.typed
  rw [hCe] at hT
  have hlw := (hT.levelWF (W := trivial)).1
  have hinst : (c.type).instL (ownLevels b.uvars) = c.type := by
    simpa [ownLevels, VLevel.params] using hlw.instL_id
  have hshape := hCF.shape
  rw [hCe] at hshape
  have hplen : (c.paramTys b.nparams).length = b.nparams := by have := hCF.plen; rwa [hCe] at this
  have hcpar : ∀ k < b.nparams, DefEqTy env₁ b.uvars (b.params.take k).reverse (c.paramTys b.nparams)[k]! b.params[k]! := by
    have := hCF.cparams; rwa [hCe] at this
  have hconst' : env₁.HasType b.uvars Γ (.const c.name (ownLevels b.uvars)) c.type := by
    have e : ({ uvars := b.uvars, type := c.type } : VConstant).type.instL (ownLevels b.uvars) = c.type := hinst
    rw [e] at hconst
    exact hconst
  have targs1 : TelArgs env₁ b.uvars Γ (c.paramTys b.nparams) .id
      (vars D 0 b.nparams) (tσ .id (vars D 0 b.nparams)) := by
    refine TelArgs.of_get _ _ _ (by rw [hplen]; simp [vars]) fun k h1 h2 => ?_
    have hk : k < b.nparams := by simpa [vars] using h2
    obtain ⟨u, hu⟩ := param_conv H.toEtaBase hCF hΦ1 hk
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
  have targs2 : TelArgsEq env b.uvars Γ (c.fields.map (·.ty)) (tσ .id (vars D 0 b.nparams)) ts ts'
      (tσ (tσ .id (vars D 0 b.nparams)) ts) := by
    refine TelArgsEq.of_get _ _ _ _ (by simp [hlen]) (by omega) fun a' h1 h2 h2' => ?_
    have h3 : a' < c.fields.length := by simpa using h1
    simp only [List.getElem_map]
    rw [← tσ_append_aux]
    rw [← getElem!_pos c.fields a' h3]
    exact hts a' h3
  have tall := (telArgs_mono hle targs1).toEq.append targs2
  rw [← tσ_append_aux] at tall
  have hf : env.IsDefEq b.uvars Γ (.const c.name (ownLevels b.uvars)) (.const c.name (ownLevels b.uvars))
      ((Soulgem.forallTel (c.paramTys b.nparams ++ c.fields.map (·.ty))
        (b.indApp 0 (b.nparams + c.fields.length) c.idx)).subst .id) := by
    rw [VExpr.subst_id, ← spec_forallTel_eq, Soulgem.BlockModel.forallTel_append, ← hshape]
    exact hconst'.mono hle
  have := defeq_appN_args tall hf
  have hres : (b.indApp 0 (b.nparams + c.fields.length) c.idx).subst
      (tσ .id (vars D 0 b.nparams ++ ts)) = b.Sd D := by
    have hidx : c.idx = [] := H.facts.idx
    simp only [SBlock.indApp, hidx, List.append_nil, subst_appN', Sd, VExpr.subst]
    have := subst_vars_ps (d := D) (n := b.nparams) hnd ts
    rw [hlen] at this
    rw [this]
  rw [hres] at this
  simpa [spec_appN_eq] using this

end SBlock
end Soulgem.Spec





namespace Soulgem.Spec
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Lean4Lean.VEnv.EtaTyped Soulgem.BlockModel Soulgem.Nested
open SBlock

theorem etaRule_eq {b : SBlock} {c : SCtor} (hc : b.etaCtor? = some c) : b.etaRule = some
    { uvars := b.uvars,
      lhs := lamTel (b.params ++ [b.Sd b.nparams]) (var (b.nparams + 1) b.nparams),
      rhs := lamTel (b.params ++ [b.Sd b.nparams]) (appN (.const c.name (ownLevels b.uvars))
        (vars (b.nparams + 1) 0 b.nparams ++
          (List.range c.fields.length).map (b.projV c (b.nparams + 1) (var (b.nparams + 1) b.nparams)))),
      type := forallTel (b.params ++ [b.Sd b.nparams]) (b.Sd (b.nparams + 1)) } := by
  unfold SBlock.etaRule
  rw [hc]
  rfl

/-- S1's rule's right side equals today's, in the closed context at the block's own levels. -/
theorem etaRule_rhs_defeq_ctx {env₁ env : VEnv} {b : SBlock} {c : SCtor} {rO rS : VDefEq}
    (C : S1Ctx env₁ env b c rS) (hc : b.etaCtor? = some c) (hO : b.etaRule = some rO) :
    env.IsDefEq b.uvars [] rS.rhs rO.rhs rS.type := by
  have hle := C.hle
  have hS := C.hS
  have hS' := C.hdf
  have henv := C.henv
  have hS2 := SBlock.etaRuleS_eq hc
  rw [hS] at hS2
  have hO2 := etaRule_eq hc
  rw [hO] at hO2
  obtain rfl := Option.some.inj hS2
  obtain rfl := Option.some.inj hO2
  have H := C.H
  obtain ⟨hPC, hok0, hS0⟩ := C.hctx
  obtain ⟨hcons, hz⟩ := ctxOK_cons H.toEtaBase C.hctx
  have hPC' := paramCtx_cons (b.Sd b.nparams) hPC
  have H1 : ∀ a (ha : a < (b.params ++ [b.Sd b.nparams]).length),
      env.IsType b.uvars (((b.params ++ [b.Sd b.nparams]).take a).reverse ++ [])
        (b.params ++ [b.Sd b.nparams])[a] := by
    intro a ha
    by_cases han : a < b.nparams
    · rw [List.take_append_of_le_length (by simp [nparams] at han ⊢; omega), List.append_nil,
        List.getElem_append_left (by simpa [nparams] using han)]
      have := (H.hP a han).1
      rw [getElem!_pos b.params a (by simpa [nparams] using han)] at this
      exact this.elim fun u hu => ⟨u, hu.mono hle⟩
    · have han' : a = b.nparams := by simp [nparams] at ha han ⊢; omega
      subst han'
      have e1 : (b.params ++ [b.Sd b.params.length]).take b.params.length = b.params := by
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      simpa [nparams, e1] using hS0.elim fun u hu => ⟨u, hu.mono hle⟩
  have hlenT : ((List.range c.fields.length).map (b.projVM 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams))).length
      = c.fields.length := by simp
  have hlenT' : ((List.range c.fields.length).map (b.projV c (b.nparams + 1) (var (b.nparams + 1) b.nparams))).length
      = c.fields.length := by simp
  have hbody : env.IsDefEq b.uvars ((b.params ++ [b.Sd b.nparams]).reverse ++ [])
      (appN (.const c.name (ownLevels b.uvars)) (vars (b.nparams + 1) 0 b.nparams ++
        (List.range c.fields.length).map (b.projVM 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams))))
      (appN (.const c.name (ownLevels b.uvars)) (vars (b.nparams + 1) 0 b.nparams ++
        (List.range c.fields.length).map (b.projV c (b.nparams + 1) (var (b.nparams + 1) b.nparams))))
      (b.Sd (b.nparams + 1)) := by
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.append_nil]
    refine ctorApp_defeq H hle hPC' _ _ hlenT hlenT' fun a h' => ?_
    have h1 := (projV_conv C a h') hPC' hcons.2.1 hz
    have e : (c.fields[a]!).ty.subst (tσ .id (vars (b.nparams + 1) 0 b.nparams ++
        (((List.range c.fields.length).map (b.projVM 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams))).take a))) =
        (c.fields[a]!).ty.subst (b.rhoH c (b.nparams + 1) (var (b.nparams + 1) b.nparams) a) :=
      Lean4Lean.VEnv.Glued.subst_congr_closed (H.facts.fclosed a h') (tσ_rhoH (by omega) _ (by omega))
    rw [e]
    simpa using h1.symm
  have hloc := defeq_lamTel (b.params ++ [b.Sd b.nparams]) [] H1 hbody
  simp only [← spec_lamTel_eq] at hloc
  simp only [spec_forallTel_eq]
  exact hloc

/-- S1's rule's right side equals today's (at a stage of the walk, as `etaRule_rhs_defeq_ctx`). -/
theorem etaRule_rhs_defeq {env₀ env₁ env : VEnv} {b : SBlock} {c : SCtor} {rO rS : VDefEq}
    (henv₁ : env₁.Ordered) (hI : env₁.InjChain)
    (henv : env.Ordered) (hwf : b.WF env₀) (hadd : b.add env₀ = some env₁) (hle : env₁ ≤ env)
    (hc : b.etaCtor? = some c) (hO : b.etaRule = some rO) (hS : b.etaRuleS = some rS)
    (hS' : env.defeqs rS) :
    env.IsDefEq b.uvars [] rS.rhs rO.rhs rS.type :=
  etaRule_rhs_defeq_ctx (s1ctx_of_add hwf hadd hle hc hS hS' henv henv₁ hI) hc hO

/-- (T2) Today's rule is derivable from S1's, in a context holding S1's facts (`S1Ctx`): every instance of its two
sides, in any context, at any well-formed levels. -/
theorem etaRule_derivable_ctx {env₁ env : VEnv} {b : SBlock} {c : SCtor} {rO rS : VDefEq} {U : Nat}
    (C : S1Ctx env₁ env b c rS) (hc : b.etaCtor? = some c) (hO : b.etaRule = some rO)
    {Γ : List VExpr} {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U) (hlen : ls.length = rO.uvars) :
    env.IsDefEq U Γ (rO.lhs.instL ls) (rO.rhs.instL ls) (rO.type.instL ls) := by
  have hloc := etaRule_rhs_defeq_ctx C hc hO
  obtain ⟨rO', rS', hO', hS2, hu, hl, ht⟩ := SBlock.etaRuleS_shape (b := b) hc
  rw [hO] at hO'; rw [C.hS] at hS2
  obtain rfl := Option.some.inj hO'
  obtain rfl := Option.some.inj hS2
  have h1 := VEnv.IsDefEq.extra (Γ := Γ) C.hdf hls (hlen.trans hu)
  have h2 := ((hloc.instL hls).weak0 C.henv (Γ := Γ))
  rw [hl, ht]
  exact h1.trans h2

/-- (T2) Today's rule is derivable wherever S1's rule and the block's ι rules are: every instance of its two
sides, in any context, at any well-formed levels. -/
theorem etaRule_derivable {env₀ env₁ env : VEnv} {b : SBlock} {c : SCtor} {rO rS : VDefEq} {U : Nat}
    (henv₁ : env₁.Ordered) (hI : env₁.InjChain)
    (henv : env.Ordered) (hwf : b.WF env₀) (hadd : b.add env₀ = some env₁) (hle : env₁ ≤ env)
    (hc : b.etaCtor? = some c) (hO : b.etaRule = some rO) (hS : b.etaRuleS = some rS)
    (hS' : env.defeqs rS) {Γ : List VExpr} {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U)
    (hlen : ls.length = rO.uvars) :
    env.IsDefEq U Γ (rO.lhs.instL ls) (rO.rhs.instL ls) (rO.type.instL ls) :=
  etaRule_derivable_ctx (s1ctx_of_add hwf hadd hle hc hS hS' henv henv₁ hI) hc hO hls hlen

/-- Under F1, today's rule is typed in the environment that holds S1's: what `Ordered.defeq` asks of it. -/
theorem etaRule_wf_F1 {env₀ env₁ : VEnv} {b : SBlock} {c : SCtor} {rO rS : VDefEq}
    (henv₁ : env₁.Ordered) (hI : env₁.InjChain)
    (henv : (env₁.addDefEq rS).Ordered) (hwf : b.WF env₀) (hadd : b.add env₀ = some env₁) (hc : b.etaCtor? = some c)
    (hO : b.etaRule = some rO) (hS : b.etaRuleS = some rS) : rO.WF (env₁.addDefEq rS) := by
  have hle : env₁ ≤ env₁.addDefEq rS := ⟨fun h => h, fun h => Or.inr h⟩
  have hS' : (env₁.addDefEq rS).defeqs rS := Or.inl rfl
  have hrhs := etaRule_rhs_defeq henv₁ hI henv hwf hadd hle hc hO hS hS'
  have hwfS := etaRuleS_wf hwf hadd hS henv₁ hI
  have hS2 := SBlock.etaRuleS_eq hc
  have hO2 := etaRule_eq hc
  rw [hS] at hS2
  rw [hO] at hO2
  obtain rfl := Option.some.inj hS2
  obtain rfl := Option.some.inj hO2
  exact ⟨hwfS.1.mono hle, (hrhs.hasType).2⟩

end Soulgem.Spec


namespace Soulgem.Spec
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Lean4Lean.VEnv.EtaTyped Soulgem.BlockModel Soulgem.Nested
open SBlock

/-- Off D2 fields `projV` and `projVM 0` are the same term (a one-member block: one motive, one minor). -/
theorem projV_eq_projVM_off {b : SBlock} {c : SCtor} (hc : b.etaCtor? = some c) (hD2 : b.hasD2 c = false) :
    ∀ i, i < c.fields.length → ∀ (d : Nat) (y : VExpr), b.projV c d y i = b.projVM 0 c d y i := by
  obtain ⟨t, ht, -, hl, hcs, -⟩ := SBlock.etaCtor_facts hc
  have hD : ∀ i, i < c.fields.length → (c.fieldDep i && b.large && b.level.isNeverZero && !c.substField i) = false := by
    intro i hi
    unfold SBlock.hasD2 at hD2
    simp only [List.any_eq_false, List.mem_range] at hD2
    simpa using hD2 i hi
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro hi d y
  have hDi := hD i hi
  rw [projV, projVM]
  simp only [hl, ht, hcs, SBlock.ntypes, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.map_append, if_true, List.append_nil]
  simp only [show ([t] : List SType)[0]! = t from rfl, hcs, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.singleton_append]
  by_cases hdep : c.fieldDep i = true
  · have hnD : (true && b.level.isNeverZero && !c.substField i) = false := by simpa [hdep, hl] using hDi
    have hsub : (fun j => if h : j < i then b.projV c (d + 1) (var (d + 1) d) (i - 1 - j)
        else var (d + 1) (b.nparams - 1 - (j - i))) =
        (fun k => if h : k < i then b.projVM 0 c (d + 1) (var (d + 1) d) (i - 1 - k)
        else var (d + 1) (b.nparams - 1 - (k - i))) := by
      funext j
      by_cases hj : j < i
      · simp only [hj, dif_pos]
        exact ih (i - 1 - j) (by omega) (by omega) _ _
      · simp [hj]
    simp only [hdep, hnD, Bool.not_true, Bool.false_eq_true, if_false]
    rw [hsub]
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  · simp [hdep, List.append_assoc]

theorem etaRuleS_eq_etaRule {b : SBlock} {c : SCtor} (hc : b.etaCtor? = some c) (hD2 : b.hasD2 c = false) :
    b.etaRuleS = b.etaRule := by
  rw [SBlock.etaRuleS_eq hc, etaRule_eq hc]
  have hmap : (List.range c.fields.length).map (b.projVM 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams)) =
      (List.range c.fields.length).map (b.projV c (b.nparams + 1) (var (b.nparams + 1) b.nparams)) :=
    List.map_congr_left fun i hi => (projV_eq_projVM_off hc hD2 i (List.mem_range.1 hi) _ _).symm
  rw [hmap]

#print axioms Soulgem.Spec.etaRule_wf_F1
#print axioms Soulgem.Spec.etaRuleS_eq_etaRule

end Soulgem.Spec
