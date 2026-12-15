import Sgcheck.U.GluedRec
import Sgcheck.U.GluedFwd

/-! # Backward ι

A token `y` of the ι rule's right side, at the rule's telescope entries, is a token of its left side: the recursor
observes `lamN (pre ++ idx ++ [maj]) y` at its own row (`recRow`). The shared entries are the rule's; the index
and major entries cover the rule's index arguments and constructor application (`telRaw_cover` over
`telIdeal_of_typed`), with a finite demand that keeps `y` realizable at the recursor's result type and puts the
constructor's chain (`intro_chain`) in the major's tokens. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Lean4Lean.VEnv.Infer

section Pre
open Soulgem.Spec

/-- The recursor's shared variables, read inside the ι telescope. -/
theorem tσ_vars_apply {n pre : Nat} {i : Nat} (hi : i < pre) :
    tσ .id (Spec.vars n 0 pre) i = Spec.var n (pre - 1 - i) := by
  rw [tσ_apply, dif_pos (by simpa [Spec.vars] using hi)]
  simp [Spec.vars, List.getElem_reverse]

/-- At the ι telescope's entries, the shared variables read the first `pre` entries. -/
theorem pre_agree {K : Base} {O : Oracle} {es : List (VExpr × VExpr × List Tok)} {pre : Nat}
    (h : pre ≤ es.length) {i : Nat} (hi : i < pre) :
    (tσ .id (Spec.vars es.length 0 pre) i).subst (entσ .id es) = entσ .id (es.take pre) i ∧
    Raw K O (tσ .id (Spec.vars es.length 0 pre) i) (entσ .id es) (entρ ρnil es) =
      entρ ρnil (es.take pre) i := by
  rw [tσ_vars_apply hi]
  have hL : pre - 1 - i < es.length := by omega
  have ht : (es.take pre).length = pre := by simp; omega
  have hL' : pre - 1 - i < (es.take pre).length := by omega
  have hv := var_entσ hL' .id
  have hr := var_entρ hL' ρnil
  rw [ht] at hv hr
  rw [show pre - 1 - (pre - 1 - i) = i by omega] at hr
  have e : Spec.var pre (pre - 1 - i) = .bvar i := by simp only [Spec.var]; congr 1; omega
  rw [e] at hv
  refine ⟨?_, ?_⟩
  · rw [var_entσ hL]; rw [subst_bvar] at hv; rw [hv, List.getElem_take]
  · show entρ ρnil es (es.length - 1 - (pre - 1 - i)) = _
    rw [var_entρ hL, hr, List.getElem_take]

/-- The ι rule's view of the recursor's arguments: the shared variables, then `as`. Under the rule's entries it
reads the recursor's substitution and ideal environment. -/
theorem tσ_append_agree {K : Base} {O : Oracle} {V as : List VExpr} {σ' σp : Subst} {ρ' ρp : SEnv}
    (hσ : ∀ i < V.length, (tσ .id V i).subst σ' = σp i)
    (hρ : ∀ i < V.length, Raw K O (tσ .id V i) σ' ρ' = ρp i) {i : Nat} (hi : i < as.length + V.length) :
    (tσ .id (V ++ as) i).subst σ' = tσ σp (as.map (VExpr.subst · σ')) i ∧
    Raw K O (tσ .id (V ++ as) i) σ' ρ' = idealρ ρp (as.map fun a => Raw K O a σ' ρ') i := by
  rw [tσ_append, tσ_apply (tσ .id V) as i, tσ_apply σp _ i, idealρ_apply]
  simp only [List.length_map]
  by_cases h : i < as.length
  · simp [dif_pos h, List.getElem_reverse]
  · simp only [dif_neg h]
    exact ⟨hσ _ (by omega), hρ _ (by omega)⟩

end Pre

section IotaBwd
open Soulgem.Spec
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- The ι rule's recursor arguments past the shared ones: the index arguments and the constructor application. -/
def iotaArgs (b : SBlock) (d q : Nat) (ls : List VLevel) : List VExpr :=
  (iIdx b d q).map (VExpr.instL ls) ++ [(iIntro b d q).instL ls]

/-- Backward ι, the part both recursor rows share: a raw token of the ι rule's right side at the rule's
telescope entries, realizable at the rule's result type, with a finite demand `D` on the recursor's index and major
arguments (`D i` in the observations of the argument `i` places from the end) gets entries `esR` for these arguments:
they are the rule's arguments under `σ'`, carry tokens drawn from the arguments' raw observations that meet `D`, have
types matching any type the rule's context gives the argument, and make any recursor row at them a token of the left
side. The stage `E` is the prefix that declares the block; the recursor's spine is inverted there (`InjChain`). -/
theorem iota_bwd_core (hP : P.Mono) {b : SBlock} {d q : Nat} (hd : d < b.ntypes)
    (hR : ∀ O ls, P O (b.recName d) ls = recRow K b d O ls)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcR : E.constants (b.recName d) = some ⟨b.recUvars, b.recType d⟩)
    (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length)
    (hTT : TelTyped E b.recUvars [] (iotaTel b d q) (iotaLb b d q) (iotaRes b d q))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = b.recUvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) ((iotaTel b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hreal : RealAt K (Obs K (rowO K P) ((iotaRes b d q).instL ls) σ' ρ')
      (((iotaLb b d q).instL ls).subst σ') (((iotaRes b d q).instL ls).subst σ') y)
    (D : Nat → List Tok)
    (hD : ∀ i, ∀ c ∈ D i, ∃ h : i < (iotaArgs b d q ls).length,
      Raw K (rowO K P) ((iotaArgs b d q ls)[(iotaArgs b d q ls).length - 1 - i]'(by omega)) σ' ρ' c) :
    ∃ esR : List (VExpr × VExpr × List Tok), esR.length = (iotaArgs b d q ls).length ∧
      entArgs esR = (iotaArgs b d q ls).map (VExpr.subst · σ') ∧
      (∀ i, ∀ c ∈ D i, Down K (entρ (entρ ρnil (es.take b.pre)) esR i) c) ∧
      List.Forall₂ (fun e S => ∀ c ∈ e.2.2, S c) esR
        ((iotaArgs b d q ls).map fun a => Raw K (rowO K P) a σ' ρ') ∧
      (∀ j (hj : j < esR.length) (hj' : j < (iotaArgs b d q ls).length) (T : VExpr),
        E.HasType K.U ((iotaTel b d q).map (VExpr.instL ls)).reverse ((iotaArgs b d q ls)[j]) T →
        TyEq K K.Γ (T.subst σ') (esR[j]).1) ∧
      (∀ j (hj : j < esR.length), K.env.HasType K.U K.Γ (esR[j]).2.1 (esR[j]).1 ∧
        ∃ hjR : j < (recIdx b d ++ [recMaj b d]).length, (esR[j]).1 =
          (((recIdx b d ++ [recMaj b d])[j]'hjR).instL ls).subst
            (entσ (entσ .id (es.take b.pre)) (esR.take j))) ∧
      (recRow K b d (rowO K P) ls (lamN (es.take b.pre ++ esR) y) →
        Raw K (rowO K P) ((iotaLb b d q).instL ls) σ' ρ' y) := by
  have hnp := nparams_le_pre b
  have hesl : es.length = b.pre + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq htel, List.length_map, iotaTel_length]
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  have hcRK : K.env.constants (b.recName d) = some ⟨b.recUvars, b.recType d⟩ := hv.le.constants hcR
  -- names for the pieces
  let tI := (iotaTel b d q).map (VExpr.instL ls)
  let R := (recIdx b d ++ [recMaj b d]).map (VExpr.instL ls)
  let asR := (iIdx b d q).map (VExpr.instL ls) ++ [(iIntro b d q).instL ls]
  let V := Spec.vars es.length 0 b.pre
  let θ := tσ .id V
  have hRl : R.length = (b.types[d]!).indices.length + 1 := by simp [R, recIdx]
  have hasRl : asR.length = (b.types[d]!).indices.length + 1 := by simp [asR, iIdx_length, hidx]
  -- the left side is the recursor's spine
  have hVl : V.length = b.pre := by simp [V, Spec.vars]
  have hlb : (iotaLb b d q).instL ls = appN (.const (b.recName d) ls) (V ++ asR) := by
    show _ = appN _ (Spec.vars es.length 0 b.pre ++ ((iIdx b d q).map (VExpr.instL ls) ++ [(iIntro b d q).instL ls]))
    rw [← List.append_assoc, appN_snoc, hesl]
    show VExpr.app (VExpr.instL ls (appN _ _)) _ = _
    rw [instL_appN, List.map_append, vars_instL]
    show VExpr.app (appN (.const _ (b.recLevels.map (VLevel.inst ls))) _) _ = _
    rw [show b.recLevels = VLevel.params b.recUvars from rfl, VLevel.inst_map_id hlen]
  -- the recursor's telescope is the shared one, then `R`
  have hrecTel : (recTel b d).map (VExpr.instL ls) = (b.preTel.map (VExpr.instL ls)) ++ R := by
    simp [recTel, R, List.map_append, List.append_assoc]
  have hpl : (b.preTel.map (VExpr.instL ls)).length = b.pre := by simp [preTel_length b d 0]
  -- the ι context and its fit
  have hTTl := hTT.instL hls
  have hΓf : OnCtx tI.reverse (E.IsType K.U) ∧ Fits K (rowO K P) tI.reverse σ' σ' ρ' := by
    have hTy := TelTyped.isType hE hTTl trivial
    have := TelRaw.fitsR henv hΓ₀ hE hv htel (Γ0 := []) trivial hTy (fits_nil _ _ _)
    simpa using this
  -- the shared entries
  have htel' : TelRaw K (rowO K P) (b.preTel.map (VExpr.instL ls) ++ ((b.rulePieces d q).1.map (VExpr.instL ls)))
      .id ρnil es σ' ρ' := by
    rw [← List.map_append]; exact htel
  obtain ⟨σp, ρp, h1, -⟩ := TelRaw.split htel'
  rw [hpl] at h1
  obtain ⟨hσp, hρp⟩ := TelRaw.ent h1
  -- the recursor's arguments are typed at its binders (spine inversion at the stage)
  -- the recursor's type, closed, as a telescope
  have hrtype : (b.recType d).instL ls = Soulgem.forallTel ((recTel b d).map (VExpr.instL ls)) ((recRes b d).instL ls) := by
    rw [recType_eq, instL_forallTel]
  have hc0 : (Soulgem.forallTel ((recTel b d).map (VExpr.instL ls)) ((recRes b d).instL ls)).ClosedN 0 := by
    rw [← hrtype]; exact (hE.closedC hcR).instL
  have hrtl : ((recTel b d).map (VExpr.instL ls)).length = b.pre + R.length := by
    rw [hrecTel, List.length_append, hpl]
  have hspine : ∀ a (ha : a < asR.length) (hb : a < R.length), (R[a]'hb).ClosedN (b.pre + a) ∧
      E.HasType K.U tI.reverse (asR[a]'ha) ((R[a]'hb).subst (tσ θ (asR.take a))) := by
    intro a ha hb
    have hRa : ((recTel b d).map (VExpr.instL ls))[b.pre + a]'(by omega) = R[a]'hb := by
      simp only [hrecTel]
      rw [List.getElem_append_right (by rw [hpl]; omega)]
      congr 1; omega
    refine ⟨?_, ?_⟩
    · have := (forallTel_closed _ _ 0 hc0).1 (b.pre + a) (by omega)
      rw [hRa, Nat.zero_add] at this; exact this
    · have hbody : E.HasType K.U tI.reverse (appN (.const (b.recName d) ls) (V ++ asR)) ((iotaRes b d q).instL ls) := by
        rw [← hlb]; have := TelTyped.body hTTl; simpa [tI] using this
      have hconst : E.HasType K.U tI.reverse (.const (b.recName d) ls)
          ((Soulgem.forallTel ((recTel b d).map (VExpr.instL ls)) ((recRes b d).instL ls)).subst .id) := by
        rw [subst_id, ← hrtype]; exact HasType.const hcR hls hlen
      have := hasType_appN_inv hI hE hΓf.1 (V ++ asR) _ _ _ .id (by simp [hrtl, hVl, hRl, hasRl]) hbody hconst
        (b.pre + a) (by simp [hVl]; omega) (by omega)
      have e1 : (V ++ asR)[b.pre + a]'(by simp [hVl]; omega) = asR[a]'ha := by
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      have e2 : (V ++ asR).take (b.pre + a) = V ++ asR.take a := by
        rw [List.take_append, List.take_of_length_le (by omega)]; congr 2; omega
      rw [e1, hRa, e2, tσ_append] at this
      exact this
  have hθσ : ∀ i < b.pre, (θ i).subst σ' = σp i := by
    intro i hi
    rw [hσ, hσp]
    exact (pre_agree (K := K) (O := rowO K P) (by omega) hi).1
  have hθρ : ∀ i < b.pre, Raw K (rowO K P) (θ i) σ' ρ' = ρp i := by
    intro i hi
    rw [hσ, hρ, hρp]
    exact (pre_agree (by omega) hi).2
  have hideal := telIdeal_of_typed henv hΓ₀ hE hv hΓf.1 hΓf.2 R asR b.pre θ σp ρp
    (by rw [hRl, hasRl]) hθσ hθρ hspine
  -- the demand: `y` stays realizable at the recursor's result type, and `D` is met
  let SsR := asR.map fun a => Raw K (rowO K P) a σ' ρ'
  let ρI := idealρ ρp SsR
  let σR := tσ σp (asR.map (VExpr.subst · σ'))
  have hargs : (recArgs b d q).map (VExpr.instL ls) = V ++ asR := by
    simp only [recArgs, List.map_append, vars_instL, V, asR, List.append_assoc, hesl]; rfl
  have hresC : ((recRes b d).instL ls).ClosedN (b.pre + R.length) := by
    have := (forallTel_closed _ _ 0 hc0).2; rwa [hrtl, Nat.zero_add] at this
  have hagree : ∀ i < b.pre + R.length,
      (tσ .id (V ++ asR) i).subst σ' = σR i ∧ Raw K (rowO K P) (tσ .id (V ++ asR) i) σ' ρ' = ρI i := fun i hi =>
    tσ_append_agree (fun i h => hθσ i (by omega)) (fun i h => hθρ i (by omega)) (by omega)
  have hres : ((iotaRes b d q).instL ls).subst σ' = ((recRes b d).instL ls).subst σR := by
    rw [iotaRes_eq b d q hd hidx ls, hargs, subst_subst]
    exact subst_congr_closed hresC fun i hi => (hagree i hi).1
  have hreal1 : RealAt K (Down K (Raw K (rowO K P) ((recRes b d).instL ls) σR ρI))
      (((iotaLb b d q).instL ls).subst σ') (((recRes b d).instL ls).subst σR) y := by
    rw [← hres]
    refine RealAt.mono (fun τ hτ => Down.mono (fun τ' h' => ?_) hτ) y hreal
    rw [iotaRes_eq b d q hd hidx ls, hargs, Raw_subst] at h'
    exact Raw_closed hresC (fun i hi => (hagree i hi).1) (fun i hi => (hagree i hi).2) τ' h'
  obtain ⟨L, hL, hrL⟩ := RealAt.finite y hreal1
  obtain ⟨F', hF', hLF⟩ := cont_list henv hΓ₀ (fun τ hτ => Raw_cont henv hΓ₀ _ σR ρI τ hτ) L hL
  let F : Nat → List Tok := fun i => F' i ++ D i
  have hFd : ∀ i, ∀ c ∈ F i, ρI i c := by
    intro i c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hF' i c hc
    · obtain ⟨hi, hr⟩ := hD i c hc
      have hi' : i < SsR.length := by simp only [SsR, List.length_map]; exact hi
      have : ρI i = Raw K (rowO K P) (asR[asR.length - 1 - i]'(by omega)) σ' ρ' := by
        simp only [ρI, idealρ_apply, SsR, List.getElem_reverse, List.getElem_map, List.length_map]
        exact dif_pos hi
      rw [this]; exact hr
  obtain ⟨G, hG, H⟩ := telRaw_cover henv hΓ₀ hideal F hFd
  obtain ⟨esR, σR', ρR, htelR, hts, hSs, hFR⟩ := H ρp (fun i c hc => Down.self (hG i c hc))
  obtain ⟨hσR, hρR⟩ := TelRaw.ent htelR
  rw [entσ_eq_tσ, hts] at hσR
  subst hσR
  have hRlen : esR.length = R.length := TelRaw.length_eq htelR
  -- the recursor's whole telescope
  have htelF : TelRaw K (rowO K P) ((recTel b d).map (VExpr.instL ls)) .id ρnil (es.take b.pre ++ esR) σR ρR := by
    rw [hrecTel]; exact TelRaw.append h1 htelR
  have hargsF : entArgs (es.take b.pre ++ esR) = (V ++ asR).map (VExpr.subst · σ') := by
    rw [entArgs, List.map_append, List.map_append]
    congr 1
    · refine List.ext_getElem (by simp [hVl]; omega) fun i h h' => ?_
      simp only [List.getElem_map, List.getElem_take]
      have hi : i < b.pre := by simp at h; omega
      simp only [V, Spec.vars, List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [hσ, var_entσ (by omega)]
  -- the token stays realizable at the recursor's result type in the entries' final environment
  have hyR : RealAt K (Obs K (rowO K P) ((recRes b d).instL ls) σR ρR)
      (appN (.const (b.recName d) ls) (entArgs (es.take b.pre ++ esR))) (((recRes b d).instL ls).subst σR) y := by
    have hm : ((iotaLb b d q).instL ls).subst σ' = appN (.const (b.recName d) ls) (entArgs (es.take b.pre ++ esR)) := by
      rw [hlb, subst_appN, hargsF]; rfl
    rw [← hm]
    refine RealAt.mono (fun τ hτ => ?_) y hrL
    exact Obs_mono henv hΓ₀ (fun i c hc => hFR i c (List.mem_append_left _ hc)) (hLF τ hτ)
  obtain ⟨u, hu⟩ := hE.constWF hcR
  have hT' : E.IsDefEq K.U [] (Soulgem.forallTel ((recTel b d).map (VExpr.instL ls)) ((recRes b d).instL ls))
      (Soulgem.forallTel ((recTel b d).map (VExpr.instL ls)) ((recRes b d).instL ls)) (.sort (u.inst ls)) := by
    have := hu.instL hls; rw [hrtype] at this; exact this
  have hm' : K.env.HasType K.U K.Γ (.const (b.recName d) ls)
      (Soulgem.forallTel ((recTel b d).map (VExpr.instL ls)) ((recRes b d).instL ls)) := by
    rw [← hrtype]; exact HasType.const hcRK hls hlen
  have hrow := real_lamN_closed henv hΓ₀ hE hv hT' hm' htelF hyR
  have hasRl' : esR.length = asR.length := by rw [hRlen, hRl, hasRl]
  refine ⟨esR, hasRl', hts, fun i c hc => ?_, hSs, fun j hj hj' T hT => ?_, fun j hj => ?_, fun hrr => ?_⟩
  · rw [← hρp, ← hρR]; exact hFR i c (List.mem_append_right _ hc)
  · -- the type of an index argument: any type the rule's context gives it is the entry's, up to conversion
    have hspj := (hspine j hj' (by omega)).2
    obtain ⟨u, hd⟩ := hI.uniq hE hΓf.1 hT hspj
    have hd' := subst_defeq henv hΓ₀ hΓf.2 (hd.mono hv.le)
    have hcl := (hspine j hj' (by omega)).1
    have hent := TelRaw.entry_type htelR j hj (by omega)
    have hag : ∀ i < b.pre + j, (tσ θ (asR.take j) i).subst σ' = entσ σp (esR.take j) i := by
      intro i hi
      have := (tσ_append_agree (K := K) (O := rowO K P) (V := V) (as := asR.take j) (σ' := σ') (σp := σp) (ρ' := ρ')
        (ρp := ρp) (fun i h => hθσ i (by omega)) (fun i h => hθρ i (by omega)) (i := i)
        (by simp [hVl]; omega)).1
      rw [tσ_append] at this
      have ht : entArgs (esR.take j) = (asR.map (VExpr.subst · σ')).take j := by
        rw [← hts]; simp [entArgs, List.map_take]
      show (tσ (tσ .id V) (asR.take j) i).subst σ' = _
      rw [this, entσ_eq_tσ, ht, List.map_take]
    have hA : ((R[j]'(by omega)).subst (tσ θ (asR.take j))).subst σ' =
        (R[j]'(by omega)).subst (entσ σp (esR.take j)) := by
      rw [subst_subst]; exact subst_congr_closed hcl hag
    rw [hA] at hd'
    rw [hent]
    exact .inr (.one hd')
  · have hjR : j < (recIdx b d ++ [recMaj b d]).length := by
      have := hRlen; simp only [R, List.length_map] at this; omega
    refine ⟨Soulgem.Spec.SBlock.TelRaw.entry_typed htelR j hj, hjR, ?_⟩
    have h := TelRaw.entry_type htelR j hj (by omega)
    rw [h, hσp]
    simp only [R, List.getElem_map]
  · have hrowO : rowO K P (b.recName d) ls (lamN (es.take b.pre ++ esR) y) := by
      rw [rowO_fix hP]
      refine ⟨⟨ls, hls, lvs_refl ls, ?_⟩, _, hcRK, ?_⟩
      · rw [hR]; exact hrr
      · show RealAt K (Obs K _ ((b.recType d).instL ls) .id _) _ ((b.recType d).instL ls) _
        rw [hrtype]; exact hrow
    -- the left side's raw token
    rw [hlb]
    refine (raw_appN _ _ _).2 ⟨es.take b.pre ++ esR, hrowO, forall₂_append_intro ?_ ?_⟩
    · refine forall₂_of_get (by simp [hVl]; omega) fun i h h' => ?_
      have hi : i < b.pre := by simp at h; omega
      have ha : V[i]'h' = Spec.var es.length i := by simp [V, Spec.vars]
      rw [ha]
      exact var_ent_read hσ hρ (by omega) (by rw [List.getElem_take])
    · refine forall₂_of_get (by rw [hRlen, hRl, hasRl]) fun i h h' => ?_
      have ht := List.getElem_of_eq hts (by simpa [entArgs] using h)
      simp only [entArgs, List.getElem_map] at ht
      have hs := forall₂_getElem hSs i h (by simpa [SsR] using h')
      simp only [List.getElem_map] at hs
      exact ⟨Or.inl ht, fun c hc => Down.self (hs c hc)⟩

/-- Backward ι for a block whose level is never zero: a raw token of the ι rule's right side at the rule's
telescope entries, realizable at the rule's result type, is a raw token of its left side. The demand puts the
constructor's chain (`intro_chain`) in the major's tokens. -/
theorem iota_bwd (hP : P.Mono) {b : SBlock} {d q : Nat} (hd : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length)
    (hT : ∀ O ls, P O (b.types[d]!).name ls = typeRow K b d O ls)
    (hC : ∀ O ls, P O (iCtor b d q).name ls = ctorRow b d (iCtor b d q) ls)
    (hR : ∀ O ls, P O (b.recName d) ls = recRow K b d O ls)
    (hcT : K.env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩)
    (hcC : K.env.constants (iCtor b d q).name = some ⟨b.uvars, (iCtor b d q).type⟩)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcR : E.constants (b.recName d) = some ⟨b.recUvars, b.recType d⟩)
    (hF : CtorFacts E b d q) (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length)
    (hTT : TelTyped E b.recUvars [] (iotaTel b d q) (iotaLb b d q) (iotaRes b d q))
    (hnz : b.level.isNeverZero = true)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = b.recUvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) ((iotaTel b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hη : K.etaT (b.types[d]!).name → ∃ f ∈ es.drop b.pre, f.2.2 ≠ [])
    (hηI : K.etaT (b.types[d]!).name → (b.types[d]!).indices = [])
    (hy : Raw K (rowO K P) ((iotaRhs b d q).instL ls) σ' ρ' y)
    (hreal : RealAt K (Obs K (rowO K P) ((iotaRes b d q).instL ls) σ' ρ')
      (((iotaLb b d q).instL ls).subst σ') (((iotaRes b d q).instL ls).subst σ') y) :
    Raw K (rowO K P) ((iotaLb b d q).instL ls) σ' ρ' y := by
  have hnp := nparams_le_pre b
  have hesl : es.length = b.pre + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq htel, List.length_map, iotaTel_length]
  have hAl : (iotaArgs b d q ls).length = (b.types[d]!).indices.length + 1 := by
    simp [iotaArgs, iIdx_length, hidx]
  let chain := mkChain (es.drop b.pre) (.cnil (b.types[d]!).name (iCtor b d q).name (blockLs b ls))
  have hch : Raw K (rowO K P) ((iIntro b d q).instL ls) σ' ρ' chain :=
    intro_chain henv hΓ₀ hP hT hC hcT hcC hE hv hF hidx hls hnz htel hη hηI
  obtain ⟨esR, hlenR, hts, hFR, hSs, -, -, hclose⟩ := iota_bwd_core henv hΓ₀ hP hd hR hE hI hv hcR hidx hTT hls hlen
    htel hreal (fun i => if i = 0 then [chain] else []) (by
      intro i c hc
      by_cases h0 : i = 0
      · subst h0
        have hc' : c = chain := by simpa using hc
        subst hc'
        refine ⟨by omega, ?_⟩
        simpa [iotaArgs] using hch
      · simp [h0] at hc)
  refine hclose (.inl ?_)
  have hne : esR ≠ [] := by intro h; rw [h] at hlenR; simp at hlenR; omega
  have hlast : esR = esR.dropLast ++ [esR.getLast hne] := (List.dropLast_concat_getLast hne).symm
  have hEnt : Ent K (esR.getLast hne).2.2 chain := by
    obtain ⟨x, hx, he⟩ := hFR 0 chain (by simp)
    refine Ent.weaken (fun c hc => ?_) he
    have := hx c hc
    rw [entρ_apply, dif_pos (by omega)] at this
    simpa [List.getElem_reverse, List.getLast_eq_getElem] using this
  refine ⟨es.take b.pre, esR.dropLast, esR.getLast hne, q, es.drop b.pre, y, σ', ρ', ?_, ?_, ?_, hq, ?_, hEnt, hy⟩
  · rw [List.append_assoc, ← hlast]
  · simp; omega
  · simp [hlenR, hAl]
  · rw [List.take_append_drop]; exact htel

end IotaBwd

end Glued
end VEnv
end Lean4Lean
