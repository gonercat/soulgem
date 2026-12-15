import Sgcheck.U.EtaTrans
import Sgcheck.U.EtaCanon3

/-! # Structure η: relations of a chain's row to the canonical entries (layer 6, part 12) -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor} {K : Base} {E : VEnv}

/-- The type former row's parameter entries, against the rule's, as `RelE`: types, terms, tokens. -/
theorem paramsRelE (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaBase E b c) {ls ls0 : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hwf0 : ∀ l ∈ ls0, l.WF K.U)
    (eL0 : List.Forall₂ (· ≈ ·) ls0 ls) {O : Oracle}
    {es0 : List (VExpr × VExpr × List Tok)} {σ0 : VExpr.Subst} {ρ0 : SEnv}
    (hT0 : TelRaw K O ((b.params ++ (b.types[0]!).indices).map (VExpr.instL ls0)) .id ρnil es0 σ0 ρ0)
    {esP : List (VExpr × VExpr × List Tok)} {σp : VExpr.Subst} {ρp : SEnv}
    (hTP : TelRaw K O (b.params.map (VExpr.instL ls)) .id ρnil esP σp ρp)
    (hrel : List.Forall₂ (fun e a => TmEq K e.1 e.2.1 (a.subst (entσ .id esP)) ∧
      ∀ t ∈ e.2.2, Down K (Raw K O a (entσ .id esP) (entρ ρnil esP)) t) es0 (Spec.vars esP.length 0 b.nparams))
    (hesP : esP.length = b.nparams) : List.Forall₂ (RelE K) es0 esP := by
  have hT0' : TelRaw K O (b.params.map (VExpr.instL ls0)) .id ρnil es0 σ0 ρ0 := by
    have e := H.facts.tidx
    rw [e] at hT0
    simpa using hT0
  have hlen0 : es0.length = b.nparams := by rw [TelRaw.length_eq hT0']; simp [nparams]
  have hW1 := paramsRel hKo hΓ₀ hle H hwf0 hT0 hrel hesP
  refine forall₂_of_get (by omega) fun i h0 hP => ?_
  have hil : i < b.params.length := by simp [nparams] at hlen0 ⊢; omega
  have hr := forall₂_getElem hrel i h0 (by simp [Spec.vars]; omega)
  have hv : ((Spec.vars esP.length 0 b.nparams)[i]'(by simp [Spec.vars]; omega)).subst (entσ .id esP) =
      (esP[i]'hP).2.1 := by
    have := var_entσ (es := esP) hP .id
    simpa [Spec.vars, hesP] using this
  have hρv : ∀ t, Raw K O ((Spec.vars esP.length 0 b.nparams)[i]'(by simp [Spec.vars]; omega)) (entσ .id esP)
      (entρ ρnil esP) t ↔ t ∈ (esP[i]'hP).2.2 := by
    intro t
    have := var_entρ (es := esP) hP ρnil
    have e : (Spec.vars esP.length 0 b.nparams)[i]'(by simp [Spec.vars]; omega) = Spec.var esP.length i := by
      simp [Spec.vars, Spec.var, hesP]
    rw [e]
    simp only [Spec.var, Raw]
    rw [this]
  rw [hv] at hr
  have W1 := hW1 i (by omega)
  have hi : i ≤ b.nparams := by omega
  have htl0 : i < (b.params.map (VExpr.instL ls0)).length := by simpa using hil
  have htl : i < (b.params.map (VExpr.instL ls)).length := by simpa using hil
  have hS0 := TelRaw.entry_type hT0' i h0 htl0
  have hSP := TelRaw.entry_type hTP i hP htl
  simp only [List.getElem_map, getElem!_pos b.params i hil] at hS0 hSP
  have hi' : i < b.nparams := by simpa [nparams] using hil
  obtain ⟨u, hu⟩ := (H.hP i hi').1
  have hΓi := onCtx_params H i (Nat.le_of_lt (by simpa [nparams] using hil))
  have hΓi' : OnCtx (b.params.take i).reverse (E.IsType b.uvars) := hΓi
  have hI := IsDefEq.instL_r H.ordered hΓi' hwf0 hls eL0 hu
  have T1 := (hI.mono hle).substDF hKo W1.left.wf hΓ₀ W1.left
  have W1' := seLvl hKo hΓ₀ hwf0 hls eL0 (hΓi'.mono fun h => h.mono hle) W1
  have T2 := substK hKo hΓ₀ hle hls hu W1'
  have e1 : TyEq K K.Γ _ _ := .inr (.one (by simpa only [VExpr.instL, VExpr.subst] using T1))
  have e2 : TyEq K K.Γ _ _ := .inr (.one (by simpa only [VExpr.instL, VExpr.subst] using T2))
  rw [getElem!_pos b.params i hil] at e1 e2
  refine ⟨?_, hr.1, fun t ht => Down.mono (fun τ h => (hρv τ).1 h) (hr.2 t ht)⟩
  rw [hS0, hSP]
  exact TyEq.trans e1 e2


/-- The chain's field prefix, as entailed by the type former's `fty` tokens (`FieldEnt`), against the canonical
field entries: types, terms and tokens. -/
theorem fields_relE (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls rls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) (hrls : blockLs b rls = ls) {σP : VExpr.Subst}
    (W0 : Ctx.SubstEq K.env K.U K.Γ σP σP (b.params.reverse.map (VExpr.instL ls))) {m : VExpr}
    {as : List (VExpr × VExpr)} {fE : List (VExpr × VExpr × List Tok)} (hD : ChainData K E b c ls σP m as fE)
    {k : Nat} (hk : k ≤ c.fields.length) {fE' esC : List (VExpr × VExpr × List Tok)} (hlen : fE'.length = k)
    (hFE : List.Forall₂ (FieldEnt K (fun e a => e = a) (fun a => (· ∈ a.2.2))) fE' (fE.take k))
    (hC1 : esC.length = k)
    (hC2 : ∀ j (hj : j < esC.length), (esC[j]).1 = ((c.fields[j]!).ty.instL ls).subst (tσ σP (b.projms c ls (σP.cons m) j)) ∧
      (esC[j]).2.1 = b.projm c ls (σP.cons m) j)
    (hC3 : ∀ j (hj : j < esC.length) (hj' : j < fE.length), ∀ u ∈ (fE[j]).2.2, u ∈ (esC[j]).2.2) :
    List.Forall₂ (RelE K) fE' esC := by
  have hfl : k ≤ fE.length := by rw [hD.hT]; exact hk
  have hT : (fE.map (·.2.1)).length = c.fields.length := by simp [hD.hT]
  have hpc := projm_chain hKo hΓ₀ hle H hctx hls hrls W0 hD.hA hT hD.hsp hD.hmk hD.hseA
  have hty := chain_ty hKo hΓ₀ hle H hctx hls hrls W0 hD
  refine forall₂_of_get (by omega) fun j hj hjC => ?_
  have hjk : j < k := by omega
  have hjf : j < fE.length := by omega
  have hjnf : j < c.fields.length := by omega
  have hfe := forall₂_getElem hFE j hj (by simp [List.length_take]; omega)
  obtain ⟨⟨e', he', hTy, hTm⟩, htok⟩ := hfe
  have he'j : e' = fE[j] := by rw [he']; simp
  rw [he'j] at hTy hTm
  simp only [List.getElem_take] at htok
  obtain ⟨hC21, hC22⟩ := hC2 j hjC
  have hty1 : TyEq K K.Γ (fE[j]).1 (esC[j]).1 := by rw [hC21]; exact hty j hjnf
  have hpj := hpc j hjnf
  have hTyT : TyEq K K.Γ (fE'[j]).1 (esC[j]).1 := TyEq.trans hTy hty1
  have ht1 : K.env.IsDefEq K.U K.Γ (fE[j]).2.1 (esC[j]).2.1 (esC[j]).1 := by
    rw [hC22, hC21]
    have := hpj.symm
    simpa [List.getElem_map] using this
  refine ⟨hTyT, ?_, fun t ht => Down.mono (fun τ h => hC3 j hjC hjf τ h) (htok t ht)⟩
  refine .inr ?_
  have hDt : K.env.IsDefEq K.U K.Γ (fE[j]).2.1 (esC[j]).2.1 (fE'[j]).1 := (TyEq.symm hTyT).defeq ht1
  rcases hTm with h | h
  · rw [h]; exact hDt
  · exact h.trans hDt

end SBlock
end Soulgem.Spec
