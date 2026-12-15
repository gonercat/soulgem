import Sgcheck.U.NestedAuxSound
import Sgcheck.U.EtaInj

/-! # Auxiliary members whose container is an η type

The container `J` of an auxiliary member is a structure the kernel eta-expands (`Array`, `Prod`, ...). Its constructor
application `J.mk Ds fs` then observes the chain of the fields only when some field entry carries a token. When none
does, the recursor row is the constructor-form M2 row (`recRowP2`): the major is the constructor at the row's own
entries, the field entries carry no tokens. -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

/-- M2 for an auxiliary member whose container is an η type: on a major that is the container's constructor at the
row's own entries (the field entries carrying only tokens true of everything), the recursor observes the rule's right side. -/
def recRowP2 (K : Base) (ps : List RuleP) (O : Oracle) (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ p ∈ ps, K.etaT p.ctorI ∧ ∃ (esPre esIdx : List (VExpr × VExpr × List Tok)) (maj : VExpr × VExpr × List Tok)
    (fE : List (VExpr × VExpr × List Tok)) (y : Tok) (σ' : Subst) (ρ' : SEnv),
    τ = lamN (esPre ++ esIdx ++ [maj]) y ∧ esPre.length = p.pre ∧ esIdx.length = p.nidx ∧
    TelRaw K O (p.tel.map (VExpr.instL ls)) .id ρnil (esPre ++ fE) σ' ρ' ∧
    (∀ f ∈ fE, ∀ t ∈ f.2.2, Ent K [] t) ∧
    K.env.HasType K.U K.Γ maj.2.1 maj.1 ∧
    maj.2.1 = (p.intro.instL ls).subst σ' ∧
    TyEq K K.Γ maj.1 (appN (.const p.ctorI (p.ctorLs.map (VLevel.inst ls)))
      (p.introPar.map fun e => (e.instL ls).subst σ')) ∧
    Raw K O (p.rhs.instL ls) σ' ρ' y

/-- The recursor row of an auxiliary member: M0 or the η form. -/
def recRowA (K : Base) (ps : List RuleP) (O : Oracle) (ls : List VLevel) (τ : Tok) : Prop :=
  recRowP K ps O ls τ ∨ recRowP2 K ps O ls τ

theorem recRowP2_mono (K : Base) (ps : List RuleP) {O O' : Oracle} (hO : ∀ c ls τ, O c ls τ → O' c ls τ)
    {ls : List VLevel} {τ : Tok} : recRowP2 K ps O ls τ → recRowP2 K ps O' ls τ :=
  fun ⟨p, hp, hη, esPre, esIdx, maj, fE, y, σ', ρ', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨p, hp, hη, esPre, esIdx, maj, fE, y, σ', ρ', h1, h2, h3, h4.monoO hO, h5, h6, h7, h8, Raw_monoO hO _ _ _ _ h9⟩

theorem recRowA_mono (K : Base) (ps : List RuleP) {O O' : Oracle} (hO : ∀ c ls τ, O c ls τ → O' c ls τ)
    {ls : List VLevel} {τ : Tok} : recRowA K ps O ls τ → recRowA K ps O' ls τ :=
  Or.imp (recRowP_mono K ps hO) (recRowP2_mono K ps hO)

/-- When no rule's container is an η type, the recursor row is the M0 row. -/
theorem recRowA_eq_of_noEta (K : Base) (ps : List RuleP) (hn : ∀ p ∈ ps, ¬K.etaT p.ctorI) (O : Oracle)
    (ls : List VLevel) : recRowA K ps O ls = recRowP K ps O ls := by
  funext τ
  refine propext ⟨fun h => h.elim id fun ⟨p, hp, hη, _⟩ => (hn p hp hη).elim, .inl⟩


section BwdA
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- Backward ι for an auxiliary member whose container may be an η type: the constructor application either observes
the chain of the field entries (M0), or the container is an η type and the field entries carry only universal tokens
(the M2 row). `hintroTy` types the constructor application at the container's type. -/
theorem iota_bwdA (hP : P.Mono) {p : RuleP} (hp : p.Wf) {ps : List RuleP} (hmem : p ∈ ps)
    (hR : ∀ O ls, P O p.recC ls = recRowA K ps O ls)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcR : E.constants p.recC = some ⟨p.uvars, Soulgem.forallTel p.recTel p.recRes⟩)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = p.uvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hintroTy : E.HasType K.U (p.tel.map (VExpr.instL ls)).reverse (p.intro.instL ls)
      (appN (.const p.ctorI (p.ctorLs.map (VLevel.inst ls))) (p.introPar.map (VExpr.instL ls))))
    (hch : Obs K (rowO K P) (p.intro.instL ls) σ' ρ'
        (mkChain (es.drop p.pre) (.cnil p.ctorI p.ctorC (p.ctorLs.map (VLevel.inst ls)))) ∨
      (K.etaT p.ctorI ∧ ∀ f ∈ es.drop p.pre, ∀ t ∈ f.2.2, Ent K [] t))
    (hy : Raw K (rowO K P) (p.rhs.instL ls) σ' ρ' y)
    (hreal : RealAt K (Obs K (rowO K P) (p.res.instL ls) σ' ρ')
      ((p.lb.instL ls).subst σ') ((p.res.instL ls).subst σ') y) :
    Raw K (rowO K P) (p.lb.instL ls) σ' ρ' y := by
  have hesl : es.length = p.pre + p.nf := by
    rw [TelRaw.length_eq htel, List.length_map]; exact p.tel_length hp
  have hAl : (p.asR ls).length = p.nidx + 1 := by simp [RuleP.asR, hp.idxLen]
  let chain := mkChain (es.drop p.pre) (.cnil p.ctorI p.ctorC (p.ctorLs.map (VLevel.inst ls)))
  rcases hch with ⟨xs, hxs, hxe⟩ | ⟨hηJ, htaut⟩
  · obtain ⟨esR, hlenR, hts, hFR, hSs, -, -, hclose⟩ := iota_bwd_coreP henv hΓ₀ hP hp hR hE hI hv hcR hTT hls hlen
      htel hreal (fun i => if i = 0 then xs else []) (by
        intro i c hc
        by_cases h0 : i = 0
        · subst h0
          refine ⟨by omega, ?_⟩
          have := hxs c (by simpa using hc)
          simpa [RuleP.asR] using this
        · simp [h0] at hc)
    refine hclose (.inl ⟨p, hmem, ?_⟩)
    have hne : esR ≠ [] := by intro h; rw [h] at hlenR; simp at hlenR; omega
    have hlast : esR = esR.dropLast ++ [esR.getLast hne] := (List.dropLast_concat_getLast hne).symm
    have hEnt : Ent K (esR.getLast hne).2.2 chain := by
      refine Ent.trans henv hΓ₀ (fun b hb => ?_) hxe
      obtain ⟨x, hx, he⟩ := hFR 0 b (by simpa using hb)
      refine Ent.weaken (fun c hc => ?_) he
      have := hx c hc
      rw [entρ_apply, dif_pos (by omega)] at this
      simpa [List.getElem_reverse, List.getLast_eq_getElem] using this
    refine ⟨es.take p.pre, esR.dropLast, esR.getLast hne, es.drop p.pre, y, σ', ρ', ?_, ?_, ?_, ?_, hEnt, hy⟩
    · rw [List.append_assoc, ← hlast]
    · simp [hp.preLen] <;> omega
    · simp [hlenR, hAl]
    · rw [List.take_append_drop]; exact htel
  · obtain ⟨esR, hlenR, hts, hFR, hSs, hty, hHT, hclose⟩ := iota_bwd_coreP henv hΓ₀ hP hp hR hE hI hv hcR hTT hls hlen
      htel hreal (fun _ => []) (by intro i c hc; simp at hc)
    refine hclose (.inr ⟨p, hmem, hηJ, ?_⟩)
    have hne : esR ≠ [] := by intro h; rw [h] at hlenR; simp at hlenR; omega
    have hlast : esR = esR.dropLast ++ [esR.getLast hne] := (List.dropLast_concat_getLast hne).symm
    have hjl : esR.length - 1 < esR.length := by omega
    have hjl' : esR.length - 1 < (p.asR ls).length := by omega
    have hAs : (p.asR ls)[esR.length - 1]'hjl' = p.intro.instL ls := by
      simp only [RuleP.asR]
      rw [List.getElem_append_right (by simp [hp.idxLen]; omega)]
      simp [hp.idxLen]
    have hmaj1 : (esR.getLast hne).2.1 = (p.intro.instL ls).subst σ' := by
      have := List.getElem_of_eq hts (by simp [entArgs]; omega : esR.length - 1 < (entArgs esR).length)
      simp only [entArgs, List.getElem_map] at this
      rw [hAs] at this
      rw [List.getLast_eq_getElem]; exact this
    refine ⟨es.take p.pre, esR.dropLast, esR.getLast hne, es.drop p.pre, y, σ', ρ', ?_, ?_, ?_, ?_, htaut, ?_,
      hmaj1, ?_, hy⟩
    · rw [List.append_assoc, ← hlast]
    · simp [hp.preLen] <;> omega
    · simp [hlenR, hAl]
    · rw [List.take_append_drop]; exact htel
    · rw [List.getLast_eq_getElem]; exact (hHT (esR.length - 1) hjl).1
    · have h := hty (esR.length - 1) hjl hjl' _ (by rw [hAs]; exact hintroTy)
      rw [subst_appN] at h
      simp only [VExpr.subst, List.map_map] at h
      rw [List.getLast_eq_getElem]; exact h.symm

end BwdA

#print axioms iota_bwdA
end Lean4Lean.VEnv.Glued
