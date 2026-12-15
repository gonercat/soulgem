import Sgcheck.U.NestedAuxEta5

/-! # η containers, forward direction: the parameter substitutions of the row and of the left side -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

/-- A substitution pair over a closed context depends only on the values below the context's length. -/
theorem substEq_congr_on {env : VEnv} {U : Nat} {Γ₀ : List VExpr} {σ σ' : VExpr.Subst} {Γ : List VExpr}
    (W : Ctx.SubstEq env U Γ₀ σ σ' Γ) (hc : CtxClosed Γ) {τ τ' : VExpr.Subst}
    (h1 : ∀ k < Γ.length, σ k = τ k) (h2 : ∀ k < Γ.length, σ' k = τ' k) : Ctx.SubstEq env U Γ₀ τ τ' Γ := by
  induction W generalizing τ τ' with
  | nil => exact .nil
  | @cons Γ A u σ σ' _ hA hh ih =>
    have hc' : CtxClosed Γ ∧ A.ClosedN Γ.length := hc
    have t1 : ∀ k < Γ.length, σ.tail k = τ.tail k := fun k hk => h1 (k + 1) (by simp; omega)
    have t2 : ∀ k < Γ.length, σ'.tail k = τ'.tail k := fun k hk => h2 (k + 1) (by simp; omega)
    refine .cons (ih hc'.1 t1 t2) hA ?_
    have e1 : σ.head = τ.head := h1 0 (by simp)
    have e2 : σ'.head = τ'.head := h2 0 (by simp)
    rw [← e1, ← e2, ← subst_congr_closed hc'.2 t1]
    exact hh

/-- The entry list `mixσ` substitutes: the first `ts.length` terms replaced by `ts`. -/
def mixE : List (VExpr × VExpr × List Tok) → List VExpr → List (VExpr × VExpr × List Tok)
  | [], _ => []
  | e :: es, [] => e :: mixE es []
  | e :: es, t :: ts => (e.1, t, e.2.2) :: mixE es ts

theorem mixσ_eq_entσ : ∀ (es : List (VExpr × VExpr × List Tok)) (ts : List VExpr) (σ : Subst),
    mixσ σ es ts = entσ σ (mixE es ts)
  | [], _, _ => rfl
  | e :: es, [], σ => mixσ_eq_entσ es [] _
  | e :: es, t :: ts, σ => mixσ_eq_entσ es ts _

theorem mixE_length : ∀ (es : List (VExpr × VExpr × List Tok)) (ts : List VExpr), (mixE es ts).length = es.length
  | [], _ => rfl
  | e :: es, [] => by simp [mixE, mixE_length es []]
  | e :: es, t :: ts => by simp [mixE, mixE_length es ts]

theorem mixE_term : ∀ (es : List (VExpr × VExpr × List Tok)) (ts : List VExpr) (i : Nat), i < ts.length →
    i < es.length → ((mixE es ts)[i]!).2.1 = ts[i]!
  | [], _, _, _, h => by simp at h
  | e :: es, [], _, h, _ => by simp at h
  | e :: es, t :: ts, 0, _, _ => by simp [mixE]
  | e :: es, t :: ts, i + 1, h1, h2 => by
    simp only [mixE, List.getElem!_cons_succ]
    exact mixE_term es ts i (by simpa using h1) (by simpa using h2)

#print axioms mixE_term

theorem tσ_id_subst (L : List VExpr) (τ : Subst) {i : Nat} (hi : i < L.length) :
    (tσ .id L i).subst τ = tσ .id (L.map (·.subst τ)) i := by
  rw [tσ_apply, tσ_apply, dif_pos hi, dif_pos (by simpa using hi)]
  simp [List.getElem_reverse]

theorem substEq_onCtx {env : VEnv} {U : Nat} {Γ₀ : List VExpr} {σ σ' : VExpr.Subst} {Γ : List VExpr}
    (W : Ctx.SubstEq env U Γ₀ σ σ' Γ) : OnCtx Γ (env.IsType U) := by
  induction W with
  | nil => trivial
  | cons _ hA _ ih => exact ⟨ih, _, hA⟩

section WpRule
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- The key's arguments, read under the row's entries and under the left side's, are a convertible pair of
parameter substitutions of the container, when the shared entries are convertible. -/
theorem aux_WpRule {p : RuleP} (hp : p.Wf) {bJ : SBlock} {jJ qJ : Nat}
    (hnC : p.ctorC = (iCtor bJ jJ qJ).name)
    (hnp : p.introPar.length = bJ.nparams) (hnf : p.nf = (iCtor bJ jJ qJ).fields.length)
    (hLs : p.ctorLs.length = bJ.uvars) {nb : Nat} (hD : AuxParsPre p nb) (hn : nb ≤ p.pre)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E) (hle : E ≤ K.env)
    (hcC : E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩)
    (hF : CtorFacts E bJ jJ qJ)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {ls' : List VLevel} (hls'wf : ∀ l ∈ ls', l.WF K.U) (hbl : blockLs bJ ls' = p.ctorLs.map (VLevel.inst ls))
    {esR es0 : List (VExpr × VExpr × List Tok)} {σR σ0 : Subst} {ρR ρ0 : SEnv}
    (htelR : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil esR σR ρR)
    (htel0 : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es0 σ0 ρ0)
    (hP : ∀ i < p.pre, TmEq K (esR[i]!).1 (esR[i]!).2.1 (es0[i]!).2.1) :
    Ctx.SubstEq K.env K.U K.Γ (tσ .id (p.introPar.map fun e => (e.instL ls).subst σR))
      (tσ .id (p.introPar.map fun e => (e.instL ls).subst σ0))
      (bJ.params.reverse.map (VExpr.instL (blockLs bJ ls'))) := by
  obtain ⟨hΓ, hty⟩ := aux_argsTyped hp hnC hnp hnf hLs hE hI hcC hF hTT hls hls'wf hbl
  have hW := aux_spineW hE hF hls'wf hnp hΓ hty bJ.nparams (Nat.le_refl _)
  have hTy := TelTyped.isType hE (hTT.instL hls) trivial
  have hlR := TelRaw.length_eq htelR
  have hl0 := TelRaw.length_eq htel0
  simp only [List.length_map] at hlR hl0
  have hpre : p.pre ≤ esR.length := by rw [hlR, p.tel_length hp]; omega
  have hpre0 : p.pre ≤ es0.length := by rw [hl0, p.tel_length hp]; omega
  let ts : List VExpr := (es0.take p.pre).map (·.2.1)
  have htsl : ts.length = p.pre := by simp [ts]; omega
  have hmix := TelRaw.substEq_mix henv hΓ₀ hE hv htelR (Γ0 := []) (σ2 := .id) (ts := ts) hTy .nil
    (by omega) (fun i h => by
      have hi : i < p.pre := by omega
      have := hP i hi
      rw [getElem!_pos esR i (by omega), getElem!_pos es0 i (by omega)] at this
      simpa [ts, List.getElem_map, List.getElem_take] using this)
  rw [List.append_nil] at hmix
  have hC := Soulgem.Spec.SBlock.seComp henv hΓ₀ hmix (Soulgem.Spec.SBlock.seMono hle hW)
  have hcl : CtxClosed ((bJ.params.take bJ.nparams).reverse.map (VExpr.instL (blockLs bJ ls'))) :=
    CtxWF.closed henv (substEq_onCtx hC)
  have hσR : σR = entσ .id esR := (TelRaw.ent htelR).1
  have hσ0 : σ0 = entσ .id es0 := (TelRaw.ent htel0).1
  have hlen_n : (p.introPar.map (VExpr.instL ls)).length = bJ.nparams := by simp [hnp]
  have hAt : (p.asArgs (p.pre + p.nf) ls).take bJ.nparams = p.introPar.map (VExpr.instL ls) := by
    simp only [RuleP.asArgs]
    rw [List.take_left' hlen_n]
  have hX := introPar_subst_pre hD hn ls (X := mixE esR ts) (Y := es0)
    (by rw [mixE_length, hlR, p.tel_length hp]) (by rw [hl0, p.tel_length hp])
    (fun i hi => by
      rw [mixE_term esR ts i (by omega) (by omega)]
      have := hP i (by omega)
      have htsi : ts[i]! = (es0[i]'(by omega)).2.1 := by
        rw [getElem!_pos ts i (by omega)]; simp [ts]
      rw [htsi, getElem!_pos es0 i (by omega)])
    .id
  rw [← mixσ_eq_entσ] at hX
  have hpl : bJ.params.length = bJ.nparams := by simp [SBlock.nparams]
  rw [List.take_of_length_le (l := bJ.params) (by omega : bJ.params.length ≤ bJ.nparams)] at hC hcl
  refine substEq_congr_on hC hcl (fun k hk => ?_) (fun k hk => ?_)
  · rw [hAt] at *
    have hk' : k < (p.introPar.map (VExpr.instL ls)).length := by simp at hk ⊢; omega
    rw [tσ_id_subst _ _ hk', hσR, List.map_map]
    rfl
  · rw [hAt] at *
    have hk' : k < (p.introPar.map (VExpr.instL ls)).length := by simp at hk ⊢; omega
    rw [tσ_id_subst _ _ hk', List.map_map]
    rw [hσ0]
    exact congrFun (congrArg (tσ .id) hX) k

end WpRule
#print axioms aux_WpRule
end Lean4Lean.VEnv.Glued
