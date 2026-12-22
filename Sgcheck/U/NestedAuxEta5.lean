module

public import Sgcheck.U.NestedAuxEta3
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # η containers, forward direction: parameters read only the first entries -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

/-- The constructor's parameter arguments are the key's arguments placed at the rule's depth. -/
def AuxParsPre (p : RuleP) (n : Nat) : Prop :=
  ∃ D0 : List VExpr, p.introPar = D0.map (Spec.place n id (p.pre + p.nf)) ∧ ∀ e ∈ D0, e.ClosedN n

theorem entσ_congr_terms : ∀ {A B : List (VExpr × VExpr × List Tok)} (σ : Subst),
    A.map (·.2.1) = B.map (·.2.1) → entσ σ A = entσ σ B
  | [], [], _, _ => rfl
  | a :: A, b :: B, σ, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [entσ, h.1]
    exact entσ_congr_terms _ h.2
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem introPar_subst_pre {p : RuleP} {n : Nat} (hD : AuxParsPre p n) (hn : n ≤ p.pre) (ls : List VLevel)
    {X Y : List (VExpr × VExpr × List Tok)} (hX : X.length = p.pre + p.nf) (hY : Y.length = p.pre + p.nf)
    (hXY : ∀ i < n, (X[i]!).2.1 = (Y[i]!).2.1) (σ : Subst) :
    p.introPar.map (fun e => (e.instL ls).subst (entσ σ X)) =
      p.introPar.map (fun e => (e.instL ls).subst (entσ σ Y)) := by
  obtain ⟨D0, hD0, hcl⟩ := hD
  rw [hD0, List.map_map, List.map_map]
  refine List.map_congr_left fun e he => ?_
  have hc : (e.instL ls).ClosedN n := (hcl e he).instL
  simp only [Function.comp_apply]
  rw [place_instL]
  have e1 := place_entσ (m := id) hc (es := X) (fun L hL => by simp only [id]; omega) σ
  have e2 := place_entσ (m := id) hc (es := Y) (fun L hL => by simp only [id]; omega) σ
  rw [hX] at e1
  rw [hY] at e2
  rw [e1, e2]
  congr 1
  refine entσ_congr_terms σ ?_
  simp only [List.map_map]
  refine List.map_congr_left fun L hL => ?_
  have := hXY L (List.mem_range.1 hL)
  simpa using this

end Lean4Lean.VEnv.Glued

/-! # η containers, forward direction: the constructor application's arguments are typed at the container's -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

section ArgsTyped
variable {K : Base}

theorem aux_argsTyped {kp : Soulgem.Spec.KProfile} {p : RuleP} (_hp : p.Wf) {bJ : SBlock} {jJ qJ : Nat}
    (hnC : p.ctorC = (iCtor bJ jJ qJ).name)
    (hnp : p.introPar.length = bJ.nparams) (hnf : p.nf = (iCtor bJ jJ qJ).fields.length)
    (hLs : p.ctorLs.length = bJ.uvars)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain)
    (hcC : E.constants (iCtor bJ jJ qJ).name = some ⟨bJ.uvars, (iCtor bJ jJ qJ).type⟩)
    (hF : CtorFacts E bJ jJ qJ)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {ls' : List VLevel} (_hls'wf : ∀ l ∈ ls', l.WF K.U) (hbl : blockLs kp bJ ls' = p.ctorLs.map (VLevel.inst ls)) :
    OnCtx (p.tel.map (VExpr.instL ls)).reverse (E.IsType K.U) ∧
    ∀ k (hk : k < (p.asArgs (p.pre + p.nf) ls).length) (A : VExpr), (ctorTel kp bJ jJ qJ ls')[k]? = some A →
      E.HasType K.U (p.tel.map (VExpr.instL ls)).reverse ((p.asArgs (p.pre + p.nf) ls)[k]'hk)
        (A.subst (tσ .id ((p.asArgs (p.pre + p.nf) ls).take k))) := by
  let tI := p.tel.map (VExpr.instL ls)
  let lsJ := p.ctorLs.map (VLevel.inst ls)
  have hlsJwf : ∀ l ∈ lsJ, l.WF K.U := by
    intro l hl'
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'
    exact VLevel.WF.inst hls
  have hlsJlen : lsJ.length = bJ.uvars := by simp [lsJ, hLs]
  have hTTl := hTT.instL hls
  have hΓ : OnCtx tI.reverse (E.IsType K.U) := by
    have := TelTyped.ctx hTTl trivial
    simpa using this
  have hTy := TelTyped.isType hE hTTl trivial
  let as : List VExpr := p.asArgs (p.pre + p.nf) ls
  have hasl' : as.length = bJ.nparams + p.nf := by simp [as, RuleP.asArgs, hnp, Spec.vars]
  have hasl : as.length = bJ.nparams + (iCtor bJ jJ qJ).fields.length := by rw [hasl', hnf]
  have hintroE : p.intro.instL ls = appN (.const (iCtor bJ jJ qJ).name lsJ) as := by
    show (appN (.const p.ctorC p.ctorLs) (p.introPar ++ Spec.vars (p.pre + p.nf) p.pre p.nf)).instL ls = _
    rw [instL_appN, List.map_append, vars_instL, ← hnC]; rfl
  have hbody : E.HasType K.U tI.reverse (p.lb.instL ls) (p.res.instL ls) := by
    have := TelTyped.body hTTl; simpa [tI] using this
  rw [RuleP.lb_app] at hbody
  obtain ⟨A', B', -, hi⟩ := HasType.app_inv hE hΓ (show E.HasType K.U tI.reverse
    (.app _ (p.intro.instL ls)) _ from hbody)
  rw [hintroE] at hi
  have hresJ := ctor_type_instL (kp := kp) hF ls'
  rw [hbl] at hresJ
  have hc0 : (Soulgem.forallTel (ctorTel kp bJ jJ qJ ls')
      ((bJ.indApp jJ (bJ.nparams + (iCtor bJ jJ qJ).fields.length) (iCtor bJ jJ qJ).idx).instL lsJ)).ClosedN 0 := by
    have hh : (Soulgem.forallTel (ctorTel kp bJ jJ qJ ls')
        ((bJ.indApp jJ (bJ.nparams + (iCtor bJ jJ qJ).fields.length) (iCtor bJ jJ qJ).idx).instL (blockLs kp bJ ls'))).ClosedN 0 := by
      rw [← ctor_type_instL hF ls']; rw [hbl]; exact (hE.closedC hcC).instL
    rwa [hbl] at hh
  have hhead : E.HasType K.U tI.reverse (.const (iCtor bJ jJ qJ).name lsJ)
      ((Soulgem.forallTel (ctorTel kp bJ jJ qJ ls')
        ((bJ.indApp jJ (bJ.nparams + (iCtor bJ jJ qJ).fields.length) (iCtor bJ jJ qJ).idx).instL lsJ)).subst .id) := by
    rw [subst_id, ← hresJ]; exact HasType.const hcC hlsJwf hlsJlen
  refine ⟨hΓ, fun k hk A hA => ?_⟩
  have hkl : k < (ctorTel kp bJ jJ qJ ls').length := by
    have := (List.getElem?_eq_some_iff.1 hA).1; exact this
  have := hasType_appN_inv hI hE hΓ as _ _ _ (σ := .id) (R := A') (by simp [ctorTel, hF.plen]; omega) hi hhead k hk hkl
  rw [List.getElem?_eq_getElem hkl] at hA
  cases hA
  exact this


theorem aux_spineW {kp : Soulgem.Spec.KProfile} {p : RuleP} {bJ : SBlock} {jJ qJ : Nat} {E : VEnv} (hE : E.Ordered)
    (hF : CtorFacts E bJ jJ qJ) {ls ls' : List VLevel} (hls'wf : ∀ l ∈ ls', l.WF K.U)
    (hnp : p.introPar.length = bJ.nparams)
    (hΓ : OnCtx (p.tel.map (VExpr.instL ls)).reverse (E.IsType K.U))
    (hty : ∀ k (hk : k < (p.asArgs (p.pre + p.nf) ls).length) (A : VExpr), (ctorTel kp bJ jJ qJ ls')[k]? = some A →
      E.HasType K.U (p.tel.map (VExpr.instL ls)).reverse ((p.asArgs (p.pre + p.nf) ls)[k]'hk)
        (A.subst (tσ .id ((p.asArgs (p.pre + p.nf) ls).take k)))) :
    ∀ k ≤ bJ.nparams, Ctx.SubstEq E K.U (p.tel.map (VExpr.instL ls)).reverse
      (tσ .id ((p.asArgs (p.pre + p.nf) ls).take k)) (tσ .id ((p.asArgs (p.pre + p.nf) ls).take k))
      ((bJ.params.take k).reverse.map (VExpr.instL (blockLs kp bJ ls'))) := by
  have hlsB := blockLs_wf (kp := kp) (b := bJ) hls'wf
  have hpl : bJ.nparams = bJ.params.length := by simp [SBlock.nparams]
  intro k
  induction k with
  | zero => intro _; simp only [List.take_zero, List.reverse_nil, List.map_nil]; exact .nil
  | succ k ih =>
    intro hk
    have hW := ih (by omega)
    have hkp : k < bJ.params.length := by omega
    have hasl : k < (p.asArgs (p.pre + p.nf) ls).length := by
      simp [RuleP.asArgs, hnp, Spec.vars]; omega
    have e : (bJ.params.take (k + 1)).reverse = bJ.params[k]! :: (bJ.params.take k).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkp, getElem!_pos bJ.params k hkp]; simp
    have eT : (p.asArgs (p.pre + p.nf) ls).take (k + 1) =
        (p.asArgs (p.pre + p.nf) ls).take k ++ [(p.asArgs (p.pre + p.nf) ls)[k]'hasl] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hasl]; rfl
    rw [e, List.map_cons, eT, ← Soulgem.Spec.SBlock.tσ_snoc]
    obtain ⟨u, hu⟩ := (hF.params k hk).1
    refine .cons (u := u.inst (blockLs kp bJ ls')) hW (hu.instL hlsB) ?_
    have hA : (ctorTel kp bJ jJ qJ ls')[k]? = some (((iCtor bJ jJ qJ).paramTys bJ.nparams)[k]!.instL (blockLs kp bJ ls')) := by
      have hlt : k < ((iCtor bJ jJ qJ).paramTys bJ.nparams).length := by rw [hF.plen]; omega
      simp only [ctorTel, List.getElem?_map]
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, getElem!_pos _ k hlt]; rfl
    have h1 := hty k hasl _ hA
    obtain ⟨v, hc⟩ := hF.cparams k hk
    have h2 := (hc.instL hlsB).substDF hE hW.left.wf hΓ hW.left
    exact IsDefEq.defeqDF h2 h1
end ArgsTyped
end Lean4Lean.VEnv.Glued
