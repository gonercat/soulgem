module

public import Soulgem.Rules.TRecC

/-! The rules of the recursors of a block satisfy the hypotheses of the model. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE
open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits blockKey)
open Inj

theorem pushes_low {as : List Term} {i v : Nat} {σ : Nat → Term} (h : v < as.length + i) :
    pushes σ (as.map (·.shift i 0) ++ lst .var i) v = upn i (pushes σ as) v := by
  rw [pushes_append]
  by_cases hv : v < i
  · rw [upn_lt hv]
    have := congrFun (pushes_lst (k := i) (τ := .var)) v
    rw [← this]; exact pushes_base (by rw [lst_length]; exact hv)
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hv)
    have h1 := pushes_add (as := lst .var i) (σ := pushes σ (as.map (·.shift i 0))) (i := w)
    rw [lst_length] at h1
    rw [h1, upn_ge, shift_wk]
    have h2 := congrFun (pushes_cmp (as := as) (σ := σ) (τ := wk i)) w
    rw [show (as.map (·.shift i 0)) = as.map (·.subst (wk i)) from List.map_congr_left fun _ _ => shift_wk]
    refine (pushes_base (by simp; omega)).trans h2.symm

theorem _root_.Inj.TelEq.sub {E : Sig} (hE : ClosedEnv E) {n : Nat} {Δ : Tele} : ∀ {Δ' : Tele} {Γ Θ : Ctx} {σ : Nat → Term}, SubEq E n Γ Θ σ σ → TelEq E n Θ Δ Δ' → TelEq E n Γ (telS σ Δ) (telS σ Δ') := by
  induction Δ with
  | nil => intro Δ' _ _ _ _ h; cases Δ' with | nil => trivial | cons => exact h.elim
  | cons A Δ ih =>
    intro Δ' Γ Θ σ hσ h
    cases Δ' with
    | nil => exact h.elim
    | cons A' Δ' =>
      obtain ⟨⟨l, h1, h2⟩, h3⟩ := h
      have h4 := h1.subst hE hσ
      exact ⟨⟨l, h4, h2.subst hE hσ⟩, ih (hσ.up hE h4 h4) h3⟩

theorem telEq_mL {E : Sig} (hE : SigOK E) {B : Block} {Δ : Tele} : ∀ {Δ' : Tele} {Γ : Ctx}, CtxOK E B.recUnivs Γ → TelEq E B.recUnivs Γ Δ Δ' →
    TelEq E B.recUnivs (Γ.map (·.instL (mL B))) (Δ.map (·.instL (mL B))) (Δ'.map (·.instL (mL B))) := by
  induction Δ with
  | nil => intro Δ' _ _ h; cases Δ' with | nil => trivial | cons => exact h.elim
  | cons A Δ ih =>
    intro Δ' Γ hΓ h
    cases Δ' with
    | nil => exact h.elim
    | cons A' Δ' =>
      obtain ⟨⟨l, h1, h2⟩, h3⟩ := h
      exact ⟨⟨_, at_mL hE hΓ h1, at_mL hE hΓ h2⟩, ih (Γ := A :: Γ) ⟨⟨_, h1⟩, hΓ⟩ h3⟩

end TE

namespace Inj
open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits blockKey)

theorem instL_pushes {as : List Term} {ls : List Level} : ∀ {σ : Nat → Term}, (fun i => (pushes σ as i).instL ls) = pushes (fun i => (σ i).instL ls) (as.map (·.instL ls)) := by
  induction as with
  | nil => exact rfl
  | cons a as ih =>
    intro σ
    refine ih.trans ?_
    rw [show (fun i => (push a σ i).instL ls) = push (a.instL ls) (fun i => (σ i).instL ls) from funext fun i => by cases i <;> rfl]; rfl

theorem pushes_mL {as : List Term} {B : Block} {t : Term} : (t.subst (pushes .var as)).instL (TE.mL B) = (t.instL (TE.mL B)).subst (pushes .var (as.map (·.instL (TE.mL B)))) := by
  rw [LeanRules.Term.instL_subst, instL_pushes]; rfl

section
variable {H : Name → Nat} {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : TE.Blk H E B t Con) {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family}
  (h : TE.Host H E B f ls Ds B₀ g)
/-- The equation of a rule is an equation of the block. -/
theorem ruleD_eqn (h : TE.Host H E B f ls Ds B₀ g) {q i : Nat} {c c₀ : Ctor} (hc : f.ctors[i]? = some c) (hc₀ : g.ctors[i]? = some c₀) :
    (ruleD H B B₀ g q c c₀).eqn (recD H B j f ls Ds B₀ g) =
      ⟨B.recUnivs, B.motiveFirst (lams (B.recPrefix ++ TE.fldT B c) (apps (.const (B.recName j) B.recLevels) (TE.rargsT B f c))), B.motiveFirst (lams (B.recPrefix ++ TE.fldT B c) (TE.rhsT B q c))⟩ ∧
    (ruleD H B B₀ g q c c₀).rargs (recD H B j f ls Ds B₀ g) = (TE.rargsT B f c).map (·.instL (TE.mL B)) := by
  have hl : (TE.fldT B c).length = c.fields.length := by simp [TE.fldT, TE.telS_length, TE.types_length]
  have h1 : (ruleD H B B₀ g q c c₀).rargs (recD H B j f ls Ds B₀ g) = (TE.rargsT B f c).map (·.instL (TE.mL B)) := by
    simp only [RuleD.rargs, RuleD.cargs, ruleD, recD, TE.rargsT, List.map_append, List.length_map, hl, List.map_cons, List.map_nil]
    congr 1
    · simp only [vars, lst, List.map_map]; rfl
    · congr 2
      rw [TE.conT, h.hat, subst_apps, subst_apps, ← apps_append, instL_apps, List.map_append, TE.lst_instL]
      show apps (.const c₀.name _) _ = _
      rw [← (h.ctor i c c₀ hc hc₀).1]
      refine congrArg (fun as => apps _ (as ++ _)) ?_
      simp only [List.map_map]
      refine List.map_congr_left fun D _ => ?_
      simp only [Function.comp]
      rw [TE.shift_wk, TE.instL_wk (k := c.fields.length)]
  refine ⟨?_, h1⟩
  have h2 : (recD H B j f ls Ds B₀ g).pre ++ (ruleD H B B₀ g q c c₀).F = (B.recPrefix ++ TE.fldT B c).map (·.instL (TE.mL B)) := by simp [recD, ruleD]
  rw [RuleD.eqn, h2, h1, TE.mL_first, TE.mL_first, lams_instL, lams_instL, instL_apps]
  refine congrArg (fun us => Eqn.mk B.recUnivs (lams _ (apps (.const _ us) _)) _) ?_
  exact TE.mL_rec.symm

variable {v : Nat → Nat} {M : Nat} {Ω : Sig} (hΩ : SigOK Ω) (hle : (TE.sg H M (.induct B :: E)).Le Ω)
include hB hf h hΩ hle

theorem ruleOK {M' : Nat} {r : RuleD} (hr : r ∈ (recD H B j f ls Ds B₀ g).rules) : RuleOK ((TE.E₂ (TE.sg H M E) B)) ((TE.E₃ (TE.sg H M E) B)) Ω M' v (recD H B j f ls Ds B₀ g) r := by
  obtain ⟨q, i, c, c₀, h1, h2, h3, rfl⟩ := (rules_mem hB hf h).1 hr
  obtain ⟨E', t', Con', hB₀, h0⟩ := h.blk hB
  have eK : (TE.E₂ (TE.sg H M E) B).H.c (recD H B j f ls Ds B₀ g).name = H (blockKey B) + 2 := recH hB _ (TE.recConst_eq hf)
  have hD := data₂ hB
  have hD₃ := data₃ hB
  have hw := hD.ok
  have hw₃ := hD₃.ok
  have hl : (TE.fldT B c).length = c.fields.length := by simp [TE.fldT, TE.telS_length, TE.types_length]
  have hlF : (ruleD H B B₀ g q c c₀).F.length = c.fields.length := by simp [ruleD, hl]
  have hcn : c.fields.length = c₀.fields.length := by
    have := (h.ctor i c c₀ h2 h3).2.length
    simpa [TE.types_length, TE.telS_length] using this
  have hra := (ruleD_eqn (q := q) (j := j) h h2 h3).2
  have hc : c ∈ f.ctors := List.mem_of_getElem? h2
  have hinst {t : Term} (ht : LScoped B₀.univs t) : (t.instL ls).instL (TE.mL B) = t.instL (ls.map (·.inst (TE.mL B))) := instL_instL (h.len ▸ ht)
  have hty₀ : IsTel (TE.E₁ (TE.bsg H E' B₀) B₀) B₀.univs B₀.params.reverse (B₀.types c₀) := by
    obtain ⟨j', hj'⟩ := List.getElem?_of_mem (List.mem_append_left B₀.nested h.mem)
    exact (TE.ctorF hB₀.bj hB₀.g₁ hj' (List.mem_of_getElem? h3)).tele
  have hres : ((recD H B j f ls Ds B₀ g).res.subst (pushes .var ((ruleD H B B₀ g q c c₀).rargs (recD H B j f ls Ds B₀ g)))) = (TE.res B (wk (TE.off B)) (TE.Cv B) j f c).instL (TE.mL B) := by
    rw [hra, ← TE.res_at hD hf h1, pushes_mL]; rfl
  have hΓ₃ := TE.rule_ctx hD₃ hf h1
  have hO := to_Ω hB hle
  constructor
  case mem => exact hr
  case T => rfl
  case len => rw [hlF, hcn]; exact TE.types_length.symm
  case Dlen => simp only [recD, List.length_map]; exact h.dlen hB
  case llen => simp only [recD, List.length_map]; exact h.len
  case clen =>
    have := (TE.ctorF hB.bj hB.g₁ hf hc).args.length.1
    simpa [ruleD, recD, TE.cidxT, TE.idxT, TE.telS_length] using this
  case con =>
    refine ⟨.var, ?_⟩
    rw [eK]
    have hE := hw.closed
    have hΓ := TE.rule_ctx hD hf h1
    have hk := SubEq.wk hE hΓ
    have hρ := SubEq.cmp hE (TE.alg_pre hD).par hk
    rw [List.length_reverse, hl] at hρ
    have ha := h.par hB hw TE.le_axs TE.recUnivs_le hρ (σ := .var)
    have hv := SubEq.args (SubEq.id hE hΓ)
    rw [hl] at hv
    have hv' := (h.fields_iff hB hw TE.le_axs TE.recUnivs_le hρ h2 h3).1 (Args.telS' hv)
    have hs₀ (i : Nat) (A : Term) (hA : ((B₀.types c₀).map (·.instL ls))[i]? = some A) : Below (B₀.params.length + i) A := by
      rw [List.getElem?_map] at hA
      obtain ⟨A', hA', rfl⟩ := Option.map_eq_some_iff.1 hA
      have := (hty₀.belowL hB₀.r₁.cl i A' hA').1
      rw [List.length_reverse] at this
      exact below_instL.2 this
    have hdl := h.dlen hB
    have h5 := ha.append (hv'.closedW (σ' := pushes .var _) hs₀ fun i hi => pushes_base (by simpa [hdl] using hi))
    have h6 := (TE.args_mL hw hΓ h5)
    rw [recD_ctx]
    have e1 : ((B₀.params.map (·.instL ls)) ++ (B₀.types c₀).map (·.instL ls)).map (·.instL (TE.mL B)) = Tele.instL (ruleD H B B₀ g q c c₀).C.tele (recD H B j f ls Ds B₀ g).lsT := by
      rw [← List.map_append, List.map_map]
      refine List.map_congr_left fun A hA => ?_
      rcases List.mem_append.1 hA with hA | hA
      · obtain ⟨k, hk⟩ := List.getElem?_of_mem hA
        exact hinst ((h.par_ok hB).belowL hB.r₁.cl.at k A hk).2
      · obtain ⟨k, hk⟩ := List.getElem?_of_mem hA
        exact hinst (hty₀.belowL hB₀.r₁.cl k A hk).2
    have e2 : (Ds.map (·.subst (TE.cmp (wk (TE.off B)) (wk c.fields.length))) ++ lst .var c.fields.length).map (·.instL (TE.mL B)) = (ruleD H B B₀ g q c c₀).cargs (recD H B j f ls Ds B₀ g) := by
      rw [RuleD.cargs, hlF, List.map_append, TE.lst_instL]
      refine congrArg (· ++ _) ?_
      simp only [recD, List.map_map]
      refine List.map_congr_left fun D _ => ?_
      simp only [Function.comp]
      rw [← TE.subst_cmp, TE.shift_wk, TE.instL_wk (k := c.fields.length)]
    rw [e1, e2] at h6
    exact h6
  case fld =>
    intro k A A₀ hA hA₀
    rw [eK]
    have hE := hw.closed
    have hΓp : CtxOK (TE.E₂ (TE.bsg H E B) B) B.recUnivs B.recPrefix.reverse := by simpa using (TE.prefix_ty hD).ctx (Γ := []) trivial
    have hT := TelEq.lift hw TE.recUnivs_le ((TE.params_ctx hB.bj hB.g₁).mono TE.le_axs) ((h.ctor i c c₀ h2 h3).2.mono TE.le_axs)
    have hT := TE.telEq_mL hw hΓp (hT.sub hE (TE.alg_pre hD).par)
    rw [List.map_reverse] at hT
    have hA₀' : (B₀.types c₀)[k]? = some A₀ := hA₀
    obtain ⟨l, h4⟩ := hT.get hA (A' := ((A₀.instL ls).subst (upn k (TE.cmp (pushes .var Ds) (wk (TE.off B))))).instL (TE.mL B)) (by
      rw [TE.telS_telS, List.getElem?_map, TE.telS_get, List.getElem?_map, hA₀']; rfl)
    have hk : k < c.fields.length := hlF ▸ (List.getElem?_eq_some_iff.1 hA).1
    refine ⟨l, ?_⟩
    have e : (A₀.instL (recD H B j f ls Ds B₀ g).lsT).subst (pushes .var ((recD H B j f ls Ds B₀ g).Ds.map (·.shift k 0) ++ vars k 0)) =
        ((A₀.instL ls).subst (upn k (TE.cmp (pushes .var Ds) (wk (TE.off B))))).instL (TE.mL B) := by
      obtain ⟨hwf, hwl⟩ := hty₀.belowL hB₀.r₁.cl k A₀ hA₀'
      rw [List.length_reverse] at hwf
      rw [TE.pushes_cmp, LeanRules.Term.instL_subst, show (recD H B j f ls Ds B₀ g).lsT = ls.map (·.inst (TE.mL B)) from rfl, ← hinst hwl]
      refine (below_instL.2 (below_instL.2 hwf)).congr fun w hw' => ?_
      rw [show vars k 0 = lst .var k from rfl, TE.pushes_low (by simpa [recD, h.dlen hB] using hw')]
      by_cases hwk : w < k
      · rw [upn_lt hwk, upn_lt hwk]; rfl
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hwk)
        rw [upn_ge, upn_ge, LeanRules.Term.instL_shift]
        refine congrArg (Term.shift k 0) ?_
        have := congrFun (instL_pushes (as := Ds.map (·.subst (wk (TE.off B)))) (ls := TE.mL B) (σ := TE.cmp .var (wk (TE.off B)))) u
        refine Eq.trans (pushes_base ?_) this.symm
        have := h.dlen hB
        simp [recD]; omega
    rw [e]
    exact h4.mono ((TE.le_E₂ hB).trans hO)
  case args =>
    refine ⟨.var, ?_⟩
    rw [eK, recD_tele h, recD_ctx, hra]
    exact (TE.args_mL hw₃ hΓ₃ (TE.rargs_ok hD₃ hf h1))
  case res => rw [eK, hres, recD_ctx]; exact TE.at_mL hw₃ hΓ₃ (TE.res_ok hD₃ hf h1)
  case b => rw [eK, hres, recD_ctx]; exact TE.at_mL hw₃ hΓ₃ (TE.sides_ok hD₃ hf h1 (fun _ h => List.mem_append_left _ h) (recH hB)).2
  case eqn =>
    rw [eK]
    have hs := (TE.le_E₃ hB).trans hO
    have hΩ' : SigOK (Ω.at (H (blockKey B) + 2)) := hΩ.at
    have hDΩ := hD₃.mono hs hΩ'
    have hΓ := TE.rule_ctx hDΩ hf h1
    have hH : ∀ c ∈ B.recConsts, (Ω.at (H (blockKey B) + 2)).H.c c.name = (Ω.at (H (blockKey B) + 2)).M := fun c hc => by
      show Ω.H.c _ = _; rw [← hle.ht]; exact recH hB c hc
    have h4 := TE.sides_ok hDΩ hf h1 (fun _ h => hs.const _ (List.mem_append_left _ h)) hH
    have h5 := TE.at_mL hΩ' hΓ h4.1
    have h6 := TE.at_mL hΩ' hΓ h4.2
    have h7 := TE.at_mL hΩ' hΓ (TE.res_ok hDΩ hf h1)
    have hΘ := TE.tel_mL (Γ := []) hΩ' trivial (IsTel.append.2 ⟨TE.prefix_ty hDΩ, by rw [List.append_nil]; exact TE.fld_ok hDΩ hf h1⟩)
    have hm₀ : _ ∈ B.iotaEqns := List.mem_iff_getElem?.2 ⟨_, TE.iota_get h1⟩
    have hm := hle.eqn _ (List.mem_append_left E.eqns (List.mem_append_left _ (List.mem_append_left _ hm₀)))
    have hk := hB.bj.ekey _ (List.mem_append_left _ (List.mem_append_left _ hm₀))
    rw [← (ruleD_eqn (H := H) (q := q) (j := j) h h2 h3).1] at hm hk
    have hx : (ruleD H B B₀ g q c c₀).F.reverse ++ (recD H B j f ls Ds B₀ g).pre.reverse = ((recD H B j f ls Ds B₀ g).pre ++ (ruleD H B B₀ g q c c₀).F).reverse := by simp
    have hy : (recD H B j f ls Ds B₀ g).pre ++ (ruleD H B B₀ g q c c₀).F = (B.recPrefix ++ TE.fldT B c).map (·.instL (TE.mL B)) := by simp [recD, ruleD]
    have hz : ((TE.fldT B c).reverse ++ B.recPrefix.reverse).map (·.instL (TE.mL B)) = ((B.recPrefix ++ TE.fldT B c).map (·.instL (TE.mL B))).reverse := by simp
    have e3 : (apps (.const (B.recName j) B.recLevels) (TE.rargsT B f c)).instL (TE.mL B) = apps (.const (recD H B j f ls Ds B₀ g).name (Level.params B.recUnivs)) ((ruleD H B B₀ g q c c₀).rargs (recD H B j f ls Ds B₀ g)) := by
      rw [hra, instL_apps]; exact congrArg (fun us => apps (.const _ us) _) TE.mL_rec
    rw [hz] at h5 h6 h7
    rw [e3] at h5
    rw [hres, hx, hy]
    refine J.of_eqn (E := Ω.at (H (blockKey B) + 2)) hΩ'.closed (q := (ruleD H B B₀ g q c c₀).eqn (recD H B j f ls Ds B₀ g)) hm ⟨_, ?_, params_fit (Nat.le_refl _)⟩ (hy ▸ rfl) (hy ▸ rfl) hΘ h7 h5 h6
    show Ω.H.q _ _; rw [← hle.ht]; exact hk
  case lfit =>
    rw [eK]
    have e : (TE.E₂ (TE.sg H M E) B).H.c c₀.name = H (blockKey B₀) + 2 := congrArg (· + 2) (hB₀.lvl.con h.mem (List.mem_of_getElem? h3))
    show Fits ((TE.E₂ (TE.sg H M E) B).H.c c₀.name) _ (ls.map (·.inst (TE.mL B)))
    rw [e]
    exact OwnTheory.Fits.inst TE.mL_fits (fun l hl => TE.scoped_mono (h.sc l hl) TE.recUnivs_le) TE.mL_len (h.cfit c₀ (List.mem_of_getElem? h3))
  case hq =>
    intro k hk
    have hm₀ : _ ∈ B.iotaEqns := List.mem_iff_getElem?.2 ⟨_, TE.iota_get h1⟩
    have hk' := hB.bj.ekey _ (List.mem_append_left _ (List.mem_append_left _ hm₀))
    rw [← (ruleD_eqn (H := H) (q := q) (j := j) h h2 h3).1] at hk'
    rw [← hle.ht] at hk
    rw [eK]
    exact Eq.trans hk (Eq.symm hk')
end
end Inj
