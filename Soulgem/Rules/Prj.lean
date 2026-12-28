module

public import Soulgem.Rules.Typ3
public import Soulgem.Rules.Env

/-! The projections of a structure keep the types of the fields. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

theorem flds'_take {z : D} {i j : Nat} (h : j ≤ i) : (flds' z i).take j = flds' z j := by simp only [flds', ← List.map_take, List.take_range, Nat.min_eq_left h]
theorem flds'_get {z : D} {i j : Nat} {x : D} (h : (flds' z i)[j]? = some x) : j < i ∧ x = fldC j z := by
  have hj : j < i := by have := (List.getElem?_eq_some_iff.1 h).1; simpa [flds'] using this
  simp only [flds', List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at h; exact ⟨hj, h.symm⟩
theorem prjs_get {nm : Name} {u : Term} {i j : Nat} {x : Term} (h : (prjs nm u i)[j]? = some x) : j < i ∧ x = .proj nm j u := by
  have hj : j < i := by have := (List.getElem?_eq_some_iff.1 h).1; simpa [prjs] using this
  simp only [prjs, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at h; exact ⟨hj, h.symm⟩

theorem over_instL' {p : Projection} {ls : List Level} {u : Nat} {Ps : List Term} (hl : ls.length = u) :
    (Projection.over p (Level.params u) Ps).instL ls = Projection.over p ls (Ps.map (·.instL ls)) := by
  simp only [Projection.over, Projection.at, instL_params, instL_apps, List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 2
  exact List.map_congr_left fun P _ => instL_shift

section
variable {E₀ E E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat}

/-- The values of projections have their types. -/
def ProjC (E : Sig) (S : Sys E₀ n) (v : Nat → Nat) (K : Itp) (p : Projection) : Prop := ∀ ls (as : List (D × Term)) x s ρ σ, ls.length = p.univs → (∀ l ∈ ls, l.Scoped n) → FitsIn (E.H.p p) E.M ls → S.Prj p ls (as.map (·.2)) → (∀ a ∈ as, Coh a.1) →
    S.Eq s s (apps (.const p.typeName ls) (as.map (·.2))) → Coh x →
    R S.ops (appD S (K p.typeName ls) as) x (S.cls (apps (.const p.typeName ls) (as.map (·.2))) s) = x →
    R S.ops (appD S (val S K (litV S K v) v (p.type.instL ls) ρ σ) (as ++ [(x, s)])) (fldC p.index x)
      (S.cls (Projection.at p ls (as.map (·.2)) s) (.proj p.typeName p.index s)) = fldC p.index x

theorem IOK.addProjs {K : Itp} (h : IOK E S K (litV S K v) v) {ps : List Projection} (hp : ∀ p ∈ ps, ProjC E S v K p) : IOK (E.addProjs ps) S K (litV S K v) v :=
  ⟨fun c hc ls ls' hl => h.const_eq c hc ls ls' ⟨hl.1, hl.2, hl.3⟩, fun c hc ls hl => h.const_coh c hc ls ⟨hl.1, hl.2, hl.3⟩, fun c hc ls hl => h.const_ty c hc ls ⟨hl.1, hl.2, hl.3⟩, h.lit, h.eqn, fun p h1 => (List.mem_append.1 h1).elim (h.proj p) (hp p)⟩

variable {T : TyD} (hT : TyS E E₁ S T) {ls : List Level} (hl : LvOK E n T.const ls) {Fs : Tele} (hF : T.fields = some Fs)
include hT hF

theorem TyS.tele_eq : T.tele = T.params := by simp [TyD.tele, hT.ty.idx (by simp [hF])]

theorem TyS.stage_le (i : Nat) : (T.stage E i).Le E₁ :=
  ⟨hT.le.consts, hT.le.eqns, fun p hp => (List.mem_append.1 hp).elim (hT.le.projections p) fun hp => hT.projs p (List.mem_of_mem_take hp), hT.le.prf, hT.le.ht, hT.le.bud⟩

include hl

theorem TyS.up : LvCtx E n (T.over ls :: (Tele.instL T.params ls).reverse) (T.over (Level.params T.univs) :: T.params.reverse) ls ls := by
  have := (hT.ptele hl hl .rfl hF).2.up hT.sig.closed hT.sig.lev hl.1 hl.2 hl.2 .rfl hl.3 (hT.ty.over_ty hT.sig (hT.ty.idx (by simp [hF])))
  rwa [over_instL hl.1] at this

variable (hft : Fits T.ph E.M ls)
include hft

theorem TyS.over_arg {i : Nat} {A : Term} (hA : Fs[i]? = some A) :
    ∃ l : Level, l.Scoped n ∧ Within l E.M ∧ J (T.stage E i) n (T.over ls :: (Tele.instL T.params ls).reverse) ((A.instL ls).subst (T.sub i)) ((A.instL ls).subst (T.sub i)) (.sort l) ∧
      J E₁ n (T.over ls :: (Tele.instL T.params ls).reverse) (Projection.over (T.projAt i A) ls (vars T.params.length 0)) ((A.instL ls).subst (T.sub i)) (.sort l) ∧
      ((T.level.inst ls).eval v = 0 → l.eval v = 0) := by
  obtain ⟨l, h0, hw, h1, h2⟩ := hT.ty.field _ i A hF hA
  have h3 := hT.up hl hF
  have h4 := hT.ty.stage_ok hT.sig hF i
  have h5 := h1.instL h4.closed h4.lev hl.1 hl.2 hl.2 .rfl hft (CtxOK.mono Sig.le_addProjs h3.ctx) fun i A hA => ⟨(h3.var i A hA).1.mono Sig.le_addProjs, (h3.var i A hA).1.mono Sig.le_addProjs⟩
  have h6 := (hT.ty.proj_over hT.sig hF hT.sig₁.at ((hT.stage_le hF i).at (Nat.le_refl _)) hw h1).instL hT.sig₁.closed hT.sig₁.lev hl.1 hl.2 hl.2 .rfl (hft.mono hT.le.bud) (CtxOK.mono hT.le h3.ctx)
    fun i A hA => ⟨(h3.var i A hA).1.mono hT.le, (h3.var i A hA).1.mono hT.le⟩
  rw [sub_instL] at h5 h6
  rw [over_instL' (u := T.univs) hl.1, vars_instL] at h6
  exact ⟨_, h5.levels.2.2, hw.inst hft (j := 1) h0.levels.2.2 hl.1 (Nat.le_add_left _ _), h5, h6, fun h => by rw [Level.eval_inst]; exact h2 _ (by rw [← Level.eval_inst]; exact h)⟩

/-- The label of a projection at the type of the field. -/
theorem TyS.prj_lab {σ : Nat → Term} (hσ : SubE S (Tele.instL T.params ls).reverse σ σ) {s : Term} (hs : S.Eq s s ((T.over ls).subst σ)) {i : Nat} {A : Term} (hA : Fs[i]? = some A) :
    let Ps := (vars T.params.length 0).map (·.subst σ)
    S.ops.pj T.name (S.Arg T.name ls Ps) i (S.cls ((T.over ls).subst σ) s) = S.cls ((A.instL ls).subst (pushes σ (prjs T.name s i))) (.proj T.name i s) ∧
      S.cls (Projection.at (T.projAt i A) ls Ps s) (.proj T.name i s) = S.cls ((A.instL ls).subst (pushes σ (prjs T.name s i))) (.proj T.name i s) := by
  intro Ps
  obtain ⟨l, hls, hlw, _, h1, _⟩ := hT.over_arg hl hF hft (v := fun _ => 0) hA
  have hp := List.mem_of_getElem? (projs_get hF hA)
  have h2 : (T.over ls).subst σ = apps (.const T.name ls) Ps := subst_apps
  have h3 := hT.cl.sub h1 (hσ.snoc hs hs hs)
  rw [sub_push, ← up_inst, over_up hT.sig₁.closed (hT.projs _ hp), over_inst hT.sig₁.closed (hT.projs _ hp)] at h3
  have h4 := Sys.cls_conv (a := .proj T.name i s) h3
  have ho := (hT.over_eq hl hl .rfl hF).mono hT.le
  have h5 : S.Prj (T.projAt i A) ls Ps := hT.cl.prj (hT.projs _ hp) hl.1 ⟨T.ph, hT.le.ht ▸ (hT.ty.hp _ hp _).2 rfl, hft.mono hT.le.bud⟩ ho (h1.trans (.symm (.sort hls hls .rfl (hlw.mono hT.le.bud)) h1)) hσ
  have h6 : S.Arg T.name ls Ps ls Ps := by
    have := hT.cl'.arg hT.ty.mem rfl hl hl.2 .rfl (σ := σ) (σ' := σ) (by rw [hT.tele_eq hF]; exact hσ)
    rwa [hT.tele_eq hF] at this
  refine ⟨?_, h4⟩
  rw [← h4, h2]
  exact Sys.pj_cls (p := T.projAt i A) (hT.projs₀ _ hp) h5 h6 (h2 ▸ hs)

variable {K : Itp} (hI : IOK E S K (litV S K v) v)
include hI

section
variable {ρ : Nat → D} {σ : Nat → Term} (hρ : EnvOK S K (litV S K v) v (Tele.instL T.params ls).reverse ρ σ σ)
include hρ

/-- The code of a structure type. -/
theorem TyS.code_struct (h0 : (T.level.inst ls).eval v ≠ 0) {x : D} (hx : Coh x) {c : Lab} :
    R S.ops (T.code S v K ls ρ σ) x c = x ↔ (∀ t, x t → ∃ i u, t = .fld i u) ∧
      ∀ i, R S.ops (scodB S v K T ls Fs i ρ σ x c) (fldC i x) (S.ops.pj T.name (S.Arg T.name ls ((vars T.params.length 0).map (·.subst σ))) i c) = fldC i x := by
  have hk : T.kind v E₀.M ls = .struct := by unfold TyD.kind; rw [ite_eq_right h0]; exact ite_eq_left ⟨by simp [hF], hT.bud ▸ hft⟩
  have hg {i : Nat} {z : D} {d : Lab} : (fun t => ∃ Fs, T.fields = some Fs ∧ scodB S v K T ls Fs i ρ σ z d t) = scodB S v K T ls Fs i ρ σ z d :=
    D.ext fun t => ⟨fun ⟨Fs', h1, h2⟩ => by rw [hF] at h1; cases h1; exact h2, fun h => ⟨Fs, hF, h⟩⟩
  unfold TyD.code
  rw [hk, hT.tele_eq hF]
  refine (R_structC hx (fun i d => ?_) (fun i X Y d h => ?_) fun i X d hX => ?_).trans ?_
  · exact (congrArg Cont (funext fun X => hg)).mpr (scodB_cont (J := fun _ => K) (ρ := fun _ => ρ) (fun _ _ => cont_const) (fun _ => cont_const) cont_id)
  · rw [hg, hg]; exact scodB_loc h
  · rw [hg]; exact hT.scodB_coh hl hl .rfl hF hft hI hρ hX d
  · exact and_congr_right fun _ => forall_congr' fun i => by rw [hg]

/-- The fields of an element of a structure type have their types. -/
theorem TyS.fld_ret (h0 : (T.level.inst ls).eval v ≠ 0) {x : D} (hx : Coh x) {s : Term} (hs : S.Eq s s ((T.over ls).subst σ))
    (h : R S.ops (T.code S v K ls ρ σ) x (S.cls ((T.over ls).subst σ) s) = x) {i : Nat} (hi : i ≤ Fs.length) :
    ret S K (litV S K v) v (Tele.instL (Fs.take i) ls) ρ σ (fldArgs T.name x s i) = (pushes ρ (flds' x i), pushes σ (prjs T.name s i)) := by
  have h1 := ((hT.code_struct hl hF hft hI hρ h0 hx).1 h).2
  induction i using Nat.strongRecOn with
  | _ i ih =>
    refine ret_fix (by simp [flds', hi]) (by simp [prjs, hi]) fun j A y u hA hy hu => ?_
    obtain ⟨hj, rfl⟩ := flds'_get hy
    obtain ⟨_, rfl⟩ := prjs_get hu
    obtain ⟨B, hB, rfl⟩ : ∃ B, Fs[j]? = some B ∧ B.instL ls = A := by simpa [Tele.instL, List.getElem?_take_of_lt hj] using hA
    have h2 := h1 j
    rw [hT.scodB_at hl hl .rfl hF hft hI hρ hs hB hx] at h2
    dsimp only at h2
    rw [ih j hj (by omega), (hT.prj_lab hl hF hft hρ.1 hs hB).1] at h2
    have e1 : ((List.range i).map fun j => fldC j x).take j = flds' x j := flds'_take (Nat.le_of_lt hj)
    have e2 : ((List.range i).map fun j => Term.proj T.name j s).take j = prjs T.name s j := prjs_take (Nat.le_of_lt hj)
    rw [e1, e2]
    exact h2

theorem TyS.fld_ty_ret (h0 : (T.level.inst ls).eval v ≠ 0) {x : D} (hx : Coh x) {s : Term} (hs : S.Eq s s ((T.over ls).subst σ))
    (h : R S.ops (T.code S v K ls ρ σ) x (S.cls ((T.over ls).subst σ) s) = x) {i : Nat} {A : Term} (hA : Fs[i]? = some A) :
    R S.ops (val S K (litV S K v) v (A.instL ls) (pushes ρ (flds' x i)) (pushes σ (prjs T.name s i))) (fldC i x)
      (S.cls ((A.instL ls).subst (pushes σ (prjs T.name s i))) (.proj T.name i s)) = fldC i x := by
  have h2 := ((hT.code_struct hl hF hft hI hρ h0 hx).1 h).2 i
  rw [hT.scodB_at hl hl .rfl hF hft hI hρ hs hA hx] at h2
  dsimp only at h2
  rwa [hT.fld_ret hl hF hft hI hρ h0 hx hs h (Nat.le_of_lt (List.getElem?_eq_some_iff.1 hA).1), (hT.prj_lab hl hF hft hρ.1 hs hA).1] at h2
end

omit hft
variable (hV : TyVal S v K T)
include hV

/-- The value of a type at the variables. -/
theorem TyS.over_val {xs : List D} {us : List Term} (hx : xs.length = T.params.length) (hu : us.length = T.params.length)
    (h : EnvOK S K (litV S K v) v (Tele.instL T.params ls).reverse (pushes (fun _ => bot) xs) (pushes .var us) (pushes .var us)) :
    val S K (litV S K v) v (T.over ls) (pushes (fun _ => bot) xs) (pushes .var us) = T.code S v K ls (pushes (fun _ => bot) xs) (pushes .var us) := by
  have h' : EnvOK S K (litV S K v) v ((Tele.instL T.params ls).reverse ++ []) (pushes (fun _ => bot) xs) (pushes .var us) (pushes .var us) := by simpa using h
  have hx' : xs.length = (Tele.instL T.params ls).length := by simpa using hx
  have hu' : us.length = (Tele.instL T.params ls).length := by simpa using hu
  have h1 := h'.ret_fix hx' hu'
  have h2 := (hT.app_code hl hI hV (as := xs.zip us) (h'.cohs hx' hu') (by rw [hT.tele_eq hF]; simp [hx, hu])
    (by rw [hT.tele_eq hF]; exact .of hu' fun j A u hA h3 => h'.1.arg hu' hA h3)).2
  rw [hT.tele_eq hF, h1] at h2
  refine Eq.trans ?_ h2
  rw [TyD.over, val_apps, ← hu, vars_zip (hx.trans hu.symm)]
  rfl
end
end Inj
