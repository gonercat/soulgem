module

public import Soulgem.Rules.Args
import all Init.Prelude

/-! The type constructors of a block. A structure with projections has the types of its fields in its value. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

/-- A type constructor. `fields` are the field types of its constructor, over the parameters, when it has projections;
`ph` is the height of the projections. -/
structure TyD where
  name : Name
  univs : Nat
  params : Tele
  indices : Tele
  level : Level
  fields : Option Tele
  ph : Nat

namespace TyD
variable (T : TyD)

def tele : Tele := T.params ++ T.indices
def const : Const := ⟨T.name, T.univs, pis T.tele (.sort T.level)⟩
/-- The type at its parameters. -/
def over (ls : List Level) : Term := apps (.const T.name ls) (vars T.params.length 0)
/-- The variables of field `i` over the structure. -/
def sub (i : Nat) (v : Nat) : Term := if v < i then .proj T.name (i - 1 - v) (.var 0) else .var (v - i + 1)
def projAt (i : Nat) (A : Term) : Projection := ⟨T.name, i, T.univs, lams (T.params ++ [T.over (Level.params T.univs)]) (A.subst (T.sub i))⟩
def projs : List Projection := match T.fields with
  | none => []
  | some Fs => Fs.mapIdx T.projAt
end TyD

section
variable {E₀ : Sig} {n : Nat} (S : Sys E₀ n) (v : Nat → Nat)

/-- The projections of `u` with their values in `z`. -/
def fldArgs (nm : Name) (z : D) (u : Term) (i : Nat) : List (D × Term) := ((List.range i).map fun j => fldC j z).zip ((List.range i).map fun j => .proj nm j u)

/-- The value of the type of field `i`, over an element with value `z` and label `d`. -/
def scodB (J : Itp) (T : TyD) (ls : List Level) (Fs : Tele) (i : Nat) (ρ : Nat → D) (σ : Nat → Term) (z : D) (d : Lab) : D := fun t =>
  ∃ u, S.At ((T.over ls).subst σ) d u ∧ ∃ A, Fs[i]? = some A ∧
    let e := ret S J (litV S J v) v (Tele.instL (Fs.take i) ls) ρ σ (fldArgs T.name z u i)
    val S J (litV S J v) v (A.instL ls) e.1 e.2 t

open Classical in
/-- A type at levels that its projections do not fit has no projections. -/
noncomputable def TyD.kind (M : Nat) (T : TyD) (ls : List Level) : Kind :=
  if (T.level.inst ls).eval v = 0 then .prop else if T.fields.isSome ∧ Fits T.ph M ls then .struct else .data

open Classical in
theorem TyD.kind_equiv {T : TyD} {M : Nat} {ls ls' : List Level} (hq : LevelsEquiv ls ls') : T.kind v M ls = T.kind v M ls' := by
  unfold TyD.kind
  rw [Level.eval_inst, Level.eval_inst, funext fun i => LevelsEquiv.get hq i v]
  exact ite_congr rfl (fun _ => rfl) fun _ => ite_congr (propext (and_congr_right fun _ => ⟨fun h => h.equiv hq, fun h => h.equiv hq.symm⟩)) (fun _ => rfl) fun _ => rfl

noncomputable def TyD.code (J : Itp) (T : TyD) (ls : List Level) : Bdy := fun ρ σ =>
  indC (T.kind v E₀.M ls) T.name (S.Arg T.name ls ((vars T.tele.length 0).map (·.subst σ))) (S.θ ((T.level.inst ls).eval v)) fun i z d t =>
    ∃ Fs, T.fields = some Fs ∧ scodB S v J T ls Fs i ρ σ z d t

noncomputable def TyD.raw (J : Itp) (T : TyD) (ls : List Level) : D :=
  Lams S J (litV S J v) v (Tele.instL T.tele ls) (T.code S v J ls) (fun _ => bot) .var
end

def Sig.addProjs (E : Sig) (ps : List Projection) : Sig := { E with projections := E.projections ++ ps }

/-- The signature `E`, which has the type `T`, with the first `i` projections. -/
abbrev TyD.stage (T : TyD) (E : Sig) (i : Nat) : Sig := E.addProjs (T.projs.take i)

/-- `T` is a constant of `E` with typed parameters and indices, within its height, and typed fields within the height of the projections. -/
structure TyOK (E : Sig) (T : TyD) : Prop where
  mem : T.const ∈ E.consts
  tel : IsTel (E.at (E.H.c T.name)) T.univs [] T.tele
  lvl : T.level.Scoped T.univs
  wl : Within T.level (E.H.c T.name)
  le : E.H.c T.name ≤ T.ph
  hp : ∀ p ∈ T.projs, ∀ k, E.H.p p k ↔ k = T.ph
  idx : T.fields.isSome → T.indices = []
  fields : ∀ Fs, T.fields = some Fs → IsTel (E.at T.ph) T.univs T.params.reverse Fs
  field : ∀ Fs (i : Nat) (A : Term), T.fields = some Fs → Fs[i]? = some A →
    ∃ a, J (E.at T.ph) T.univs ((Fs.take i).reverse ++ T.params.reverse) A A (.sort a) ∧ Within a T.ph ∧
      J ((T.stage E i).at T.ph) T.univs (T.over (Level.params T.univs) :: T.params.reverse) (A.subst (T.sub i)) (A.subst (T.sub i)) (.sort a) ∧ ∀ v, T.level.eval v = 0 → a.eval v = 0

theorem params_fit {k M u : Nat} (h : k ≤ M) : Fits k M (Level.params u) :=
  ⟨h, fun l hl b v hv => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl; have := hv i; simp only [Level.eval]; omega⟩

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat}

theorem scodB_cont {T : TyD} {ls : List Level} {Fs : Tele} {i : Nat} {d : Lab} {J : D → Itp} {ρ : D → Nat → D} {σ : Nat → Term} {z : D → D}
    (hJ : ∀ c ls, Cont fun X => J X c ls) (hρ : ∀ i, Cont fun X => ρ X i) (hz : Cont z) : Cont fun X => scodB S v (J X) T ls Fs i (ρ X) σ (z X) d := by
  refine cont_exists fun u => cont_and cont_const (cont_exists fun A => cont_and cont_const ?_)
  obtain ⟨h1, σ', h2⟩ := ret_cont (S := S) (v := v) (Δ := Tele.instL (Fs.take i) ls) (as := (List.range i).map fun j => .proj T.name j u) (J := J) (ρ := ρ) (σ := σ)
    (xs := fun X => (List.range i).map fun j => fldC j (z X)) (k := i) hJ hρ (fun X => by simp) fun j => by
      by_cases h : j < i
      · simp only [List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]; exact cont_fldC hz
      · simp only [List.getElem?_map, List.getElem?_eq_none (show (List.range i).length ≤ j by simpa using h), Option.map_none, Option.getD_none]; exact cont_const
  have h3 (X : D) := h2 X
  simp only [fldArgs, h3]
  exact contB_val hJ h1

theorem code_contB {T : TyD} {ls : List Level} : ContB fun J => T.code S v J ls := by
  intro J ρ σ hJ hρ X t
  cases t with
  | scod i bs d t =>
    have h1 : Cont fun X t => T.kind v E₀.M ls = .struct ∧ Coh (fin bs) ∧ ∃ Fs, T.fields = some Fs ∧ scodB S v (J X) T ls Fs i (ρ X) σ (fin bs) d t :=
      cont_and (p := fun _ => T.kind v E₀.M ls = .struct) cont_const (cont_and (p := fun _ => Coh (fin bs)) cont_const
        (cont_exists fun Fs => cont_and (p := fun _ => T.fields = some Fs) cont_const (scodB_cont hJ hρ cont_const)))
    exact h1 X t
  | _ => exact ⟨fun h => ⟨[], nofun, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem raw_contI {T : TyD} {ls : List Level} : ContI fun J => T.raw S v J ls := code_contB.lams.itp

/-- The fields before `i` decide the type of field `i`. -/
theorem scodB_loc {J : Itp} {T : TyD} {ls : List Level} {Fs : Tele} {i : Nat} {ρ : Nat → D} {σ : Nat → Term} {X Y : D} {d : Lab}
    (h : ∀ j, j < i → fldC j X = fldC j Y) : scodB S v J T ls Fs i ρ σ X d = scodB S v J T ls Fs i ρ σ Y d := by
  have : ∀ u, fldArgs T.name X u i = fldArgs T.name Y u i := fun u => by
    unfold fldArgs; congr 1; exact List.map_congr_left fun j hj => h j (List.mem_range.1 hj)
  unfold scodB; simp only [this]
end

/-! ### The types of the projections -/

theorem inst_params {l : Level} {u : Nat} : l.inst (Level.params u) = l := by
  induction l with
  | param i =>
    simp only [Level.inst, Level.params, List.getElem?_map]
    by_cases h : i < u
    · rw [List.getElem?_range h]; rfl
    · rw [List.getElem?_eq_none (by simpa using h)]; rfl
  | _ => simp_all [Level.inst]

theorem instL_params {t : Term} {u : Nat} : t.instL (Level.params u) = t := by
  induction t with
  | sort => simp only [instL, inst_params]
  | const c ls => simp only [instL, inst_params, List.map_id']
  | _ => simp_all [instL]

theorem params_length {u : Nat} : (Level.params u).length = u := by simp [Level.params]

theorem vars_shift {n m : Nat} : (vars n m).map (·.shift 1 0) = vars n (m + 1) := by
  simp only [vars, List.map_map]; rfl

theorem shift_wk1 {t : Term} : t.shift 1 0 = t.subst fun i => .var (i + 1) := by rw [shift_eq_subst]; rfl
theorem vars_wk1 {n m : Nat} : (vars n m).map (·.subst fun i => .var (i + 1)) = vars n (m + 1) := by simp only [← shift_wk1, vars_shift]

theorem Sig.le_addProjs {E : Sig} {ps : List Projection} : E.Le (E.addProjs ps) := ⟨fun _ h => h, fun _ h => h, fun _ h => List.mem_append_left _ h, fun _ h => h, rfl, Nat.le_refl _⟩

theorem SigOK.addProjs {E : Sig} (hE : SigOK E) {ps : List Projection} (h : ∀ p ∈ ps, E.Has p.typeName ∧ ∃ M C, J (E.at M) p.univs [] p.type p.type C) : SigOK (E.addProjs ps) where
  closed := ⟨hE.closed.const, hE.closed.eqn, fun p hp => (List.mem_append.1 hp).elim (hE.closed.proj p) fun hp ls => (below_instL.2 ((h p hp).2.choose_spec.choose_spec.free hE.closed.at).1).closed, hE.closed.prf⟩
  lev := ⟨hE.lev.const, hE.lev.eqn, fun p hp => (List.mem_append.1 hp).elim (hE.lev.proj p) fun hp => (h p hp).2.choose_spec.choose_spec.levels.1⟩
  const := hE.const
  eqn := hE.eqn
  proj := fun p hp => (List.mem_append.1 hp).elim (hE.proj p) fun hp => ⟨(h p hp).1, ((h p hp).2.choose_spec.choose_spec.uses).1⟩

section
variable {E : Sig} {T : TyD} (hE : SigOK E) (hT : TyOK E T)
include hE hT

theorem TyOK.over_ty (hi : T.indices = []) : J (E.at (E.H.c T.name)) T.univs T.params.reverse (T.over (Level.params T.univs)) (T.over (Level.params T.univs)) (.sort T.level) := by
  have h1 : IsTel (E.at (E.H.c T.name)) T.univs [] T.params := (IsTel.append.1 hT.tel).1
  have h2 : J (E.at (E.H.c T.name)) T.univs T.params.reverse (.sort T.level) (.sort T.level) (.sort T.level.succ) := .sort hT.lvl hT.lvl .rfl hT.wl
  obtain ⟨_, h3⟩ := h1.pis (by simpa using h2)
  have h4 : T.const.type = pis T.params (.sort T.level) := by simp [TyD.const, TyD.tele, hi]
  have h5 := J.const (E := E.at (E.H.c T.name)) (Γ := []) (n := T.univs) hT.mem params_length Level.params_scoped Level.params_scoped .rfl (params_fit (Nat.le_refl _)) (by simp only [instL_params, h4]; exact h3)
  rw [instL_params, h4] at h5
  exact J.vars hE.closed.at h1 h5

variable {Fs : Tele} (hF : T.fields = some Fs)
include hF

theorem TyOK.ptel : IsTel (E.at T.ph) T.univs [] (T.params ++ [T.over (Level.params T.univs)]) :=
  IsTel.append.2 ⟨(IsTel.append.1 (hT.tel.mono (Sig.at_mono hT.le))).1, ⟨_, by simpa using (hT.over_ty hE (hT.idx (by simp [hF]))).mono (Sig.at_mono hT.le)⟩, trivial⟩

omit hE hT in
theorem projs_get {i : Nat} {A : Term} (h : Fs[i]? = some A) : T.projs[i]? = some (T.projAt i A) := by simp [TyD.projs, hF, h]

omit hE hT in
theorem projs_get' {i : Nat} {p : Projection} (h : T.projs[i]? = some p) : ∃ A, Fs[i]? = some A ∧ p = T.projAt i A := by
  simp only [TyD.projs, hF, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨A, h1, h2⟩ := h; exact ⟨A, h1, h2.symm⟩

theorem TyOK.proj_ty {E' : Sig} (hs : (E.at T.ph).Le E') {i : Nat} {A : Term} {l : Level} (hw : Within l E'.M)
    (h : J E' T.univs (T.over (Level.params T.univs) :: T.params.reverse) (A.subst (T.sub i)) (A.subst (T.sub i)) (.sort l)) :
    ∃ C, J E' T.univs [] (T.projAt i A).type (T.projAt i A).type C := by
  have h1 : J E' T.univs (T.over (Level.params T.univs) :: T.params.reverse) (.sort l) (.sort l) (.sort l.succ) := .sort h.levels.2.2 h.levels.2.2 .rfl hw
  exact ⟨_, lams_ty ((hT.ptel hE hF).mono hs) ⟨_, by simpa using h1⟩ (by simpa using h)⟩

theorem TyOK.stage_ok : ∀ i, SigOK (T.stage E i)
  | 0 => by simpa [TyD.stage, Sig.addProjs] using hE
  | i + 1 => by
    have ih := TyOK.stage_ok i
    cases h : T.projs[i]? with
    | none => 
      have h1 : T.projs.take (i + 1) = T.projs.take i := by rw [List.take_of_length_le (by have := List.getElem?_eq_none_iff.1 h; omega), List.take_of_length_le (List.getElem?_eq_none_iff.1 h)]
      unfold TyD.stage; rw [h1]; exact ih
    | some p =>
      obtain ⟨A, h1, rfl⟩ := projs_get' hF h
      have h2 : T.stage E (i + 1) = (T.stage E i).addProjs [T.projAt i A] := by simp [TyD.stage, Sig.addProjs, List.take_add_one, h]
      rw [h2]
      obtain ⟨l, _, hw, h3, _⟩ := hT.field _ i A hF h1
      refine ih.addProjs fun p hp => ?_
      cases List.mem_singleton.1 hp
      exact ⟨⟨_, hT.mem, rfl⟩, T.ph, hT.proj_ty hE hF (Sig.le_addProjs.at (Nat.le_refl _)) hw h3⟩

/-- The type of a projection of a variable is the type of the field over the earlier projections. -/
theorem TyOK.proj_over {E' : Sig} (hE' : SigOK E') {i : Nat} {A : Term} (hs : ((T.stage E i).at T.ph).Le E') {l : Level} (hw : Within l E'.M)
    (h1 : J ((T.stage E i).at T.ph) T.univs (T.over (Level.params T.univs) :: T.params.reverse) (A.subst (T.sub i)) (A.subst (T.sub i)) (.sort l)) :
    J E' T.univs (T.over (Level.params T.univs) :: T.params.reverse) (Projection.over (T.projAt i A) (Level.params T.univs) (vars T.params.length 0)) (A.subst (T.sub i)) (.sort l) := by
  have h0 : (E.at T.ph).Le E' := ⟨fun c h => hs.consts c h, fun q h => hs.eqns q h, fun p h => hs.projections p (List.mem_append_left _ h), hs.prf, hs.ht, hs.bud⟩
  have h1 := h1.mono hs
  have hsl : J E' T.univs (T.over (Level.params T.univs) :: T.params.reverse) (.sort l) (.sort l) (.sort l.succ) := .sort h1.levels.2.2 h1.levels.2.2 .rfl hw
  have h2 := J.beta_vars hE'.closed (b := A.subst (T.sub i)) (C := .sort l) ((hT.ptel hE hF).mono h0) (by simpa using hsl) (by simpa using h1)
  have h3 : Projection.over (T.projAt i A) (Level.params T.univs) (vars T.params.length 0) =
      apps (lams (T.params ++ [T.over (Level.params T.univs)]) (A.subst (T.sub i))) (vars (T.params ++ [T.over (Level.params T.univs)]).length 0) := by
    simp only [Projection.over, Projection.at, instL_params, vars_shift, List.length_append, List.length_singleton, vars_succ]; rfl
  rwa [← h3, show (T.params ++ [T.over (Level.params T.univs)]).reverse = T.over (Level.params T.univs) :: T.params.reverse by simp] at h2

/-- The projection of a variable, at the type of the field over the earlier projections. -/
theorem TyOK.proj_var {E' : Sig} (hE' : SigOK E') {i : Nat} {A : Term} (hs : ((T.stage E i).at T.ph).Le E') (hp : T.projAt i A ∈ E'.projections) (hA : Fs[i]? = some A) :
    J E' T.univs (T.over (Level.params T.univs) :: T.params.reverse) (.proj T.name i (.var 0)) (.proj T.name i (.var 0)) (A.subst (T.sub i)) := by
  have h0 : (E.at T.ph).Le E' := ⟨fun c h => hs.consts c h, fun q h => hs.eqns q h, fun p h => hs.projections p (List.mem_append_left _ h), hs.prf, hs.ht, hs.bud⟩
  obtain ⟨l, _, hw, h1, _⟩ := hT.field _ i A hF hA
  have hw := hw.mono hs.bud
  have h2 := hT.proj_over hE hF hE' hs hw h1
  have ho := ((hT.over_ty hE (hT.idx (by simp [hF]))).mono (Sig.at_mono hT.le)).mono h0
  have hsl : J E' T.univs (T.over (Level.params T.univs) :: T.params.reverse) (.sort l) (.sort l) (.sort l.succ) := .sort h1.levels.2.2 h1.levels.2.2 .rfl hw
  have h4 := h2.trans (.symm hsl h2)
  have hw : (T.over (Level.params T.univs)).shift 1 0 = apps (.const T.name (Level.params T.univs)) (vars T.params.length 1) := by
    simp only [TyD.over, shift_apps, vars_shift]; rfl
  have h5 := ho.weaken hE'.closed (B := T.over (Level.params T.univs))
  have h6 : J E' T.univs (T.over (Level.params T.univs) :: T.params.reverse) (.var 0) (.var 0) ((T.over (Level.params T.univs)).shift 1 0) := .var (i := 0) (A := T.over (Level.params T.univs)) rfl h5
  have hr : Ren (T.over (Level.params T.univs) :: T.params.reverse) T.params.reverse fun i => .var (i + 1) := fun j B hB => ⟨j + 1, B, rfl, hB, by
    rw [← shift_wk1, shift_shift (Nat.le_refl _) (Nat.zero_le _)]⟩
  have h7 := h4.ren hE'.closed hr.up
  rw [over_up hE'.closed hp, ← shift_wk1, hw, vars_wk1] at h7
  rw [hw] at h5 h6
  have h8 := J.proj hp params_length ⟨T.ph, hs.ht ▸ (hT.hp _ (List.mem_of_getElem? (projs_get hF hA)) _).2 rfl, params_fit hs.bud⟩ h5 h6 h7
  refine .conv h8 (l := l) ?_
  have h9 : Projection.at (T.projAt i A) (Level.params T.univs) (vars T.params.length 1) (.var 0) = Projection.over (T.projAt i A) (Level.params T.univs) (vars T.params.length 0) := by
    simp only [Projection.over, vars_shift]
  show J _ _ _ (Projection.at (T.projAt i A) (Level.params T.univs) (vars T.params.length 1) (.var 0)) _ _
  rw [h9]; exact h2
end
end Inj
