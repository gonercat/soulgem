module

public import Soulgem.Rules.Truth.RecSem

/-! The meaning of a block depends only on the constants, levels and variables in scope. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u
variable {M : Model.{u}}

/-- Two interpretations agree on what is in scope. -/
structure Agr (C : Name → Nat → Prop) (n k : Nat) (I I' : Itp M) (v v' : Nat → Nat) (ρ ρ' : Nat → M.V) : Prop where
  con : AgreeOn C I I'
  lev : ∀ i, i < n → v i = v' i
  var : ∀ i, i < k → ρ i = ρ' i

section
variable {C C' : Name → Nat → Prop} {n k : Nat} {I I' : Itp M} {v v' : Nat → Nat} {ρ ρ' : Nat → M.V}

theorem Agr.symm (a : Agr C n k I I' v v' ρ ρ') : Agr C n k I' I v' v ρ' ρ :=
  ⟨fun c m h => (a.con c m h).symm, fun i h => (a.lev i h).symm, fun i h => (a.var i h).symm⟩

theorem Agr.cons (a : Agr C n k I I' v v' ρ ρ') {x : M.V} : Agr C n (k + 1) I I' v v' (cons x ρ) (cons x ρ') :=
  ⟨a.con, a.lev, fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact a.var i (Nat.lt_of_succ_lt_succ hi)⟩

theorem Agr.ext (a : Agr C n k I I' v v' ρ ρ') {xs : List M.V} {l : Nat} (hl : xs.length = l) :
    Agr C n (k + l) I I' v v' (ext ρ xs) (ext ρ' xs) := by
  subst hl
  induction xs generalizing k ρ ρ' with
  | nil => exact a
  | cons x xs ih =>
    have := ih (a.cons (x := x))
    rwa [Nat.add_assoc, Nat.add_comm 1] at this

theorem Agr.val (a : Agr C n k I I' v v' ρ ρ') {t : Term} (h : Loc.{u} C n k t) : val I v t ρ = val I' v' t ρ' :=
  val_loc a.con a.lev h a.var

theorem Agr.telSat (a : Agr C n k I I' v v' ρ ρ') {Δ : Tele} (h : LocTele.{u} C n k Δ) {xs : List M.V} :
    TelSat I v ρ Δ xs ↔ TelSat I' v' ρ' Δ xs := by
  induction Δ generalizing k ρ ρ' xs with
  | nil => exact .rfl
  | cons A Δ ih =>
    refine exists_congr fun x => exists_congr fun ys => and_congr_right fun _ => ?_
    rw [a.val h.1]
    exact and_congr_right fun _ => ih a.cons h.2

theorem Agr.lamT (a : Agr C n k I I' v v' ρ ρ') {Δ : Tele} (h : LocTele.{u} C n k Δ) {g g' : List M.V → M.V}
    (hg : ∀ xs, TelSat I v ρ Δ xs → g xs = g' xs) : lamT I v ρ Δ g = lamT I' v' ρ' Δ g' := by
  induction Δ generalizing k ρ ρ' g g' with
  | nil => exact hg [] rfl
  | cons A Δ ih =>
    exact Lam_congr (a.val h.1) fun x hx => ih a.cons h.2 fun ys hy => hg _ ⟨x, ys, rfl, hx, hy⟩

theorem Agr.vals (a : Agr C n k I I' v v' ρ ρ') {is : List Term} (h : ∀ i ∈ is, Loc.{u} C n k i) :
    is.map (OwnTheory.val I v · ρ) = is.map (OwnTheory.val I' v' · ρ') :=
  List.map_congr_left fun i hi => a.val (h i hi)
end

section
variable {C C' : Name → Nat → Prop} {B : Block} (hL : BlockLoc.{u} C C' B) {I I' : Itp M} {v v' : Nat → Nat}
  {ρ ρ' : Nat → M.V} (a : Agr C B.univs B.params.length I I' v v' ρ ρ')
include hL a

theorem level_congr : B.level.eval v = B.level.eval v' := Level.eval_congr hL.level a.lev

theorem famLam_congr {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {g : List M.V → M.V} :
    lamT I v ρ f.indices g = lamT I' v' ρ' f.indices g :=
  a.lamT (hL.indices f (List.mem_of_getElem? hf)) fun _ _ => rfl

theorem famVals_congr {P : Fam M} : famVals I v B ρ P = famVals I' v' B ρ' P := by
  refine List.ext_getElem? fun j => ?_
  simp only [famVals, List.getElem?_mapIdx]
  cases hf : B.fams[j]? with
  | none => rfl
  | some f => exact congrArg some (famLam_congr hL a hf)

theorem fields_congr {f : Family} (hf : f ∈ B.fams) {c : Ctor} (hc : c ∈ f.ctors) {P : Fam M} {fs : List M.V} :
    FieldsSat I v ρ (famVals I v B ρ P) c c.fields.length fs ↔ FieldsSat I' v' ρ' (famVals I' v' B ρ' P) c c.fields.length fs := by
  rw [← famVals_congr hL a]
  refine (a.ext (xs := famVals I v B ρ P) (l := B.fams.length) (by simp only [famVals, List.length_mapIdx])).telSat ?_
  rw [List.take_length]
  refine locTele_iff.2 fun p A hA => ?_
  obtain ⟨x, hx, rfl⟩ := by simpa only [List.getElem?_map, Option.map_eq_some_iff] using hA
  exact hL.field f hf c hc p x hx

theorem rule_congr {P : Fam M} {j k f c fs xs t} (hr : Rule I v B ρ P j k f c fs xs t) : Rule I' v' B ρ' P j k f c fs xs t := by
  have hf := List.mem_of_getElem? hr.1
  have hc := List.mem_of_getElem? hr.2
  have h3 := (fields_congr hL a hf hc).1 hr.3
  have hl : fs.length = c.fields.length := ((fieldsSat_iff (Nat.le_refl _)).1 h3).1
  refine ⟨hr.1, hr.2, h3, hr.4.trans ((a.ext hl).vals (hL.idx f hf c hc)), hr.5.trans ?_⟩
  simp only [ctorVal, level_congr hL a]

theorem ind_congr : Ind I v B ρ = Ind I' v' B ρ' := by
  have key {I I' : Itp M} {v v' : Nat → Nat} {ρ ρ' : Nat → M.V} (a : Agr C B.univs B.params.length I I' v v' ρ ρ')
      {j xs t} (h : Ind I v B ρ j xs t) : Ind I' v' B ρ' j xs t := by
    intro P hG hP
    refine h P (fun j f hf xs hx => ?_) fun j k f c fs xs t hr => hP _ _ _ _ _ _ _ (rule_congr hL a hr)
    rw [level_congr hL a]
    exact hG j f hf xs ((a.telSat (hL.indices f (List.mem_of_getElem? hf))).1 hx)
  exact funext fun j => funext fun xs => funext fun t => propext ⟨key a, key a.symm⟩

theorem famVal_congr {j : Nat} {f : Family} (hf : B.fams[j]? = some f) : famVal I v B ρ j f = famVal I' v' B ρ' j f := by
  rw [famVal, ind_congr hL a]; exact famLam_congr hL a hf

theorem recFn_congr {ms : List M.V} : recFn I v B ρ ms = recFn I' v' B ρ' ms := by
  have key {I I' : Itp M} {v v' : Nat → Nat} {ρ ρ' : Nat → M.V} (a : Agr C B.univs B.params.length I I' v v' ρ ρ')
      {j xs t r} (h : RecG I v B ρ ms j xs t r) : RecG I' v' B ρ' ms j xs t r := by
    induction h with
    | @mk j k f c fs xs t m h hr hm _ ih =>
      have hf := List.mem_of_getElem? hr.1
      have hc := List.mem_of_getElem? hr.2
      have hl := rule_length hr
      have hrec {p : Nat} {b : Field} {γ : Tele} {j' : Nat} {is : List Term} (hb : c.fields[p]? = some b)
          (he : b.recur = some (γ, j', is)) : Agr C B.univs (B.params.length + p) I I' v v' (ext ρ (fs.take p)) (ext ρ' (fs.take p)) ∧
          LocTele.{u} C B.univs (B.params.length + p) γ ∧ ∀ i ∈ is, Loc.{u} C B.univs (B.params.length + p + γ.length) i := by
        have hp := (List.getElem?_eq_some_iff.1 hb).1
        exact ⟨a.ext (by rw [List.length_take]; omega), (hL.recur f hf c hc p b hb γ j' is he).2⟩
      have e : ihVals I v ρ c fs h = ihVals I' v' ρ' c fs h := by
        refine List.map_congr_left fun r hrm => ?_
        obtain ⟨p, γ, j', is⟩ := r
        obtain ⟨b, hb, he⟩ := mem_recs.1 hrm
        exact (hrec hb he).1.lamT (hrec hb he).2.1 fun _ _ => rfl
      have hr' := rule_congr hL a hr
      rw [ind_congr hL a] at hr'
      rw [e]
      refine .mk h hr' hm fun p b γ j' is x hb he hx ys hy => ?_
      obtain ⟨a', h1, h2⟩ := hrec hb he
      have hy := (a'.telSat h1).2 hy
      rw [← (a'.ext hy.length).vals h2]
      exact ih p b γ j' is x hb he hx ys hy
  funext j xs t
  exact congrArg Classical.epsilon (funext fun r => propext ⟨key a, key a.symm⟩)

variable {C₂ : Name → Nat → Prop} (h2 : ∀ c m, C' c m → C₂ c m) (hcn : CtorNames C₂ B)
include h2 hcn

omit hL a h2 hcn in
theorem recIdx_loc (hL : BlockLoc.{u} C C' B) (h2 : ∀ c m, C' c m → C₂ c m) {f : Family} (hf : f ∈ B.fams) :
    LocTele.{u} C₂ B.recUnivs (B.recPrefix.length) (recIdx B f) := by
  rw [recPrefix_length, recIdx, locTele_append]
  refine ⟨(locTele_shift (Nat.zero_le _)).2 (locTele_up (fun c m h => h2 c m (hL.sub c m h)) univs_le (hL.indices f hf)), ?_, trivial⟩
  rw [shift_length]
  refine loc_apps.2 ⟨?_, loc_vars (by omega)⟩
  rw [Nat.add_assoc, loc_shift0]
  exact loc_up h2 univs_le (at_loc hL hf)

omit a in
theorem recVal_congr (a : Agr C₂ B.recUnivs 0 I I' v v' ρ ρ') {j : Nat} {f : Family} (hf : B.fams[j]? = some f) :
    recVal I v B ρ j f = recVal I' v' B ρ' j f := by
  have hP := recPrefix_loc hL h2 hcn
  rw [Block.recPrefix, locTele_append, locTele_append] at hP
  have hl := recPrefix_length (B := B)
  have hI := recIdx_loc hL h2 (List.mem_of_getElem? hf)
  rw [hl] at hI
  simp only [Nat.zero_add] at hP
  refine a.lamT hP.1.1 fun ps h1 => ?_
  have a1 := a.ext h1.length
  rw [Nat.zero_add] at a1
  refine a1.lamT hP.1.2 fun Cs h3 => ?_
  have a2 := a1.ext h3.length
  rw [← List.length_append] at a2
  refine a2.lamT hP.2 fun ms h4 => ?_
  have a3 := a2.ext h4.length
  rw [List.length_append, motives_length, Nat.add_assoc] at a3
  refine a3.lamT hI fun zs _ => ?_
  have a0 : Agr C B.univs B.params.length I I' v v' (ext ρ ps) (ext ρ' ps) :=
    ⟨fun c m h => a.con c m (h2 c m (hL.sub c m h)), fun i hi => a.lev i (Nat.lt_of_lt_of_le hi univs_le), a1.var⟩
  rw [recBody, recBody, recFn_congr hL a0]
end

/-! ### New constants -/

structure Entry (M : Model.{u}) where
  name : Name
  univs : Nat
  value : (Nat → Nat) → M.V

noncomputable def extend (I : Itp M) (es : List (Entry M)) : Itp M := fun c us =>
  match es.find? (·.name == c) with
  | some e => if us.length = e.univs then e.value fun i => us[i]?.getD 0 else empty
  | none => I c us

section
variable {I : Itp M} {es : List (Entry M)}

theorem extend_other {c : Name} (h : ∀ e ∈ es, e.name ≠ c) : extend I es c = I c := by
  funext us
  rw [extend, List.find?_eq_none.2 fun e he => by simpa using h e he]

theorem extend_get (hn : (es.map (·.name)).Nodup) {e : Entry M} (he : e ∈ es) (us : List Nat) :
    extend I es e.name us = if us.length = e.univs then e.value fun i => us[i]?.getD 0 else empty := by
  have : es.find? (·.name == e.name) = some e := by
    induction es with
    | nil => cases he
    | cons e' es ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      rw [List.find?_cons]
      cases he with
      | head => simp
      | tail _ he =>
        have : (e'.name == e.name) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun h => hn.1 (h ▸ List.mem_map_of_mem he)
        rw [this]; exact ih hn.2 he
  rw [extend, this]

theorem params_val {n : Nat} (v : Nat → Nat) : ((Level.params n).map (·.eval v)).length = n ∧
    ∀ i, i < n → ((Level.params n).map (·.eval v))[i]?.getD 0 = v i := by
  refine ⟨by simp [Level.params], fun i hi => ?_⟩
  simp [Level.params, hi, Level.eval]
end

end OwnTheory
