module

public import Soulgem.Rules.Typ

/-! Values of type constructors: the types of the fields over the projections of an element. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

section
variable {E₀ E E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat}

theorem CtxOK.mono {E E' : Sig} (hE : E.Le E') : ∀ {Γ : Ctx}, CtxOK E n Γ → CtxOK E' n Γ
  | [], _ => trivial
  | _ :: _, ⟨⟨l, h⟩, h'⟩ => ⟨⟨l, h.mono hE⟩, h'.mono hE⟩

theorem Good2.of {Δ : Tele} : ∀ {σ σ' : Nat → Term} {as bs : List Term}, as.length = Δ.length → bs.length = Δ.length →
    (∀ (j : Nat) (A a b : Term), Δ[j]? = some A → as[j]? = some a → bs[j]? = some b → S.Eq a b (A.subst (pushes σ (as.take j)))) → Good2 S Δ σ σ' as bs := by
  induction Δ with
  | nil => intro σ σ' as bs h h' _; cases as <;> cases bs <;> first | trivial | cases h | cases h'
  | cons A Δ ih =>
    intro σ σ' as bs h h' h1
    cases as with
    | nil => cases h
    | cons a as =>
    cases bs with
    | nil => cases h'
    | cons b bs => exact ⟨h1 0 A a b rfl rfl rfl, ih (Nat.succ.inj h) (Nat.succ.inj h') fun j B c d hB hc hd => h1 (j + 1) B c d hB (by simpa using hc) (by simpa using hd)⟩

/-- The projections of `u` before the field `i`. -/
def prjs (nm : Name) (u : Term) (i : Nat) : List Term := (List.range i).map fun j => .proj nm j u
def flds' (z : D) (i : Nat) : List D := (List.range i).map fun j => fldC j z

theorem prjs_take {nm : Name} {u : Term} {i j : Nat} (h : j ≤ i) : (prjs nm u i).take j = prjs nm u j := by
  simp only [prjs, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem sub_push {T : TyD} {A u : Term} {i : Nat} {σ : Nat → Term} : (A.subst (T.sub i)).subst (push u σ) = A.subst (pushes σ (prjs T.name u i)) := by
  rw [subst_subst]; refine subst_congr fun k => ?_
  rw [pushes_get, prjs, List.length_map, List.length_range, ← List.map_reverse, List.getElem?_map]
  by_cases h : k < i
  · rw [List.getElem?_reverse (by simpa using h), List.length_range, List.getElem?_range (by omega)]
    simp only [TyD.sub, h, ite_true]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [TyD.sub, h, ite_false]; rfl

theorem sub_instL {T : TyD} {A : Term} {i : Nat} {ls : List Level} : (A.subst (T.sub i)).instL ls = (A.instL ls).subst (T.sub i) := by
  rw [instL_subst]; refine subst_congr fun k => ?_
  simp only [TyD.sub]; split <;> rfl

theorem over_instL {T : TyD} {ls : List Level} (hl : ls.length = T.univs) : (T.over (Level.params T.univs)).instL ls = T.over ls := by
  have h1 : (Level.params T.univs).map (·.inst ls) = ls := by
    refine List.ext_getElem? fun i => ?_
    simp only [Level.params, List.getElem?_map]
    by_cases h : i < T.univs
    · rw [List.getElem?_range h, List.getElem?_eq_getElem (hl ▸ h)]; simp [Level.inst, List.getElem?_eq_getElem (hl ▸ h : i < ls.length)]
    · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by omega)]; rfl
  have h2 {n m : Nat} : (vars n m).map (·.instL ls) = vars n m := by simp only [vars, List.map_map]; rfl
  simp only [TyD.over, instL_apps, instL, h1, h2]

/-- The setting: `E` has the type, `E₁` its projections too, and `S` is closed under equality in `E₁`. -/
structure TyS (E E₁ : Sig) (S : Sys E₀ n) (T : TyD) : Prop where
  sig : SigOK E
  sig₁ : SigOK E₁
  le : E.Le E₁
  ty : TyOK E T
  projs : ∀ p ∈ T.projs, p ∈ E₁.projections
  projs₀ : ∀ p ∈ T.projs, p ∈ E₀.projections
  cl : Closed E₁ S
  bud : E.M = E₀.M

theorem TyS.cl' {T : TyD} (h : TyS E E₁ S T) : Closed E S := h.cl.mono h.le

variable {T : TyD} (hT : TyS E E₁ S T) {ls ls' : List Level} (hl : LvOK E n T.const ls) (hl' : LvOK E n T.const ls') (hq : LevelsEquiv ls ls')
include hT hl hl' hq

theorem TyS.tele : TelEq E n [] (Tele.instL T.tele ls) (Tele.instL T.tele ls') ∧ LvCtx E n ((Tele.instL T.tele ls).reverse ++ []) (T.tele.reverse ++ []) ls ls' :=
  hT.ty.tel.instL hT.sig.closed hT.sig.lev hl.1 hl.2 hl'.2 hq hl.3 .nil

variable {Fs : Tele} (hF : T.fields = some Fs)
include hF

theorem TyS.ptele : TelEq E n [] (Tele.instL T.params ls) (Tele.instL T.params ls') ∧ LvCtx E n (Tele.instL T.params ls).reverse T.params.reverse ls ls' := by
  have := hT.tele hl hl' hq
  simpa [TyD.tele, hT.ty.idx (by simp [hF])] using this

theorem TyS.over_eq : J E n (Tele.instL T.params ls).reverse (T.over ls) (T.over ls') (.sort (T.level.inst ls)) := by
  have h1 := (hT.ptele hl hl' hq hF).2
  have := (hT.ty.over_ty hT.sig (hT.ty.idx (by simp [hF]))).instL hT.sig.closed hT.sig.lev hl.1 hl.2 hl'.2 hq hl.3 h1.ctx h1.var
  rwa [over_instL hl.1, over_instL hl'.1] at this

variable (hf : Fits T.ph E.M ls)
include hf

/-- Projections of equal elements are equal arguments for the fields. -/
theorem TyS.good {σ σ' : Nat → Term} (hσ : SubE S (Tele.instL T.params ls).reverse σ σ') {u u' : Term} (hu : S.Eq u u' ((T.over ls).subst σ)) {i : Nat} (hi : i ≤ Fs.length) :
    Good2 S (Tele.instL (Fs.take i) ls) σ σ' (prjs T.name u i) (prjs T.name u' i) := by
  refine .of (by simp [prjs, hi]) (by simp [prjs, hi]) fun j A a b hA ha hb => ?_
  have hj : j < i := by have := (List.getElem?_eq_some_iff.1 hA).1; simp at this; omega
  simp only [prjs, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at ha hb
  subst ha hb
  obtain ⟨B, hB, rfl⟩ : ∃ B, Fs[j]? = some B ∧ B.instL ls = A := by simpa [Tele.instL, List.getElem?_take_of_lt hj] using hA
  have h0 := (hT.ptele hl hl' hq hF).2
  have hp := projs_get hF hB
  have h1 := hT.ty.proj_var hT.sig hF (E' := E₁.at T.ph) hT.sig₁.at ⟨hT.le.consts, hT.le.eqns, fun p hp => (List.mem_append.1 hp).elim (hT.le.projections p) fun hp => hT.projs p (List.mem_of_mem_take hp), hT.le.prf, hT.le.ht, Nat.le_refl _⟩
    (hT.projs _ (List.mem_of_getElem? hp)) hB
  have h2 := h0.up hT.sig.closed hT.sig.lev hl.1 hl.2 hl'.2 hq hl.3 (hT.ty.over_ty hT.sig (hT.ty.idx (by simp [hF])))
  have h3 := h1.instL hT.sig₁.closed hT.sig₁.lev hl.1 hl.2 hl.2 .rfl (hf.mono hT.le.bud) (CtxOK.mono hT.le h2.ctx) fun i A hA => ⟨(h2.var i A hA).1.mono hT.le, (h2.var i A hA).1.mono hT.le⟩
  rw [sub_instL, over_instL hl.1] at h3
  have ho := (hT.over_eq hl hl' hq hF).mono hT.le
  have h4 := hT.cl.sub h3 (hσ.snoc (S.trans hu (S.symm hu)) (S.conv (S.trans (S.symm hu) hu) (hT.cl.sub ((hT.over_eq hl hl .rfl hF).mono hT.le) hσ)) hu)
  rw [sub_push] at h4
  rw [prjs_take (Nat.le_of_lt hj)]
  exact h4

variable {K : Itp} (hI : IOK E S K (litV S K v) v) {ρ : Nat → D} {σ σ' : Nat → Term} (hρ : EnvOK S K (litV S K v) v (Tele.instL T.params ls).reverse ρ σ σ')
include hI hρ

/-- The earlier fields of an element, as values of the variables of a field type. -/
theorem TyS.ret_ok {u u' : Term} (hu : S.Eq u u' ((T.over ls).subst σ)) {i : Nat} (hi : i ≤ Fs.length) {z : D} (hz : Coh z) :
    let e := ret S K (litV S K v) v (Tele.instL (Fs.take i) ls) ρ σ (fldArgs T.name z u i)
    let e' := ret S K (litV S K v) v (Tele.instL (Fs.take i) ls') ρ σ' (fldArgs T.name z u' i)
    e.1 = e'.1 ∧ EnvOK S K (litV S K v) v ((Tele.instL (Fs.take i) ls).reverse ++ (Tele.instL T.params ls).reverse) e.1 e.2 e'.2 := by
  have h1 := ((IsTel.append.1 (by rw [List.take_append_drop]; exact hT.ty.fields Fs hF : IsTel (E.at T.ph) T.univs T.params.reverse (Fs.take i ++ Fs.drop i))).1).instL hT.sig.closed hT.sig.lev hl.1 hl.2 hl'.2 hq hf
    (hT.ptele hl hl' hq hF).2
  refine ret_ok2 (xs := flds' z i) hT.cl' hI hT.sig.closed h1.1 hρ (by simp [flds', hi]) (fun x hx => ?_) (hT.good hl hl' hq hF hf hρ.1 hu hi)
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx; exact coh_fldC hz

omit hI hρ in
theorem TyS.fld_ty {i : Nat} {A : Term} (hA : Fs[i]? = some A) :
    ∃ l, J E n ((Tele.instL (Fs.take i) ls).reverse ++ (Tele.instL T.params ls).reverse) (A.instL ls) (A.instL ls') (.sort l) ∧ ((T.level.inst ls).eval v = 0 → l.eval v = 0) := by
  obtain ⟨a, h1, _, _, h2⟩ := hT.ty.field Fs i A hF hA
  have h3 := ((IsTel.append.1 (by rw [List.take_append_drop]; exact hT.ty.fields Fs hF : IsTel (E.at T.ph) T.univs T.params.reverse (Fs.take i ++ Fs.drop i))).1).instL hT.sig.closed hT.sig.lev hl.1 hl.2 hl'.2 hq hf
    (hT.ptele hl hl' hq hF).2
  exact ⟨_, h1.instL hT.sig.closed hT.sig.lev hl.1 hl.2 hl'.2 hq hf h3.2.ctx h3.2.var, fun h => by rw [Level.eval_inst]; exact h2 _ (by rw [← Level.eval_inst]; exact h)⟩

/-- The type of field `i` over one closing term. -/
theorem TyS.scodB_at {u : Term} (hu : S.Eq u u ((T.over ls).subst σ)) {i : Nat} {A : Term} (hA : Fs[i]? = some A) {z : D} (hz : Coh z) :
    scodB S v K T ls Fs i ρ σ z (S.cls ((T.over ls).subst σ) u) =
      let e := ret S K (litV S K v) v (Tele.instL (Fs.take i) ls) ρ σ (fldArgs T.name z u i)
      val S K (litV S K v) v (A.instL ls) e.1 e.2 := by
  have hi : i ≤ Fs.length := Nat.le_of_lt (List.getElem?_eq_some_iff.1 hA).1
  obtain ⟨l, h1, _⟩ := hT.fld_ty hl hl .rfl hF hf (v := v) hA
  refine Eq.trans (D.ext fun t => exists_congr fun u' => and_congr_right fun _ => ?_) (rep_eq (f := fun u =>
      let e := ret S K (litV S K v) v (Tele.instL (Fs.take i) ls) ρ σ (fldArgs T.name z u i)
      val S K (litV S K v) v (A.instL ls) e.1 e.2) ⟨hu, rfl⟩ fun u' _ hh => ?_)
  · exact ⟨fun ⟨B, hB, h⟩ => by cases hA.symm.trans hB; exact h, fun h => ⟨A, hA, h⟩⟩
  · have h2 := hT.ret_ok hl hl .rfl hF hf hI hρ.refl_left hh hi hz
    have h3 := (sound hT.cl' hI hT.sig.closed h1 h2.2).eq
    dsimp only at h2 h3 ⊢
    rw [h3, h2.1]

theorem TyS.scodB_eq {i : Nat} {z : D} (hz : Coh z) (d : Lab) : scodB S v K T ls Fs i ρ σ z d = scodB S v K T ls' Fs i ρ σ' z d := by
  refine D.ext fun t => exists_congr fun u => ?_
  have h1 := hT.cl'.sub (hT.over_eq hl hl' hq hF) hρ.1
  rw [← at_iff (A := T.over ls) h1]
  refine and_congr_right fun hu => exists_congr fun A => and_congr_right fun hA => ?_
  obtain ⟨l, h2, _⟩ := hT.fld_ty hl hl' hq hF hf (v := v) hA
  have h3 := hT.ret_ok hl hl' hq hF hf hI hρ hu.1 (Nat.le_of_lt (List.getElem?_eq_some_iff.1 hA).1) hz
  have h4 := (sound hT.cl' hI hT.sig.closed h2 h3.2).eq
  dsimp only at h3 h4 ⊢
  rw [h4, h3.1]

theorem TyS.scodB_coh {i : Nat} {z : D} (hz : Coh z) (d : Lab) : Coh (scodB S v K T ls Fs i ρ σ z d) := by
  by_cases hd : ∃ u, S.At ((T.over ls).subst σ) d u
  · obtain ⟨u, hu, rfl⟩ := hd
    cases hA : Fs[i]? with
    | none =>
      rintro t _ ⟨_, _, A, hB, _⟩
      rw [hA] at hB; cases hB
    | some A =>
      rw [hT.scodB_at hl hl .rfl hF hf hI hρ.refl_left hu hA hz]
      obtain ⟨l, h2, _⟩ := hT.fld_ty hl hl .rfl hF hf (v := v) hA
      exact (sound hT.cl' hI hT.sig.closed h2 (hT.ret_ok hl hl .rfl hF hf hI hρ.refl_left hu (Nat.le_of_lt (List.getElem?_eq_some_iff.1 hA).1) hz).2).coh
  · exact fun t _ ⟨u, hu, _⟩ => (hd ⟨u, hu⟩).elim
end
end Inj
