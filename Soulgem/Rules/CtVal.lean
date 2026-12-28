module

public import Soulgem.Rules.Mk

/-! The value of a constructor at typed arguments. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {I : Itp} {L : Literal → D}

/-- Values depend on the free variables only. -/
theorem val_below {t : Term} {k : Nat} (h : Below k t) {ρ ρ' : Nat → D} {σ σ' : Nat → Term} (h1 : ∀ i, i < k → ρ i = ρ' i) (h2 : ∀ i, i < k → σ i = σ' i) :
    val S I L v t ρ σ = val S I L v t ρ' σ' := by
  have e : t.subst (fun i => if i < k then .var i else .sort .zero) = t := h.id fun i hi => ite_eq_left hi
  rw [← e, val_subst, val_subst]
  congr 1 <;> funext i <;> split <;> first | rfl | (rename_i hi; first | exact h1 i hi | exact h2 i hi)

theorem IsTel.below (hE : ClosedEnv E) {Δ : Tele} {m : Nat} (h : IsTel E m [] Δ) {j : Nat} {A : Term} (hA : Δ[j]? = some A) : Below j A := by
  obtain ⟨_, h1⟩ := h.get hA
  have h2 := (h1.free hE).1
  have hj := (List.getElem?_eq_some_iff.1 hA).1
  simpa [Nat.min_eq_left (Nat.le_of_lt hj)] using h2

/-- Values of typed arguments for a closed telescope, from any environment. -/
theorem Args.good₀ (hS : Closed E S) (hI : IOK E S I L v) (hE : ClosedEnv E) {Γ : Ctx} {Δ : Tele} {τ : Nat → Term} {bs : List Term} (hΔ : IsTel E n [] Δ) (h : Args E n Γ τ Δ bs bs)
    {ρ : Nat → D} {σ : Nat → Term} (hρ : EnvOK S I L v Γ ρ σ σ) :
    let as := bs.map fun b => (val S I L v b ρ σ, b.subst σ)
    as.length = Δ.length ∧ (∀ a ∈ as, Coh a.1) ∧ Good S Δ .var as ∧
      ret S I L v Δ (fun _ => bot) .var as = (pushes (fun _ => bot) (bs.map fun b => val S I L v b ρ σ), pushes .var (bs.map (·.subst σ))) := by
  obtain ⟨h1, h2⟩ := h.vals hS hI hE hρ
  obtain ⟨h3, h4, _⟩ := h.good hS hI hE hρ
  have e : (bs.map fun b => (val S I L v b ρ σ, b.subst σ)) = (bs.map fun b => val S I L v b ρ σ).zip (bs.map (·.subst σ)) := (List.zip_map' ..).symm
  have sb {j : Nat} {A : Term} (hA : Δ[j]? = some A) : A.subst (pushes (fun i => (τ i).subst σ) ((bs.map (·.subst σ)).take j)) = A.subst (pushes .var ((bs.map (·.subst σ)).take j)) := by
    have hj := (List.getElem?_eq_some_iff.1 hA).1
    exact Below.congr (hΔ.below hE hA) fun i hi => pushes_base (by simp; omega)
  have vb {j : Nat} {A : Term} (hA : Δ[j]? = some A) : val S I L v A (pushes (fun i => val S I L v (τ i) ρ σ) ((bs.map fun b => val S I L v b ρ σ).take j)) (pushes (fun i => (τ i).subst σ) ((bs.map (·.subst σ)).take j)) =
      val S I L v A (pushes (fun _ => bot) ((bs.map fun b => val S I L v b ρ σ).take j)) (pushes .var ((bs.map (·.subst σ)).take j)) := by
    have hj := (List.getElem?_eq_some_iff.1 hA).1
    exact val_below (hΔ.below hE hA) (fun i hi => pushes_base (by simp; omega)) fun i hi => pushes_base (by simp; omega)
  refine ⟨h3, h4, ?_, ?_⟩
  · rw [e]
    refine Inj.Good.of (by simp [h1]) fun j A u hA hu => ?_
    obtain ⟨b, hb, rfl⟩ : ∃ b, bs[j]? = some b ∧ b.subst σ = u := by simpa using hu
    exact sb hA ▸ (h2 j A b hA hb).1
  · rw [e]
    refine Inj.ret_fix (by simp [h1]) (by simp [h1]) fun j A x u hA hx hu => ?_
    obtain ⟨b, hb, rfl⟩ : ∃ b, bs[j]? = some b ∧ b.subst σ = u := by simpa using hu
    obtain rfl : val S I L v b ρ σ = x := by simpa [hb] using hx
    rw [← sb hA, ← vb hA]; exact (h2 j A b hA hb).2.2

theorem Args.instL {m : Nat} (hE : SigOK E) {ls : List Level} (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n) {k : Nat} (hf : Fits k E.M ls) {Θ Γ : Ctx} (h0 : LvCtx E n Θ Γ ls ls) {Δ : Tele} :
    ∀ {σ : Nat → Term} {as as' : List Term}, Args (E.at k) m Γ σ Δ as as' → Args E n Θ (fun i => (σ i).instL ls) (Tele.instL Δ ls) (as.map (·.instL ls)) (as'.map (·.instL ls)) := by
  induction Δ with
  | nil => intro σ as as' h; cases as <;> cases as' <;> first | trivial | exact h.elim
  | cons B Δ ih =>
    intro σ as as' h
    cases as <;> cases as' <;> first | exact h.elim | skip
    have h1 := h.1.instL hE.closed hE.lev hl hs hs .rfl hf h0.ctx h0.var
    rw [instL_subst] at h1
    have h2 := ih h.2
    rw [show (fun i => (push _ σ i).instL ls) = push _ fun i => (σ i).instL ls from funext fun i => by cases i <;> rfl] at h2
    exact ⟨h1, h2⟩

theorem vars_map {α : Type} {f : Term → α} {k m : Nat} {σ : Nat → α} {as bs : List α} (hf : ∀ i, f (.var i) = pushes σ (as ++ bs) i) (h : as.length = k) (h' : bs.length = m) :
    (vars k m).map f = as := by
  subst h h'
  refine Eq.trans ?_ (range_pushes (σ := σ) (as := as))
  simp only [vars, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp, hf, pushes_append, pushes_add]
end

section
variable {E₀ E E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {C : CtD}

/-- The projections of a constructor are its fields, in typed equality. -/
def PrjEq (E₁ : Sig) (C : CtD) : Prop := ∀ Fs (j : Nat) (A : Term), C.T.fields = some Fs → Fs[j]? = some A →
  J (E₁.at (E₁.H.c C.name)) C.T.univs C.tele.reverse (.proj C.T.name j (apps (.const C.name (Level.params C.T.univs)) (vars C.tele.length 0))) (.var (Fs.length - 1 - j)) (A.shift (Fs.length - j) 0)

variable (hC : CtOK E C) (hT : TyS E E₁ S C.T) (hP : PrjEq E₁ C) (hm : (C.dc S v).const ∈ E₁.consts) {ls : List Level} (hl : LvOK E n C.const ls)
  {K : Itp} (hI : IOK E S K (litV S K v) v) (hV : TyVal S v K C.T)
include hC hl
omit hT in
theorem CtOK.tlv : LvOK E n C.T.const ls := ⟨hl.1, hl.2, hl.3.down hC.le⟩
omit hT in
theorem CtOK.tfit (h : C.T.fields.isSome) : Fits C.T.ph E.M ls := hC.ph h ▸ hl.3
include hT

theorem CtOK.lev : TelEq E n [] (Tele.instL C.tele ls) (Tele.instL C.tele ls) ∧ LvCtx E n (Tele.instL C.tele ls).reverse C.tele.reverse ls ls := by
  have := hC.tel.instL hT.sig.closed hT.sig.lev hl.1 hl.2 hl.2 .rfl hl.3 .nil
  simpa using this

theorem CtOK.args_lev : Args E n (Tele.instL C.tele ls).reverse .var (Tele.instL C.T.tele ls) (vars C.T.params.length C.fields.length ++ C.idx.map (·.instL ls)) (vars C.T.params.length C.fields.length ++ C.idx.map (·.instL ls)) := by
  have := hC.args.instL hT.sig hl.1 hl.2 hl.3 (hC.lev hT hl).2
  rwa [List.map_append, vars_instL] at this

theorem CtOK.res_ty : ∃ l, J E n (Tele.instL C.tele ls).reverse (C.res.instL ls) (C.res.instL ls) (.sort l) := by
  obtain ⟨l, h⟩ := hC.res
  have h0 := (hC.lev hT hl).2
  exact ⟨_, (by simpa using h : J (E.at (E.H.c C.name)) C.T.univs C.tele.reverse C.res C.res (.sort l)).instL hT.sig.closed hT.sig.lev hl.1 hl.2 hl.2 .rfl hl.3 h0.ctx h0.var⟩

omit hl in
theorem res_instL (hl : ls.length = C.T.univs) : C.res.instL ls = apps (.const C.T.name ls) (vars C.T.params.length C.fields.length ++ C.idx.map (·.instL ls)) := by
  have h1 : (Level.params C.T.univs).map (·.inst ls) = ls := by
    have := over_instL (T := C.T) hl
    have h2 := congrArg (Term.instL ls) (rfl : (Term.const C.T.name (Level.params C.T.univs)) = _)
    refine List.ext_getElem? fun i => ?_
    simp only [Level.params, List.getElem?_map]
    by_cases h : i < C.T.univs
    · rw [List.getElem?_range h, List.getElem?_eq_getElem (hl ▸ h)]; simp [Level.inst, List.getElem?_eq_getElem (hl ▸ h : i < ls.length)]
    · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by omega)]; rfl
  simp only [CtD.res, instL_apps, instL, h1, List.map_append, vars_instL]

include hm

theorem CtOK.con_ty : J E₁ n (Tele.instL C.tele ls).reverse (apps (.const C.name ls) (vars C.tele.length 0)) (apps (.const C.name ls) (vars C.tele.length 0)) (C.res.instL ls) := by
  obtain ⟨l, h1⟩ := hC.res_ty hT hl
  have h2 := (hC.lev hT hl).1.tel.mono hT.le
  have h1 := h1.mono hT.le
  have h3 : (C.dc S v).const.type.instL ls = pis (Tele.instL C.tele ls) (C.res.instL ls) := pis_instL
  obtain ⟨_, h4⟩ := h2.pis (by simpa using h1)
  have h5 := J.vars hT.sig₁.closed h2 (h3 ▸ J.const hm hl.1 hl.2 hl.2 .rfl (hl.le hT.le).3 (h3 ▸ h4))
  simp only [Tele.instL, List.length_map] at h5
  exact h5

include hP hI hV

/-- The value of a constructor is an element of its type. -/
theorem CtOK.body_ret {xs : List D} {us : List Term} (hx : xs.length = C.tele.length) (hu : us.length = C.tele.length)
    (hρ : EnvOK S K (litV S K v) v (Tele.instL C.tele ls).reverse (pushes (fun _ => bot) xs) (pushes .var us) (pushes .var us)) :
    R S.ops (val S K (litV S K v) v (C.res.instL ls) (pushes (fun _ => bot) xs) (pushes .var us)) (C.body S v ls (pushes (fun _ => bot) xs) (pushes .var us))
      (S.cls ((C.res.instL ls).subst (pushes .var us)) (apps (.const C.name ls) us)) = C.body S v ls (pushes (fun _ => bot) xs) (pushes .var us) := by
  have hd := hC.dcok hT.sig hT.cl' (v := v) (fun _ => True)
  have hcoh : Coh (C.body S v ls (pushes (fun _ => bot) xs) (pushes .var us)) := hd.coh K trivial ls hl _ _ (by rw [List.append_nil]; exact hρ)
  obtain ⟨h1, h2, h3, h4⟩ := (hC.args_lev hT hl).good₀ hT.cl' hI hT.sig.closed (hT.tele (hC.tlv hl) (hC.tlv hl) .rfl).1.tel hρ
  obtain ⟨h5, h6⟩ := hT.app_code (hC.tlv hl) hI hV h2 (by simpa using h1) h3
  rw [h4] at h5 h6
  have hs := hT.cl.sub (hC.con_ty hT hm hl) hρ.1
  rw [subst_apps, ← hu, vars_pushes] at hs
  have hr : val S K (litV S K v) v (C.res.instL ls) (pushes (fun _ => bot) xs) (pushes .var us) = C.T.code S v K ls _ _ :=
    (by rw [res_instL hC hT hl.1, val_apps]; rfl : _ = appD S (K C.T.name ls) _).trans h6
  rw [hr]
  by_cases h0 : (C.T.level.inst ls).eval v = 0
  · have : C.T.kind v E₀.M ls = .prop := by unfold TyD.kind; rw [ite_eq_left h0]
    simp only [CtD.body, TyD.code, this]; exact R_propC
  cases hF : C.T.fields with
  | none =>
    have : C.T.kind v E₀.M ls = .data := by unfold TyD.kind; rw [ite_eq_right h0]; simp [hF]
    simp only [TyD.code, this]; exact R_dataC
  | some Fs =>
    obtain ⟨hf, hi⟩ := hC.fields Fs hF
    have hft := hC.tfit hl (by simp [hF])
    have hk : C.T.kind v E₀.M ls = .struct := by unfold TyD.kind; rw [ite_eq_right h0]; exact ite_eq_left ⟨by simp [hF], hT.bud ▸ hft⟩
    have ht := hT.tele_eq hF
    have htl : C.tele.length = C.T.params.length + Fs.length := by rw [CtD.tele, hf, List.length_append]
    have sx : xs = xs.take C.T.params.length ++ xs.drop C.T.params.length := (List.take_append_drop ..).symm
    have su : us = us.take C.T.params.length ++ us.drop C.T.params.length := (List.take_append_drop ..).symm
    rw [hi, List.map_nil, List.append_nil, hf] at h5 ⊢
    have ex : ((vars C.T.params.length Fs.length).map fun b => val S K (litV S K v) v b (pushes (fun _ => bot) xs) (pushes .var us)) = xs.take C.T.params.length :=
      vars_map (σ := fun _ => bot) (bs := xs.drop C.T.params.length) (fun i => by rw [← sx]; rfl) (by simp; omega) (by simp; omega)
    have eu : ((vars C.T.params.length Fs.length).map (·.subst (pushes .var us))) = us.take C.T.params.length :=
      vars_map (σ := .var) (bs := us.drop C.T.params.length) (fun i => by rw [← su]; rfl) (by simp; omega) (by simp; omega)
    rw [ex, eu] at h5 ⊢
    rw [ht] at h5
    have hres : (C.res.instL ls).subst (pushes .var us) = (C.T.over ls).subst (pushes .var (us.take C.T.params.length)) := by
      rw [res_instL hC hT hl.1, hi, List.map_nil, List.append_nil, hf, subst_apps, eu, TyD.over, subst_apps]
      conv => rhs; rw [show C.T.params.length = (us.take C.T.params.length).length by simp; omega]
      rw [List.length_take, Nat.min_eq_left (by omega)]
      rw [show vars C.T.params.length 0 = vars (us.take C.T.params.length).length 0 by rw [List.length_take, Nat.min_eq_left (by omega)], vars_pushes]
      rfl
    rw [hres] at hs ⊢
    have ha {j : Nat} {A : Term} (hA : Fs[j]? = some A) : (Tele.instL C.tele ls)[C.T.params.length + j]? = some (A.instL ls) := by
      simp only [Tele.instL, CtD.tele, hf, List.getElem?_map]; rw [List.getElem?_append_right (by omega)]; simp [hA]
    have hρ' : EnvOK S K (litV S K v) v ((Tele.instL C.tele ls).reverse ++ []) (pushes (fun _ => bot) xs) (pushes .var us) (pushes .var us) := by simpa using hρ
    have hx' : xs.length = (Tele.instL C.tele ls).length := by simpa using hx
    have hu' : us.length = (Tele.instL C.tele ls).length := by simpa using hu
    have px {j : Nat} : pushes (fun _ => bot) (xs.take (C.T.params.length + j)) = pushes (pushes (fun _ => bot) (xs.take C.T.params.length)) ((xs.drop C.T.params.length).take j) := by
      rw [← pushes_append, List.take_add]
    have pu {j : Nat} : pushes .var (us.take (C.T.params.length + j)) = pushes (pushes .var (us.take C.T.params.length)) ((us.drop C.T.params.length).take j) := by
      rw [← pushes_append, List.take_add]
    have hA : FldArgs S v K C.T ls Fs (pushes (fun _ => bot) (xs.take C.T.params.length)) (pushes .var (us.take C.T.params.length)) (xs.drop C.T.params.length) (us.drop C.T.params.length) := by
      refine ⟨by simp; omega, by simp; omega, fun x hx2 => ?_, fun j A x u hA hx2 hu2 => ?_⟩
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_of_mem_drop hx2)
        have hj' := (List.getElem?_eq_some_iff.1 hj).1
        exact (hρ'.arg hx' hu' (List.getElem?_eq_getElem (hx' ▸ hj')) hj (List.getElem?_eq_getElem (hu.symm ▸ hx ▸ hj'))).1
      · rw [List.getElem?_drop] at hu2 hx2
        rw [← pu, ← px]; exact (hρ'.arg hx' hu' (ha hA) hx2 hu2).2
    have h0' : (C.T.level.inst ls).eval v ≠ 0 := h0
    have hb : C.body S v ls (pushes (fun _ => bot) xs) (pushes .var us) = C.vals (pushes (fun _ => bot) xs) := by simp only [CtD.body, hk]
    rw [hb] at hcoh ⊢
    refine hT.mk_ret (hC.tlv hl) hF hft hI hA h5 hs (fun j A u hAj hu2 => ?_) h0' hcoh (fun t ⟨i, u, h, _⟩ => ⟨i, u, h⟩) (fun j x hx2 => ?_) fun j hj => fldC_vals_ge (by rw [hf]; exact hj)
    · have h6 := hP Fs j A hF hAj
      have hj := (List.getElem?_eq_some_iff.1 hAj).1
      have h7 := (hC.lev hT hl).2
      have h8 := h6.instL hT.sig₁.closed hT.sig₁.lev hl.1 hl.2 hl.2 .rfl (hl.le hT.le).3 (CtxOK.mono hT.le h7.ctx) fun i A hA => ⟨(h7.var i A hA).1.mono hT.le, (h7.var i A hA).1.mono hT.le⟩
      have h9 := hT.cl.sub h8 hρ.1
      have hls : (Level.params C.T.univs).map (·.inst ls) = ls := by
        have := res_instL hC hT hl.1
        refine List.ext_getElem? fun i => ?_
        simp only [Level.params, List.getElem?_map]
        by_cases h : i < C.T.univs
        · rw [List.getElem?_range h, List.getElem?_eq_getElem (hl.1 ▸ h)]; simp [Level.inst, List.getElem?_eq_getElem (hl.1 ▸ h : i < ls.length)]
        · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by have := hl.1; simp only [CtD.const] at this; omega)]; rfl
      simp only [instL, Term.subst, instL_apps, subst_apps, vars_instL, hls, instL_shift, shift0_subst] at h9
      rw [← hu, vars_pushes] at h9
      rw [List.getElem?_drop] at hu2
      rw [show Fs.length - 1 - j = us.length - 1 - (C.T.params.length + j) by omega, pushes_at hu2,
        show (fun i => pushes Term.var us (i + (Fs.length - j))) = pushes .var (us.take (C.T.params.length + j)) from funext fun i => by
          rw [show Fs.length - j = us.length - (C.T.params.length + j) by omega]; exact pushes_drop (by omega), pu] at h9
      exact h9
    · rw [List.getElem?_drop] at hx2
      have hj := (List.getElem?_eq_some_iff.1 hx2).1
      rw [fldC_vals (by rw [hf]; omega), hf, show Fs.length - 1 - j = xs.length - 1 - (C.T.params.length + j) by omega]
      exact pushes_at hx2
end
end Inj
