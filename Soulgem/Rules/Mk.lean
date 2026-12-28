module

public import Soulgem.Rules.Ctr

/-! An element of a structure type from its fields. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

section
variable {E₀ E E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {T : TyD} (hT : TyS E E₁ S T) {ls : List Level} (hl : LvOK E n T.const ls) {Fs : Tele} (hF : T.fields = some Fs)
  (hft : Fits T.ph E.M ls) {K : Itp} (hI : IOK E S K (litV S K v) v)

variable (S v K) in
/-- Values and closing terms of the fields `Fs` over the parameters. -/
structure FldArgs (T : TyD) (ls : List Level) (Fs : Tele) (ρ : Nat → D) (σ : Nat → Term) (xs : List D) (us : List Term) : Prop where
  lx : xs.length = Fs.length
  lu : us.length = Fs.length
  coh : ∀ x ∈ xs, Coh x
  ret : ∀ (j : Nat) (A : Term) (x : D) (u : Term), Fs[j]? = some A → xs[j]? = some x → us[j]? = some u →
    R S.ops (val S K (litV S K v) v (A.instL ls) (pushes ρ (xs.take j)) (pushes σ (us.take j))) x (S.cls ((A.instL ls).subst (pushes σ (us.take j))) u) = x

variable {ρ : Nat → D} {σ : Nat → Term} {xs : List D} {us : List Term} (hA : FldArgs S v K T ls Fs ρ σ xs us)
include hA

theorem FldArgs.ret_take {i : Nat} (hi : i ≤ Fs.length) :
    Inj.ret S K (litV S K v) v (Tele.instL (Fs.take i) ls) ρ σ ((xs.take i).zip (us.take i)) = (pushes ρ (xs.take i), pushes σ (us.take i)) := by
  refine ret_fix (by simp [hi, hA.lx]) (by simp [hi, hA.lu]) fun j B x u hB hx hu => ?_
  have hj : j < i := by have := (List.getElem?_eq_some_iff.1 hx).1; simp at this; omega
  obtain ⟨A, h1, rfl⟩ : ∃ A, Fs[j]? = some A ∧ A.instL ls = B := by simpa [Tele.instL, List.getElem?_take_of_lt hj] using hB
  rw [List.getElem?_take_of_lt hj] at hx hu
  rw [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  exact hA.ret j A x u h1 hx hu

include hT hl hF hft hI

section
variable (hρ : EnvOK S K (litV S K v) v (Tele.instL T.params ls).reverse ρ σ σ) {s : Term} (hs : S.Eq s s ((T.over ls).subst σ))
  (hp : ∀ (j : Nat) (A u : Term), Fs[j]? = some A → us[j]? = some u → S.Eq (.proj T.name j s) u ((A.instL ls).subst (pushes σ (us.take j))))
include hρ hs hp

theorem TyS.prjs_good : ∀ i, i ≤ Fs.length → Good2 S (Tele.instL (Fs.take i) ls) σ σ (prjs T.name s i) (us.take i) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    refine .of (by simp [prjs, hi]) (by simp [hi, hA.lu]) fun j B a b hB ha hb => ?_
    obtain ⟨hj, rfl⟩ := prjs_get ha
    obtain ⟨A, h1, rfl⟩ : ∃ A, Fs[j]? = some A ∧ A.instL ls = B := by simpa [Tele.instL, List.getElem?_take_of_lt hj] using hB
    rw [List.getElem?_take_of_lt hj] at hb
    rw [prjs_take (Nat.le_of_lt hj)]
    have hj' : j ≤ Fs.length := by omega
    have h2 := ih j hj hj'
    have h3 := ((IsTel.append.1 (by rw [List.take_append_drop]; exact hT.ty.fields Fs hF : IsTel (E.at T.ph) T.univs T.params.reverse (Fs.take j ++ Fs.drop j))).1).instL hT.sig.closed hT.sig.lev hl.1 hl.2 hl.2 .rfl hft
      (hT.ptele hl hl .rfl hF).2
    have h4 := (ret_ok2 (xs := xs.take j) hT.cl' hI hT.sig.closed h3.1 hρ (by simp [hj', hA.lx]) (fun x hx => hA.coh x (List.mem_of_mem_take hx)) h2).2
    obtain ⟨l, h5, _⟩ := hT.fld_ty hl hl .rfl hF hft (v := v) h1
    have h6 := hT.cl'.sub h5 h4.1
    rw [ret_snd (by simp [prjs, hj', hA.lx]), ret_snd (by simp [hj', hA.lx, hA.lu]), List.map_snd_zip (by simp [prjs, hj', hA.lx]), List.map_snd_zip (by simp [hj', hA.lx, hA.lu])] at h6
    exact S.conv (hp j A b h1 hb) (S.symm h6)

/-- An element is given by its fields when its projections are the fields. -/
theorem TyS.mk_ret (h0 : (T.level.inst ls).eval v ≠ 0) {z : D} (hz : Coh z) (hf : ∀ t, z t → ∃ i u, t = .fld i u)
    (hx : ∀ j x, xs[j]? = some x → fldC j z = x) (hge : ∀ j, Fs.length ≤ j → fldC j z = bot) :
    R S.ops (T.code S v K ls ρ σ) z (S.cls ((T.over ls).subst σ) s) = z := by
  refine (hT.code_struct hl hF hft hI hρ h0 hz).2 ⟨hf, fun i => ?_⟩
  cases h1 : Fs[i]? with
  | none =>
    have h2 : scodB S v K T ls Fs i ρ σ z (S.cls ((T.over ls).subst σ) s) = bot := D.ext fun t => ⟨fun ⟨_, _, A, h, _⟩ => (by rw [h1] at h; cases h), False.elim⟩
    rw [h2, hge i (List.getElem?_eq_none_iff.1 h1), R_bot]
  | some A =>
    have hi := (List.getElem?_eq_some_iff.1 h1).1
    have hi' := Nat.le_of_lt hi
    obtain ⟨u, hux⟩ : ∃ u, us[i]? = some u := ⟨_, List.getElem?_eq_getElem (hA.lu ▸ hi)⟩
    obtain ⟨x, hxx⟩ : ∃ x, xs[i]? = some x := ⟨_, List.getElem?_eq_getElem (hA.lx ▸ hi)⟩
    have e1 : flds' z i = xs.take i := by
      refine List.ext_getElem? fun j => ?_
      by_cases hj : j < i
      · have h9 : j < xs.length := by rw [hA.lx]; omega
        rw [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem h9]
        simp only [flds', List.getElem?_map, List.getElem?_range hj, Option.map_some]
        rw [hx j _ (List.getElem?_eq_getElem h9)]
      · rw [List.getElem?_eq_none (by simp [flds']; omega), List.getElem?_eq_none (by simp; omega)]
    have h2 := hT.prjs_good hl hF hft hI hA hρ hs hp i hi'
    have h3 := ((IsTel.append.1 (by rw [List.take_append_drop]; exact hT.ty.fields Fs hF : IsTel (E.at T.ph) T.univs T.params.reverse (Fs.take i ++ Fs.drop i))).1).instL hT.sig.closed hT.sig.lev hl.1 hl.2 hl.2 .rfl hft
      (hT.ptele hl hl .rfl hF).2
    have h4 := ret_ok2 (xs := xs.take i) hT.cl' hI hT.sig.closed h3.1 hρ (by simp [hi', hA.lx]) (fun x hx => hA.coh x (List.mem_of_mem_take hx)) h2
    obtain ⟨l, h5, _⟩ := hT.fld_ty hl hl .rfl hF hft (v := v) h1
    have h6 := hT.cl'.sub h5 h4.2.1
    have h7 := (sound hT.cl' hI hT.sig.closed h5 h4.2).eq
    have h8 := h4.1
    rw [hA.ret_take hi'] at h7 h6 h8
    rw [ret_snd (by simp [prjs, hi', hA.lx]), List.map_snd_zip (by simp [prjs, hi', hA.lx])] at h6
    dsimp only at h7 h8 h6
    rw [hT.scodB_at hl hl .rfl hF hft hI hρ hs h1 hz, (hT.prj_lab hl hF hft hρ.1 hs h1).1]
    show R S.ops (val S K (litV S K v) v (A.instL ls) (Inj.ret S K (litV S K v) v (Tele.instL (Fs.take i) ls) ρ σ ((flds' z i).zip (prjs T.name s i))).1
      (Inj.ret S K (litV S K v) v (Tele.instL (Fs.take i) ls) ρ σ ((flds' z i).zip (prjs T.name s i))).2) _ _ = _
    rw [e1, h7, h8, Sys.cls_conv h6, Sys.cls_eq (hp i A _ h1 hux), hx i _ hxx]
    exact hA.ret i A _ _ h1 hxx hux
end
end

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {I : Itp} {L : Literal → D}

/-- The values of typed arguments. -/
theorem Args.vals (hS : Closed E S) (hI : IOK E S I L v) (hE : ClosedEnv E) {Γ : Ctx} {Δ : Tele} {τ : Nat → Term} {bs : List Term} (h : Args E n Γ τ Δ bs bs)
    {ρ : Nat → D} {σ : Nat → Term} (hρ : EnvOK S I L v Γ ρ σ σ) :
    bs.length = Δ.length ∧ (∀ (j : Nat) (A b : Term), Δ[j]? = some A → bs[j]? = some b →
      S.Eq (b.subst σ) (b.subst σ) (A.subst (pushes (fun i => (τ i).subst σ) ((bs.map (·.subst σ)).take j))) ∧ Coh (val S I L v b ρ σ) ∧
      R S.ops (val S I L v A (pushes (fun i => val S I L v (τ i) ρ σ) ((bs.map fun b => val S I L v b ρ σ).take j)) (pushes (fun i => (τ i).subst σ) ((bs.map (·.subst σ)).take j)))
        (val S I L v b ρ σ) (S.cls (A.subst (pushes (fun i => (τ i).subst σ) ((bs.map (·.subst σ)).take j))) (b.subst σ)) = val S I L v b ρ σ) := by
  induction Δ generalizing τ bs with
  | nil => cases bs with | nil => exact ⟨rfl, nofun⟩ | cons => exact h.elim
  | cons B Δ ih =>
    cases bs with
    | nil => exact h.elim
    | cons c bs =>
      have h1 := sound hS hI hE h.1 hρ
      have h2 := hS.sub h.1 hρ.1
      have h3 := h1.ret
      rw [val_subst, subst_subst] at h3
      rw [subst_subst] at h2
      obtain ⟨h4, h5⟩ := ih h.2
      have e1 : (fun i => (push c τ i).subst σ) = push (c.subst σ) fun i => (τ i).subst σ := by funext i; cases i <;> rfl
      have e2 : (fun i => val S I L v (push c τ i) ρ σ) = push (val S I L v c ρ σ) fun i => val S I L v (τ i) ρ σ := by funext i; cases i <;> rfl
      rw [e1, e2] at h5
      refine ⟨congrArg (· + 1) h4, fun j A b hA hb => ?_⟩
      cases j with
      | zero => cases hA; cases hb; exact ⟨h2, h1.coh, h3⟩
      | succ j => exact h5 j A b hA (by simpa using hb)

theorem Args.good (hS : Closed E S) (hI : IOK E S I L v) (hE : ClosedEnv E) {Γ : Ctx} {Δ : Tele} {τ : Nat → Term} {bs : List Term} (h : Args E n Γ τ Δ bs bs)
    {ρ : Nat → D} {σ : Nat → Term} (hρ : EnvOK S I L v Γ ρ σ σ) :
    let as := bs.map fun b => (val S I L v b ρ σ, b.subst σ)
    as.length = Δ.length ∧ (∀ a ∈ as, Coh a.1) ∧ Good S Δ (fun i => (τ i).subst σ) as ∧
      ret S I L v Δ (fun i => val S I L v (τ i) ρ σ) (fun i => (τ i).subst σ) as = (pushes (fun i => val S I L v (τ i) ρ σ) (bs.map fun b => val S I L v b ρ σ), pushes (fun i => (τ i).subst σ) (bs.map (·.subst σ))) := by
  obtain ⟨h1, h2⟩ := h.vals hS hI hE hρ
  have e : (bs.map fun b => (val S I L v b ρ σ, b.subst σ)) = (bs.map fun b => val S I L v b ρ σ).zip (bs.map (·.subst σ)) := (List.zip_map' ..).symm
  refine ⟨by simp [h1], fun a ha => ?_, ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
    exact (h2 j _ b (List.getElem?_eq_getElem (h1 ▸ (List.getElem?_eq_some_iff.1 hj).1)) hj).2.1
  · rw [e]
    refine Inj.Good.of (by simp [h1]) fun j A u hA hu => ?_
    obtain ⟨b, hb, rfl⟩ : ∃ b, bs[j]? = some b ∧ b.subst σ = u := by simpa using hu
    exact (h2 j A b hA hb).1
  · rw [e]
    refine Inj.ret_fix (by simp [h1]) (by simp [h1]) fun j A x u hA hx hu => ?_
    obtain ⟨b, hb, rfl⟩ : ∃ b, bs[j]? = some b ∧ b.subst σ = u := by simpa using hu
    obtain rfl : val S I L v b ρ σ = x := by simpa [hb] using hx
    exact (h2 j A b hA hb).2.2
end
end Inj
