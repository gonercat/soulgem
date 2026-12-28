module

public import Soulgem.Rules.RecV

/-! Recursors as constants with values. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

theorem cont_all {p : Nat → D → Prop} (h : ∀ i, Cont fun X _ => p i X) : ∀ k, Cont fun X _ => ∀ i, i < k → p i X
  | 0 => by
    have : (fun (X : D) (_ : Tok) => ∀ i, i < 0 → p i X) = fun _ _ => True := funext fun X => funext fun _ => eq_true nofun
    rw [this]; exact cont_const
  | k + 1 => by
    have : (fun (X : D) (_ : Tok) => ∀ i, i < k + 1 → p i X) = fun X _ => (∀ i, i < k → p i X) ∧ p k X := funext fun X => funext fun _ => propext
      ⟨fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩, fun h i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h.1 i) fun e => e ▸ h.2⟩
    rw [this]; exact cont_and (p := fun X => ∀ i, i < k → p i X) (cont_all h k) (h k)

section
variable {E₀ E₂ E₃ E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {R : RecD}

theorem cont_sel {r : RuleD} {ls : List Level} {σ : Nat → Term} {us : List Term} {f : D → D} (hf : Cont f) : Cont fun X _ => R.Sel S v r ls (f X) σ us := by
  unfold RecD.Sel
  by_cases hd : R.T.kind v E₀.M (R.lv ls) = .data
  · simp only [hd, ite_true]
    refine cont_and (p := fun X => f X (.tag r.C.name)) (Cont.comp (g := fun X _ => X (.tag r.C.name)) cont_has hf)
      (cont_and (p := fun _ => us.length = r.F.length) cont_const ?_)
    have key := cont_all (p := fun i X => ∀ A u : Term, r.F[i]? = some A → us[i]? = some u →
      S.Eq u u ((A.instL ls).subst (pushes (R.out σ) (us.take i))) ∧ f X (.fldLab i (S.cls ((A.instL ls).subst (pushes (R.out σ) (us.take i))) u))) (fun i => by
        by_cases h : ∃ A u, r.F[i]? = some A ∧ us[i]? = some u
        · obtain ⟨A, u, hA, hu⟩ := h
          have : (fun (X : D) (_ : Tok) => ∀ A u : Term, r.F[i]? = some A → us[i]? = some u →
              S.Eq u u ((A.instL ls).subst (pushes (R.out σ) (us.take i))) ∧ f X (.fldLab i (S.cls ((A.instL ls).subst (pushes (R.out σ) (us.take i))) u))) =
              fun X _ => S.Eq u u ((A.instL ls).subst (pushes (R.out σ) (us.take i))) ∧ f X (.fldLab i (S.cls ((A.instL ls).subst (pushes (R.out σ) (us.take i))) u)) :=
            funext fun X => funext fun _ => propext ⟨fun h => h A u hA hu, fun h B w hB hw => by rw [hA] at hB; rw [hu] at hw; cases hB; cases hw; exact h⟩
          rw [this]
          exact cont_and (p := fun _ => S.Eq u u ((A.instL ls).subst (pushes (R.out σ) (us.take i)))) cont_const (Cont.comp (g := fun X _ => X (.fldLab i _)) cont_has hf)
        · have : (fun (X : D) (_ : Tok) => ∀ A u : Term, r.F[i]? = some A → us[i]? = some u →
              S.Eq u u ((A.instL ls).subst (pushes (R.out σ) (us.take i))) ∧ f X (.fldLab i (S.cls ((A.instL ls).subst (pushes (R.out σ) (us.take i))) u))) = fun _ _ => True :=
            funext fun X => funext fun _ => eq_true fun A u hA hu => (h ⟨A, u, hA, hu⟩).elim
          rw [this]; exact cont_const) r.F.length
    have e : (fun (X : D) (_ : Tok) => ∀ (i : Nat) (A u : Term), r.F[i]? = some A → us[i]? = some u →
        S.Eq u u ((A.instL ls).subst (pushes (R.out σ) (us.take i))) ∧ f X (.fldLab i (S.cls ((A.instL ls).subst (pushes (R.out σ) (us.take i))) u))) =
        fun X _ => ∀ i, i < r.F.length → ∀ A u : Term, r.F[i]? = some A → us[i]? = some u →
          S.Eq u u ((A.instL ls).subst (pushes (R.out σ) (us.take i))) ∧ f X (.fldLab i (S.cls ((A.instL ls).subst (pushes (R.out σ) (us.take i))) u)) :=
      funext fun X => funext fun _ => propext ⟨fun h i _ => h i, fun h i A u hA => h i (List.getElem?_eq_some_iff.1 hA).1 A u hA⟩
    rw [e]; exact key
  · simp only [hd, ite_false]
    exact cont_const

theorem cont_fieldVals {r : RuleD} {ls : List Level} {ρ : D → Nat → D} (hρ : ∀ i, Cont fun X => ρ X i) (i : Nat) : Cont fun X => ((R.flds E₀.M v r ls (ρ X))[i]?).getD bot := by
  unfold RecD.flds
  by_cases hi : i < r.F.length
  · split
    · simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
      cases R.ix r i with
      | some m => exact hρ m
      | none => exact cont_const
    · have : (fun X => ((flds' (ρ X 0) r.F.length)[i]?).getD (bot : D)) = fun X => fldC i (ρ X 0) := funext fun X => by
        simp [flds', List.getElem?_map, List.getElem?_range hi]
      rw [this]; exact cont_fldC (hρ 0)
  · split
    · simp only [List.getElem?_map, List.getElem?_eq_none (show (List.range r.F.length).length ≤ i by simp; omega), Option.map_none, Option.getD_none]
      exact cont_const
    · simp only [flds', List.getElem?_map, List.getElem?_eq_none (show (List.range r.F.length).length ≤ i by simp; omega), Option.map_none, Option.getD_none]
      exact cont_const

theorem RecD.cont_body {ls : List Level} : ContB fun K => R.body S v K ls := fun J ρ σ hJ hρ => by
  unfold RecD.body
  refine cont_and (p := fun _ => (R.ml.inst ls).eval v ≠ 0) cont_const (cont_exists fun r => cont_exists fun us =>
    cont_and (p := fun _ => r ∈ R.rules) cont_const (cont_and (p := fun X => R.Sel S v r ls (ρ X 0) σ us) (cont_sel (hρ 0)) ?_))
  have h := ret_cont (S := S) (v := v) (Δ := Tele.instL r.F ls) (as := us) (J := J) (ρ := fun X => R.out (ρ X)) (σ := R.out σ) (xs := fun X => R.flds E₀.M v r ls (ρ X))
    (k := r.F.length) hJ (fun i => hρ _) (fun X => by unfold RecD.flds; split <;> simp [flds']) (cont_fieldVals hρ)
  obtain ⟨h1, σ', h2⟩ := h
  simp only [h2]
  exact contB_val hJ h1

/-- A recursor is a constant that `defs_extend` can add. -/
theorem RecOK.dcok (hR : RecOK E₂ E₃ E₁ S v R) (hE₂ : SigOK E₂) (hE₃ : SigOK E₃) (hE₁ : SigOK E₁) (h₂₃ : E₂.Le E₃) (h₃₁ : E₃.Le E₁) (hS : Closed E₁ S)
    {P : Itp → Prop} (hP : ∀ K, P K → IOK E₃ S K (litV S K v) v) : DCOK E₂ S v P (R.dc S v) where
  tel := hR.tel
  res := hR.res
  cont _ := R.cont_body
  eq K hK ls ls' hl hl' hq ρ σ σ' h := hR.body_eq hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl hl' hq (hP K hK) (by rw [List.append_nil] at h; exact h)
  coh K hK ls hl ρ σ h := hR.body_coh hE₂ hE₃ hE₁ h₂₃ h₃₁ hS hl (hP K hK) (by rw [List.append_nil] at h; exact h)
end
end Inj

