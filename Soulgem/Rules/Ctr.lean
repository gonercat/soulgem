module

public import Soulgem.Rules.Prj2
public import Soulgem.Rules.Defs

/-! Values of constructors. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

/-- A constructor of `T`: its fields over the parameters and its indices over the fields. -/
structure CtD where
  name : Name
  T : TyD
  fields : Tele
  idx : List Term

namespace CtD
variable (C : CtD)
def tele : Tele := C.T.params ++ C.fields
def res : Term := apps (.const C.T.name (Level.params C.T.univs)) (vars C.T.params.length C.fields.length ++ C.idx)
def const : Const := ⟨C.name, C.T.univs, pis C.tele C.res⟩

section
variable {E₀ : Sig} {n : Nat} (S : Sys E₀ n) (v : Nat → Nat)

/-- The fields in the environment of the arguments. -/
def vals (ρ : Nat → D) : D := fun t => ∃ i u, t = .fld i u ∧ i < C.fields.length ∧ ρ (C.fields.length - 1 - i) u

/-- The label of field `i`. -/
def lab (S : Sys E₀ n) (ls : List Level) (A : Term) (i : Nat) (σ : Nat → Term) : Lab := S.cls ((A.instL ls).subst fun k => σ (k + (C.fields.length - i))) (σ (C.fields.length - 1 - i))

/-- The value of the constructor: its name, the values of its fields and their labels. -/
noncomputable def body (ls : List Level) : Bdy := fun ρ σ => match C.T.kind v E₀.M ls with
  | .prop => bot
  | .struct => C.vals ρ
  | .data => fun t => t = .tag C.name ∨ C.vals ρ t ∨ ∃ i A, C.fields[i]? = some A ∧ t = .fldLab i (C.lab S ls A i σ)

noncomputable def dc : DC := ⟨C.name, C.T.univs, C.tele, C.res, fun _ ls => C.body S v ls⟩
end
end CtD

theorem fldC_vals {C : CtD} {ρ : Nat → D} {i : Nat} (h : i < C.fields.length) : fldC i (C.vals ρ) = ρ (C.fields.length - 1 - i) := D.ext fun t =>
  ⟨fun ⟨_, _, h1, _, h2⟩ => by cases h1; exact h2, fun h1 => ⟨i, t, rfl, h, h1⟩⟩

theorem fldC_vals_ge {C : CtD} {ρ : Nat → D} {i : Nat} (h : C.fields.length ≤ i) : fldC i (C.vals ρ) = bot := D.ext fun t =>
  ⟨fun ⟨_, _, h1, h2, _⟩ => by cases h1; omega, False.elim⟩

/-- A constructor over a signature with its type. -/
structure CtOK (E : Sig) (C : CtD) : Prop where
  tel : IsTel (E.at (E.H.c C.name)) C.T.univs [] C.tele
  res : ∃ l, J (E.at (E.H.c C.name)) C.T.univs (C.tele.reverse ++ []) C.res C.res (.sort l)
  fields : ∀ Fs, C.T.fields = some Fs → C.fields = Fs ∧ C.idx = []
  args : Args (E.at (E.H.c C.name)) C.T.univs C.tele.reverse .var C.T.tele (vars C.T.params.length C.fields.length ++ C.idx) (vars C.T.params.length C.fields.length ++ C.idx)
  le : E.H.c C.T.name ≤ E.H.c C.name
  ph : C.T.fields.isSome → C.T.ph = E.H.c C.name

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {C : CtD} (hC : CtOK E C) (hE : SigOK E) (hS : Closed E S)
include hC hE hS

theorem CtOK.lab_eq {ls ls' : List Level} (hl : LvOK E n C.const ls) (hl' : LvOK E n C.const ls') (hq : LevelsEquiv ls ls') {σ σ' : Nat → Term}
    (h : SubE S ((Tele.instL C.tele ls).reverse ++ []) σ σ') {i : Nat} {A : Term} (hA : C.fields[i]? = some A) : C.lab S ls A i σ = C.lab S ls' A i σ' := by
  have hi := (List.getElem?_eq_some_iff.1 hA).1
  have h0 := hC.tel.instL hE.closed hE.lev hl.1 hl.2 hl'.2 hq hl.3 .nil
  have h1 : (C.tele)[C.T.params.length + i]? = some A := by rw [CtD.tele, List.getElem?_append_right (by omega)]; simpa using hA
  have hlen : (Tele.instL C.tele ls).length = C.T.params.length + C.fields.length := by simp [CtD.tele]
  obtain ⟨l, h2⟩ := h0.1.get (i := C.T.params.length + i) (A := A.instL ls) (A' := A.instL ls') (by simp [Tele.instL, h1]) (by simp [Tele.instL, h1])
  have h3 := hS.sub h2 (h.entry (j := C.T.params.length + i) (by omega))
  rw [hlen, show C.T.params.length + C.fields.length - (C.T.params.length + i) = C.fields.length - i by omega] at h3
  have h4 := h.eq (C.fields.length - 1 - i) (A.instL ls) (by
    rw [List.append_nil, List.getElem?_reverse (by omega), hlen, show C.T.params.length + C.fields.length - 1 - (C.fields.length - 1 - i) = C.T.params.length + i by omega]; simp [Tele.instL, h1])
  rw [shift0_subst, show C.fields.length - 1 - i + 1 = C.fields.length - i by omega] at h4
  exact (Sys.cls_eq h4).trans (Sys.cls_conv h3)

theorem CtOK.dcok (P : Itp → Prop) : DCOK E S v P (C.dc S v) where
  tel := hC.tel
  res := hC.res
  cont ls := fun J ρ σ hJ hρ => by
    have h1 : Cont fun X => C.vals (ρ X) := cont_exists fun i => fun X t => by
      have := cont_put (i := i) (f := fun X => fun u => i < C.fields.length ∧ ρ X (C.fields.length - 1 - i) u) (cont_and (p := fun _ => i < C.fields.length) cont_const (hρ _)) X t
      exact this
    simp only [CtD.dc, CtD.body]
    split
    · exact cont_const
    · exact h1
    · exact cont_or cont_const (cont_or h1 cont_const)
  eq K hK ls ls' hl hl' hq ρ σ σ' h := by
    have hk : C.T.kind v E₀.M ls = C.T.kind v E₀.M ls' := TyD.kind_equiv v hq
    simp only [CtD.dc, CtD.body, hk]
    split
    · rfl
    · rfl
    · refine D.ext fun t => or_congr_right (or_congr_right (exists_congr fun i => exists_congr fun A => and_congr_right fun hA => ?_))
      rw [hC.lab_eq hE hS hl hl' hq h.1 hA]
  coh K hK ls hl ρ σ h := by
    have h0 {i : Nat} (hi : i < C.fields.length) : Coh (ρ (C.fields.length - 1 - i)) := by
      have h1 : (Tele.instL C.tele ls).length = C.T.params.length + C.fields.length := by simp [CtD.tele]
      obtain ⟨A, hA⟩ : ∃ A, ((Tele.instL C.tele ls).reverse ++ [])[C.fields.length - 1 - i]? = some A := ⟨_, List.getElem?_eq_getElem (by simp [CtD.tele]; omega)⟩
      exact h.coh _ A hA
    have h1 : Coh (C.vals ρ) := by
      rintro _ _ ⟨i, t, rfl, hi, h2⟩ ⟨j, u, rfl, _, h3⟩
      simp only [Co]; rintro rfl; exact h0 hi h2 h3
    simp only [CtD.dc, CtD.body]
    split
    · exact coh_bot
    · exact h1
    · rintro t t' (rfl | h2 | ⟨i, A, hA, rfl⟩) (rfl | h3 | ⟨j, B, hB, rfl⟩)
      · simp [Co]
      · obtain ⟨_, _, rfl, _⟩ := h3; simp [Co, head]
      · simp [Co, head]
      · obtain ⟨_, _, rfl, _⟩ := h2; simp [Co, head]
      · exact h1 h2 h3
      · obtain ⟨_, _, rfl, _⟩ := h2; simp [Co, head]
      · simp [Co, head]
      · obtain ⟨_, _, rfl, _⟩ := h3; simp [Co, head]
      · simp only [Co]; rintro rfl; rw [hA] at hB; cases hB; rfl
end
end Inj
