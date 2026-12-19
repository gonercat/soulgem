module

public import Sgcheck.U.NestedAuxEta7
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # η containers, forward direction: the row's fields are the left side's -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

theorem entArgs_take_asArgs {p : RuleP} {n L : Nat} {ls : List VLevel} {σ : Subst}
    {esM : List (VExpr × VExpr × List Tok)}
    (hA : entArgs esM = (p.asArgs L ls).map (·.subst σ)) (hnp : p.introPar.length = n) :
    entArgs (esM.take n) = p.introPar.map fun e => (e.instL ls).subst σ := by
  have h1 : entArgs (esM.take n) = (entArgs esM).take n := by simp [entArgs, List.map_take]
  rw [h1, hA, ← List.map_take]
  simp only [RuleP.asArgs]
  rw [List.take_append_of_le_length (by simp [hnp]), ← hnp, List.take_of_length_le (by simp), List.map_map]
  rfl

theorem entσ_take_asArgs {p : RuleP} {n L : Nat} {ls : List VLevel} {σ : Subst} {esM : List (VExpr × VExpr × List Tok)}
    (hA : entArgs esM = (p.asArgs L ls).map (·.subst σ)) (hnp : p.introPar.length = n) :
    entσ .id (esM.take n) = tσ .id (p.introPar.map fun e => (e.instL ls).subst σ) := by
  rw [entσ_eq_tσ]; congr 1; exact entArgs_take_asArgs hA hnp

end Lean4Lean.VEnv.Glued

/-! # η containers, forward direction: a rule's field entry has the declared field type up to conversion -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

section FieldTy
variable {K : Base} {P : RowKind}

theorem aux_fieldTyEq {p : RuleP} (hp : p.Wf) {n : Nat} (hnp : p.introPar.length = n) {E : VEnv}
    {ls : List VLevel} {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    {esM : List (VExpr × VExpr × List Tok)}
    (hty : ∀ j (hj : j < esM.length) (hj' : j < (p.asArgs es.length ls).length) (A : VExpr),
      E.HasType K.U (p.tel.map (VExpr.instL ls)).reverse ((p.asArgs es.length ls)[j]) A →
        TyEq K K.Γ (A.subst σ') (esM[j]).1)
    {j : Nat} (hj : j < p.nf) (hjM : n + j < esM.length) :
    TyEq K K.Γ (es[p.pre + j]'(by rw [TelRaw.length_eq htel]; simp [p.tel_length hp]; omega)).1
      (esM[n + j]'hjM).1 := by
  have hesl : es.length = p.pre + p.nf := by
    rw [TelRaw.length_eq htel, List.length_map]; exact p.tel_length hp
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  have htl : (p.tel.map (VExpr.instL ls)).length = es.length := by
    rw [TelRaw.length_eq htel]
  have hjas : n + j < (p.asArgs es.length ls).length := by simp [RuleP.asArgs, hnp, Spec.vars]; omega
  have hasj : (p.asArgs es.length ls)[n + j]'hjas = Spec.var es.length (p.pre + j) :=
    getElem_append_vars_fwd _ _ _ _ _ _ (by simp [hnp]) hj _
  have hLk := lookup_rev_eq (p.tel.map (VExpr.instL ls)) [] (p.pre + j) (by rw [htl, hesl]; omega)
  have hA : E.HasType K.U (p.tel.map (VExpr.instL ls)).reverse ((p.asArgs es.length ls)[n + j]'hjas)
      (liftN ((p.tel.map (VExpr.instL ls)).length - (p.pre + j)) ((p.tel.map (VExpr.instL ls))[p.pre + j]'(by omega))) := by
    rw [hasj]
    simp only [List.append_nil] at hLk
    have : Spec.var es.length (p.pre + j) = .bvar ((p.tel.map (VExpr.instL ls)).length - 1 - (p.pre + j)) := by
      simp [Spec.var, htl]
    rw [this]; exact HasType.bvar hLk
  have hty' := hty (n + j) hjM hjas _ hA
  have ef : (es[p.pre + j]'(by omega)).1 =
      (liftN ((p.tel.map (VExpr.instL ls)).length - (p.pre + j)) ((p.tel.map (VExpr.instL ls))[p.pre + j]'(by omega))).subst σ' := by
    rw [TelRaw.entry_type htel (p.pre + j) (by omega) (by show p.pre + j < (p.tel.map (VExpr.instL ls)).length; omega),
      subst_liftN_skip, hσ]
    congr 1
    funext i
    rw [entσ_take es .id (p.pre + j) i, htl]
  rw [ef]; exact hty'

theorem aux_entry_term {p : RuleP} (hp : p.Wf) {n : Nat} (hnp : p.introPar.length = n)
    {ls : List VLevel} {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    {esM : List (VExpr × VExpr × List Tok)}
    (hA : entArgs esM = (p.asArgs es.length ls).map (·.subst σ'))
    {j : Nat} (hj : j < p.nf) (hjM : n + j < esM.length) :
    (esM[n + j]'hjM).2.1 = (es[p.pre + j]'(by rw [TelRaw.length_eq htel]; simp [p.tel_length hp]; omega)).2.1 := by
  have hesl : es.length = p.pre + p.nf := by
    rw [TelRaw.length_eq htel, List.length_map]; exact p.tel_length hp
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  have hjas : n + j < (p.asArgs es.length ls).length := by simp [RuleP.asArgs, hnp, Spec.vars]; omega
  have hasj : (p.asArgs es.length ls)[n + j]'hjas = Spec.var es.length (p.pre + j) :=
    getElem_append_vars_fwd _ _ _ _ _ _ (by simp [hnp]) hj _
  have ht := List.getElem_of_eq hA (by simp [entArgs]; omega : n + j < (entArgs esM).length)
  simp only [entArgs, List.getElem_map] at ht
  rw [ht, hasj]
  have hv := var_entσ (es := es) (L := p.pre + j) (σ := .id) (by omega)
  rw [← hσ] at hv
  exact hv

end FieldTy
#print axioms aux_fieldTyEq
end Lean4Lean.VEnv.Glued
