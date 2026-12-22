module

public import Soulgem.SpecK.NatOps.Bridge.ILAny

@[expose] public section

/-! # `ordB` and `fineB` refusals decided on the part of the log that fails -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

theorem ordB_append (zNs : List Name) : ∀ (pre l₁ l₂ : List KDecl),
    ordB zNs pre (l₁ ++ l₂) = (ordB zNs pre l₁ && ordB zNs (pre ++ l₁) l₂)
  | pre, [], l₂ => by simp only [List.nil_append, List.append_nil, ordB, Bool.true_and]
  | pre, j :: l₁, l₂ => by
    simp only [List.cons_append, ordB, ordB_append zNs (pre ++ [j]) l₁ l₂, Bool.and_assoc, List.append_assoc,
      List.cons_append, List.nil_append]

theorem ordB_nil_append_of_false {zNs : List Name} {l₁ l₂ : List KDecl} (h : ordB zNs l₁ l₂ = false) :
    ordB zNs [] (l₁ ++ l₂) = false := by
  rw [ordB_append, List.nil_append, h, Bool.and_false]

theorem fineB_eq_false_of_mem {km : KMode} {zE : List KDecl} {zConsts : List (Name × VConstant)}
    {zDefs : List (Name × VDefEq)} {zRcs : List RBlock} {L : List KDecl} (hL : ∀ j ∈ L, j ∈ zE)
    (h : L.any (fun j => !fineJ km zE zConsts zDefs zRcs j) = true) : fineB km zE zConsts zDefs zRcs = false := by
  obtain ⟨j, hj, hf⟩ := List.any_eq_true.1 h
  have hall : zE.all (fineJ km zE zConsts zDefs zRcs) = false := by
    cases ha : zE.all (fineJ km zE zConsts zDefs zRcs)
    · rfl
    · have := List.all_eq_true.1 ha j (hL j hj)
      rw [this] at hf
      cases hf
  simp only [fineB, hall, Bool.false_and]

end Soulgem.SpecK.Transfer
