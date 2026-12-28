module

public import Soulgem.Checker.Blocks.Place

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ps : List Name} {ls : List RawLevel} {r : Nat → Nat}

theorem vars_go_append (Γ Δ : List Tree) (σ) : cxtVars.go ps ls r σ (Γ ++ Δ) = cxtVars.go ps ls r (cxtVars.go ps ls r σ Γ) Δ := by
  induction Γ generalizing σ with
  | nil => rfl
  | cons A Γ ih => exact ih _

theorem vars_snoc (Γ : List Tree) (A : Tree) :
    cxtVars ps ls r (Γ ++ [A]) = (r (cxtVars ps ls r Γ).length, A.inVars ps ls r Γ) :: cxtVars ps ls r Γ := vars_go_append Γ ([A]) ([])

@[simp] theorem vars_length (Γ : List Tree) : (cxtVars ps ls r Γ).length = Γ.length := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ A ih => rw [vars_snoc, List.length_cons, ih, List.length_append]; rfl

theorem vars_append (Γ As : List Tree) : cxtVars ps ls r (Γ ++ As) = (newVars ps ls r Γ As).reverse ++ cxtVars ps ls r Γ := by
  have h : (cxtVars ps ls r (Γ ++ As)).drop As.length = cxtVars ps ls r Γ := by
    induction As using List.reverseRecOn with
    | nil => simp
    | append_singleton As A ih => rw [← List.append_assoc, vars_snoc, List.length_append]; exact ih
  rw [newVars, List.reverse_reverse, ← h, List.take_append_drop]

@[simp] theorem newVars_length (Γ As : List Tree) : (newVars ps ls r Γ As).length = As.length := by simp [newVars]

theorem vars_get (Γ : List Tree) {d : Nat} {A} (h : Γ[d]? = some A) :
    (cxtVars ps ls r Γ)[Γ.length - 1 - d]? = some (r d, A.inVars ps ls r (Γ.take d)) := by
  induction Γ using List.reverseRecOn with
  | nil => simp at h
  | append_singleton Γ B ih =>
    have hd := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_singleton] at hd ⊢
    rw [vars_snoc, vars_length]
    by_cases e : d = Γ.length
    · subst e
      rw [List.getElem?_append_right (Nat.le_refl _)] at h
      simp at h
      simp [h]
    · rw [List.getElem?_append_left (by omega)] at h
      rw [show Γ.length + 1 - 1 - d = (Γ.length - 1 - d) + 1 by omega, List.getElem?_cons_succ, ih h, List.take_append_of_le_length (by omega)]

theorem newVars_get (Γ As : List Tree) {f : Nat} {A} (h : As[f]? = some A) :
    (newVars ps ls r Γ As)[f]? = some (r (Γ.length + f), A.inVars ps ls r (Γ ++ As.take f)) := by
  have hf := (List.getElem?_eq_some_iff.mp h).1
  have h1 := vars_get (ps := ps) (ls := ls) (r := r) (Γ ++ As) (d := Γ.length + f) (A := A)
    (by rw [List.getElem?_append_right (by omega)]; simpa using h)
  rw [vars_append, List.length_append, List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by simp; omega)] at h1
  rw [newVars_length, show As.length - 1 - (Γ.length + As.length - 1 - (Γ.length + f)) = f by omega] at h1
  rw [h1, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

theorem binders_snoc (Γ : List Tree) (A : Tree) : binders ps ls ([]) (Γ ++ [A]) =
    ((binders ps ls ([]) Γ).length, A.within ps ls (binders ps ls ([]) Γ)) :: binders ps ls ([]) Γ := binders_append Γ ([A]) ([])

end Soulgem
