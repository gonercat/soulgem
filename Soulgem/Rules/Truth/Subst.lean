module

public import Soulgem.Rules.Truth.ContainerSyn

/-! Composition of substitutions. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)

/-- The arguments `As` for the variables above `p` local ones. -/
def atσ (As : List Term) (p : Nat) (t : Term) : Term := t.subst (upn p (argSub As))

theorem instAt_atσ {ls : List Level} {Ds : List Term} {p : Nat} {t : Term} : instAt ls Ds p t = atσ Ds p (t.instL ls) := instAt_eq

theorem argσ_append {As Bs : List Term} {i : Nat} : argSub (As ++ Bs) i = if h : i < Bs.length then Bs[Bs.length - 1 - i] else argSub As (i - Bs.length) := by
  rw [argSub, List.reverse_append]
  split
  · rename_i h
    rw [List.getElem?_append_left (by simpa using h), List.getElem?_reverse h, List.getElem?_eq_getElem (by omega)]; rfl
  · rename_i h
    rw [List.getElem?_append_right (by simp only [List.length_reverse]; omega), List.length_reverse, argSub, List.length_append]
    congr 2; omega

theorem argσ_nil {i : Nat} : argSub [] i = .var i := rfl

/-- Arguments for the inner variables, then for the outer ones. -/
theorem atσ_atσ {As Bs : List Term} {p : Nat} {t : Term} : atσ As p (atσ Bs p t) = atσ (As ++ Bs.map (·.subst (argSub As))) p t := by
  rw [atσ, atσ, subst_subst]
  refine subst_congr fun i => ?_
  rw [upn_eq, upn_eq]
  split
  · simp only [subst, upn_eq, *, ite_true]
  · rw [shift0_subst]
    have h1 : (fun i => upn p (argSub As) (i + p)) = fun i => (argSub As i).shift p 0 := by
      funext i; rw [upn_eq, ite_eq_right (by omega), Nat.add_sub_cancel]
    rw [h1, ← subst_shift, argσ_append]
    congr 1
    simp only [List.length_map, List.getElem_map]
    have h2 := argσ_append (As := []) (Bs := Bs) (i := i - p)
    rw [List.nil_append] at h2
    rw [h2]
    split
    · rfl
    · rfl

theorem close_atσ {B : Block} {p : Nat} {A : Term} : B.close p A = atσ (B.fams.map fun f => f.at B f.name) p A := by
  rw [Block.close, atσ]
  refine subst_congr fun i => ?_
  rw [upn_eq]
  split
  · rfl
  · rename_i hi
    have h2 := argσ_append (As := []) (Bs := B.fams.map fun f => f.at B f.name) (i := i - p)
    rw [List.nil_append] at h2
    rw [h2]
    simp only [List.length_map]
    split
    · rename_i f hf
      have h := (List.getElem?_eq_some_iff.1 hf)
      split
      · rw [dite_eq_left (by omega)]
        simp only [List.getElem_map]
        rw [h.2]
      · rw [dite_eq_right (by omega), argσ_nil]
        simp only [shift, Nat.not_lt_zero, ite_false]
        congr 1; omega
    · rename_i hf
      have := List.getElem?_eq_none_iff.1 hf
      have hn : B.fams.length = 0 ∨ 0 < B.fams.length := by omega
      rcases hn with hn | hn
      · rw [dite_eq_right (by omega), argσ_nil]
        simp only [shift, Nat.not_lt_zero, ite_false]
        congr 1; omega
      · omega

end OwnTheory
