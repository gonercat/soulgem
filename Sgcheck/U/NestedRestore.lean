import Sgcheck.U.GluedWalk
import Soulgem.Model.Restore

/-! # Restoration of a nested block's rules (layer 7, nested)

`Translated.restore` rewrites the translated block's terms back to the environment's constants. Its action on a λ or
Π telescope and on a variable-headed spine is structural, so a restored ι rule keeps the translated rule's shape:
the same telescope with each binder restored, and the same result spine. -/

namespace Soulgem.Spec
namespace Translated
open Lean4Lean

variable (tr : Translated) (ar : List (Name × Name)) (n : Nat)

/-- A spine with a variable head: restoration acts on its arguments only. -/
theorem rb_appN_bvar (j : Nat) (args : List VExpr) (d : Nat) :
    tr.restoreBody ar n (appN (.bvar j) args) d = appN (.bvar j) (args.map (tr.restoreBody ar n · d)) := by
  have e : ∀ as a, appN (VExpr.bvar j) (as ++ [a]) = .app (appN (.bvar j) as) a := fun as a => by
    simp [appN, List.foldl_append]
  suffices H : ∀ r : List VExpr, tr.restoreBody ar n (appN (.bvar j) r.reverse) d =
      appN (.bvar j) (r.reverse.map (tr.restoreBody ar n · d)) by
    simpa using H args.reverse
  intro r
  induction r with
  | nil => simp [appN, Soulgem.restoreBody_bvar]
  | cons a r ih =>
    rw [List.reverse_cons, e]
    have h : tr.restoreNode ar n d (VExpr.app (appN (.bvar j) r.reverse) a) = none := by
      simp [restoreNode, headArgs, Soulgem.headArgs_appN]
    rw [Soulgem.restoreBody_app tr ar n d h, ih, List.map_append, List.map_singleton, e]

/-- The restored binders of a telescope, each at its depth. -/
def rtel : List VExpr → Nat → List VExpr
  | [], _ => []
  | A :: As, d => tr.restoreBody ar n A d :: rtel As (d + 1)

theorem rtel_length : ∀ (tel : List VExpr) (d : Nat), (rtel tr ar n tel d).length = tel.length
  | [], _ => rfl
  | _ :: As, d => by simp [rtel, rtel_length As]

theorem rb_forallTel : ∀ (tel : List VExpr) (res : VExpr) (d : Nat),
    tr.restoreBody ar n (forallTel tel res) d =
      forallTel (rtel tr ar n tel d) (tr.restoreBody ar n res (d + tel.length))
  | [], res, d => by simp [forallTel, rtel]
  | A :: As, res, d => by
    simp only [forallTel, rtel, Soulgem.restoreBody_forallE, rb_forallTel As res (d + 1), List.length_cons]
    congr 2
    rw [show d + 1 + As.length = d + (As.length + 1) by omega]

theorem rb_lamTel : ∀ (tel : List VExpr) (res : VExpr) (d : Nat),
    tr.restoreBody ar n (lamTel tel res) d =
      lamTel (rtel tr ar n tel d) (tr.restoreBody ar n res (d + tel.length))
  | [], res, d => by simp [lamTel, rtel]
  | A :: As, res, d => by
    simp only [lamTel, rtel, Soulgem.restoreBody_lam, rb_lamTel As res (d + 1), List.length_cons]
    congr 2
    rw [show d + 1 + As.length = d + (As.length + 1) by omega]

theorem lamTel_append : ∀ (l1 l2 : List VExpr) (b : VExpr), lamTel (l1 ++ l2) b = lamTel l1 (lamTel l2 b)
  | [], _, _ => rfl
  | _ :: l1, l2, b => by simp [lamTel, lamTel_append l1]

theorem forallTel_append : ∀ (l1 l2 : List VExpr) (b : VExpr),
    forallTel (l1 ++ l2) b = forallTel l1 (forallTel l2 b)
  | [], _, _ => rfl
  | _ :: l1, l2, b => by simp [forallTel, forallTel_append l1]

theorem strip_lamTel : ∀ (k : Nat) (Δ : List VExpr) (b : VExpr), k ≤ Δ.length →
    restore.strip k (lamTel Δ b) = (Δ.take k, lamTel (Δ.drop k) b)
  | 0, Δ, b, _ => by simp [restore.strip]
  | k + 1, A :: Δ, b, h => by
    simp only [lamTel, restore.strip, List.take_succ_cons, List.drop_succ_cons]
    rw [strip_lamTel k Δ b (by simpa using h)]
  | k + 1, [], b, h => absurd h (by simp)

theorem strip_forallTel : ∀ (k : Nat) (Δ : List VExpr) (b : VExpr), k ≤ Δ.length →
    restore.strip k (forallTel Δ b) = (Δ.take k, forallTel (Δ.drop k) b)
  | 0, Δ, b, _ => by simp [restore.strip]
  | k + 1, A :: Δ, b, h => by
    simp only [forallTel, restore.strip, List.take_succ_cons, List.drop_succ_cons]
    rw [strip_forallTel k Δ b (by simpa using h)]
  | k + 1, [], b, h => absurd h (by simp)

/-- The first `n` binders are the parameters and stay as written; the rest are restored at their depth. -/
def rtelP (Δ : List VExpr) : List VExpr := Δ.take n ++ rtel tr ar n (Δ.drop n) n

theorem rtelP_length (Δ : List VExpr) (h : n ≤ Δ.length) : (rtelP tr ar n Δ).length = Δ.length := by
  simp [rtelP, rtel_length]; omega

theorem rtel_getElem : ∀ (tel : List VExpr) (d i : Nat) (h : i < (rtel tr ar n tel d).length),
    (rtel tr ar n tel d)[i] = tr.restoreBody ar n (tel[i]'(by rwa [rtel_length] at h)) (d + i)
  | [], _, _, h => by simp [rtel] at h
  | A :: As, d, 0, _ => by simp [rtel]
  | A :: As, d, i + 1, h => by
    simp only [rtel, List.getElem_cons_succ]
    rw [rtel_getElem As (d + 1) i (by simpa [rtel_length] using h)]
    congr 1; omega

theorem rtelP_getElem (Δ : List VExpr) {m : Nat} (hn : n ≤ m) (hm : m < Δ.length)
    (h : m < (rtelP tr ar n Δ).length) :
    (rtelP tr ar n Δ)[m] = tr.restoreBody ar n Δ[m] m := by
  have hnl : n ≤ Δ.length := by omega
  have hl : (Δ.take n).length = n := List.length_take_of_le hnl
  have key : ∀ (h' : m < (Δ.take n ++ rtel tr ar n (Δ.drop n) n).length),
      (Δ.take n ++ rtel tr ar n (Δ.drop n) n)[m] = tr.restoreBody ar n Δ[m] m := by
    intro h'
    rw [List.getElem_append_right (by omega)]
    have h2 : m - (Δ.take n).length < (rtel tr ar n (Δ.drop n) n).length := by
      rw [rtel_length]; simp; omega
    rw [rtel_getElem tr ar n _ _ _ h2]
    simp only [List.getElem_drop, hl, show n + (m - n) = m by omega]
  exact key h

theorem restore_lamTel (Δ : List VExpr) (b : VExpr) (hn : n ≤ Δ.length) (hne : Δ ≠ []) :
    tr.restore ar n (lamTel Δ b) = lamTel (rtelP tr ar n Δ) (tr.restoreBody ar n b Δ.length) := by
  obtain ⟨A, Δ', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [restore, strip_lamTel n _ b hn]
  simp only [lamTel]
  have hl : n + (List.drop n (A :: Δ')).length = (A :: Δ').length := by
    simp only [List.length_drop, List.length_cons] at hn ⊢; omega
  rw [rb_lamTel, rtelP, lamTel_append, hl]

theorem restore_forallTel (Δ : List VExpr) (b : VExpr) (hn : n ≤ Δ.length) (hne : Δ ≠ []) :
    tr.restore ar n (forallTel Δ b) = forallTel (rtelP tr ar n Δ) (tr.restoreBody ar n b Δ.length) := by
  obtain ⟨A, Δ', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [restore, strip_forallTel n _ b hn]
  simp only [forallTel]
  have hl : n + (List.drop n (A :: Δ')).length = (A :: Δ').length := by
    simp only [List.length_drop, List.length_cons] at hn ⊢; omega
  rw [rb_forallTel, rtelP, forallTel_append, hl]

end Translated
end Soulgem.Spec
