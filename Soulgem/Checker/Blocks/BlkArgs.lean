module

public import Soulgem.Checker.Blocks.BlkSpine

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

theorem argR_apps_snoc (x f a : Tree) (as : List Tree) (h : x = f.apps (as ++ [a])) : x = .app (f.apps as) a := by
  subst h; simp [Tree.apps]

theorem argR_argsAt (f : Tree) (as : List Tree) : ∀ i < as.length, (f.apps as).argR i = argsAt as i := by
  induction as using List.reverseRecOn with
  | nil => intro i h; exact absurd h (Nat.not_lt_zero _)
  | append_singleton as a ih =>
    intro i hi
    rw [argR_apps_snoc _ f a as rfl]
    simp only [List.length_append, List.length_singleton] at hi
    match i with
    | 0 => simp [Tree.argR, argsAt]
    | i + 1 =>
      have hi : i < as.length := by omega
      rw [Tree.argR, ih i hi]
      simp only [argsAt, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.getElem?_cons_succ]
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      rfl

theorem argsAt_append_low (as bs : List Tree) {i : Nat} (hi : i < bs.length) : argsAt (as ++ bs) i = argsAt bs i := by
  simp only [argsAt, List.reverse_append]
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_eq_getElem (by simpa using hi)]; rfl

theorem argsAt_append_high (as bs : List Tree) {i : Nat} (hi : bs.length ≤ i) : i < as.length + bs.length →
    argsAt (as ++ bs) i = argsAt as (i - bs.length) := by
  intro h
  simp only [argsAt, List.reverse_append]
  rw [List.getElem?_append_right (by simpa using hi), List.length_reverse, List.getElem?_eq_getElem (by simp; omega)]; rfl

theorem argsAt_map_lift (as : List Tree) (s : Nat) {i : Nat} (hi : i < as.length) : argsAt (as.map (·.lift s 0)) i = (argsAt as i).lift s 0 := by
  simp only [argsAt, ← List.map_reverse, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa using hi)]; rfl

theorem argsAt_vars {n i : Nat} (hi : i < n) : argsAt ((List.range n).map fun j => .bvar (n - 1 - j)) i = .bvar i := by
  simp only [argsAt]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map, List.getElem_range, Option.getD_some]
  congr 1; omega

theorem putAt_of {ps qs : List Name} {us ls vs : List RawLevel} {R A : Tree} {W W' : Nat → Tree}
    (hv : List.Forall₂ LevelEq (ls.map (·.subst ps us)) vs) (hW : ∀ i, R.reads i → W' i = (W i).instL ps us)
    (h : Spelt ((R.instL qs vs).put W' 0) (A.instL ps us)) : PutAt ps us qs ls R W A := by
  refine ((Tree.instL_spelt hv R).put _ 0).trans ?_
  rwa [Tree.put_congr (W := fun i => (W i).instL ps us) (W' := W') fun i hi => (hW i (Tree.reads_instL'.mp hi)).symm]

theorem at_params {f : Frm} {g : Tree} {as : List Tree} {ps : List Name} {us : List RawLevel} (hw : f.w = g.apps as) (hk : f.k = as.length) (hs : f.sh = 0)
    (hm : f.mv = 0) (h1 : f.ps₀ = ps) (h2 : f.us₀ = us) {i : Nat} (hi : i < as.length) : f.at_ i = (argsAt as i).instL ps us := by
  simp only [Frm.at_, Frm.place, Frm.cut, hm, hk, hs, h1, h2, hw, Nat.zero_div, Nat.not_lt_zero, ite_false, Nat.sub_zero, hi, ite_true, Tree.lift_zero,
    argR_argsAt g as i hi]

theorem at_types {f : Frm} {g : Tree} {as : List Tree} {n : Nat} {ps : List Name} {us : List RawLevel} (hw : f.w = g.apps as) (hk : f.k = as.length)
    (hs : f.sh = n) (hm : f.mv = n * 2 ^ 16) (h1 : f.ps₀ = ps) (h2 : f.us₀ = us) {i : Nat} (hi : i < n + as.length) :
    f.at_ i = (argsAt (as.map (·.lift n 0) ++ (List.range n).map fun j => .bvar (n - 1 - j)) i).instL ps us := by
  have c1 : n * 2 ^ 16 / 2 ^ 16 = n := by omega
  have c2 : n * 2 ^ 16 % 2 ^ 16 = 0 := by omega
  simp only [Frm.at_, Frm.place, Frm.cut, Frm.gap, hm, hk, hs, h1, h2, hw, c1, c2]
  split
  · next h => rw [argsAt_append_low _ _ (by simpa using h), argsAt_vars h]; rfl
  · next h =>
    have h' : i - n < as.length := by omega
    rw [argsAt_append_high _ _ (by simp; omega) (by simp; omega), List.length_map, List.length_range, argsAt_map_lift _ _ h', Tree.lift_instL,
      argR_argsAt g as _ h', ite_eq_left h']

end Soulgem.R.Blk
