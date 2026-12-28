module

public import Soulgem.Theory.Native.NatTable
public import Soulgem.Theory.Native.DutyFact

/-! The duties of a file are those with markers for the file's own parts, filled in. -/

@[expose] public section

namespace Soulgem

open Tree R

namespace Tree

variable {σ : Nat → Tree}

theorem abs_plain {n : Nat} {t : Tree} (h : t.atoms = ∅) (d : Nat) : abs n d t = t :=
  hom_eq (Φ := fun k => abs n (d + k)) (Ψ := fun _ t => t) t (fun _ _ _ => rfl) fun _ x hx => by rw [h] at hx; exact hx.elim

theorem fill_sub (hσ : ∀ i, (σ i).atoms = ∅) {s s' : Nat × Tree → Tree} (h : ∀ k A, (s (k, A)).fillIn σ = s' (k, A.fillIn σ)) (t : Tree) :
    (t.sub s).fillIn σ = (t.fillIn σ).sub s' := by
  induction t with
  | atom k A => exact h k A
  | sort l => simp only [sub, fillIn]; split <;> [exact (sub_closed (hσ _)).symm; rfl]
  | _ => simp only [sub, fillIn, *]

theorem fill_abs (hσ : ∀ i, (σ i).atoms = ∅) (n : Nat) (t : Tree) : ∀ d, (abs n d t).fillIn σ = abs n d (t.fillIn σ) := by
  induction t with
  | sort l => intro d; simp only [abs, fillIn]; split <;> [exact (abs_plain (hσ _) d).symm; rfl]
  | _ => intro d; simp only [abs, fillIn, *]

theorem fill_lams (hσ : ∀ i, (σ i).atoms = ∅) (Ts : List Tree) (t : Tree) : ∀ n, (lams n Ts t).fillIn σ = lams n (Ts.map (fillIn σ)) (t.fillIn σ) := by
  induction Ts with
  | nil => exact fun n => fill_abs hσ n t 0
  | cons T Ts ih => intro n; simp only [lams, fillIn, List.map_cons, fill_abs hσ, ih]

theorem fill_pis (hσ : ∀ i, (σ i).atoms = ∅) (Ts : List Tree) (t : Tree) : ∀ n, (pis n Ts t).fillIn σ = pis n (Ts.map (fillIn σ)) (t.fillIn σ) := by
  induction Ts with
  | nil => exact fun n => fill_abs hσ n t 0
  | cons T Ts ih => intro n; simp only [pis, fillIn, List.map_cons, fill_abs hσ, ih]

theorem fill_at (as : List Tree) (k : Nat) (A : Tree) : (at_ as (k, A)).fillIn σ = at_ (as.map (fillIn σ)) (k, A.fillIn σ) := by
  simp only [at_, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases as[k]? <;> rfl

theorem fill_list (A : Tree) (as : List Tree) : (list A as).fillIn σ = list (A.fillIn σ) (as.map (fillIn σ)) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [list, List.map_cons, ← ih]; rfl

end Tree

def markers : Holes := marker

def Duty.fill (σ : Nat → Tree) (d : Duty) : Duty where
  of := d.of
  vars := d.vars.map (Tree.fillIn σ)
  claim := match d.claim with
    | .eq a b => .eq (a.fillIn σ) (b.fillIn σ)
    | .row es a b => .row (es.map fun e => (e.1.fillIn σ, e.2.fillIn σ)) (a.fillIn σ) (b.fillIn σ)
    | .ty a A => .ty (a.fillIn σ) (A.fillIn σ)
    | .uses cs => .uses cs

variable {σ : Nat → Tree}

theorem term_fill (j : Fn) : (term markers j).fillIn σ = term σ j := by
  cases j with
  | bitGo o => cases o <;> rfl
  | bit o => cases o <;> rfl
  | _ => rfl

theorem RT.fill (hσ : ∀ i, (σ i).atoms = ∅) {T T' : Nat → Tree} (hT : ∀ i, (T i).fillIn σ = T' i) (t : RT) :
    (t.tree (term markers) T).fillIn σ = t.tree (term σ) T' := by
  induction t with
  | var i | num n | zero => rfl
  | succ t ih => simp only [RT.tree, Tree.fillIn, ih]
  | call j a b c p q h1 h2 h3 =>
    simp only [RT.tree]; rw [← term_fill (σ := σ) j]
    refine Eq.trans (Tree.fill_sub hσ (fun k A => ?_) _) rfl
    rw [Tree.fill_at]; simp only [List.map_cons, List.map_nil, h1, h2, h3, Tree.fillIn, hT]

theorem NRow.types_fill (hσ : ∀ i, (σ i).atoms = ∅) (r : NRow) : (r.types (markers 0) (term markers)).map (Tree.fillIn σ) = r.types (σ 0) (term σ) := by
  have h := fun t => RT.fill (T := fun _ => .sort .zero) (T' := fun _ => .sort .zero) hσ (fun _ => rfl) t
  simp only [NRow.types, List.map_append, List.map_map]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  simp only [Function.comp_apply, Tree.fillIn, h]
  rfl

theorem NRow.fill_tree (hσ : ∀ i, (σ i).atoms = ∅) (r : NRow) (t : RT) :
    (r.tree (markers 0) (term markers) t).fillIn σ = r.tree (σ 0) (term σ) t := by
  refine RT.fill hσ (fun i => ?_) t
  rw [← r.types_fill hσ]
  exact Tree.fill_at _ i nat

theorem Cmp.out_fill (e : Cmp) : e.out.fillIn σ = e.out := by
  unfold Cmp.out; split <;> [rfl; (cases e.val == 1 <;> rfl)]

theorem rowDuties_fill (hσ : ∀ i, (σ i).atoms = ∅) (j : Fn) : (rowDuties markers j).map (Duty.fill σ) = rowDuties σ j := by
  simp only [rowDuties, List.map_cons, List.map_map]
  refine congrArg _ (List.map_congr_left fun r _ => ?_)
  simp only [Function.comp_apply, Duty.fill, r.types_fill hσ, r.fill_tree hσ, NRow.equs, List.map_map]
  congr 2
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, Tree.fillIn, r.fill_tree hσ, e.out_fill]

theorem charDuties_fill (hσ : ∀ i, (σ i).atoms = ∅) : (charDuties markers).map (Duty.fill σ) = charDuties σ := by
  have h : ∀ t, (numTree markers t).fillIn σ = numTree σ t :=
    RT.fill (T := fun _ => .sort .zero) (T' := fun _ => .sort .zero) hσ fun _ => rfl
  simp only [charDuties, List.map_append, List.map_map]
  refine Eq.trans (congrArg (HAppend.hAppend (List.map (Duty.fill σ) _)) (List.map_congr_left fun r _ => ?_)) rfl
  simp only [Function.comp_apply, Duty.fill, CharRow.equs, List.map_map, Tree.fill_list]
  congr 2
  · refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, Tree.fillIn, h, e.out_fill]
  · refine congrArg _ (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, Tree.fillIn, h]

theorem duties_fill (hσ : ∀ i, (σ i).atoms = ∅) (once : Bool) : (duties markers once).map (Duty.fill σ) = duties σ once := by
  have a : (arrayDuties once).map (Duty.fill σ) = arrayDuties once := by cases once <;> rfl
  simp only [duties, List.map_append, List.map_flatMap, rowDuties_fill hσ, charDuties_fill hσ, a]
  rfl

end Soulgem
