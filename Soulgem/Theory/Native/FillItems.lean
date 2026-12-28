module

public import Soulgem.Theory.Native.DutyItems
public import Soulgem.Theory.Native.RowsWOk

/-! The items and rows of a file's duties are those with markers, filled in. -/

@[expose] public section

namespace Soulgem

open Tree R

variable {σ : Nat → Tree}

theorem flatMap_same {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

def itemFill (σ : Nat → Tree) (i : Item) : Item := ⟨i.names, i.type.map (Tree.fillIn σ), i.term.fillIn σ⟩
def condFill (σ : Nat → Tree) (c : RCond) : RCond := ⟨c.op, c.a.fillIn σ, c.b.fillIn σ, c.out.fillIn σ⟩
def rowFill (σ : Nat → Tree) (r : SRow) : SRow := ⟨r.conds.map (condFill σ), r.lhs.fillIn σ, r.rhs.fillIn σ, r.argc⟩

structure RawRow where
  conds : List (Tree × Tree × Tree × Tree)
  lhs : Tree
  rhs : Tree
  argc : Nat

def rawRow (r : SRow) : RawRow := ⟨r.conds.map fun c => (.const c.op [], fn3 c.a, fn3 c.b, c.out), r.lhs, r.rhs, r.argc⟩

theorem outTy_fill {t : Tree} (h : t.sure = true) : (outTy t).fillIn σ = outTy (t.fillIn σ) := by
  cases t <;> first | rfl | cases h

theorem cod_fill {a : Tree} (h : a.sure = true) : cod (a.fillIn σ) = cod a := by
  have key : ∀ {a : Tree}, a.sure = true → (a.fillIn σ).headArgs.1 = a.headArgs.1.fillIn σ := fun {a} => by
    induction a with
    | app f x ih _ => exact ih
    | sort => exact nofun
    | _ => exact fun _ => rfl
  unfold cod
  rw [key h]
  unfold Tree.sure at h
  generalize a.headArgs.1 = t at h ⊢
  cases t <;> first | rfl | cases h

theorem fill_cod (a : Tree) : (cod a).fillIn σ = cod a := by
  rcases cod_cases a with h | h | h | h | h <;> rw [h] <;> rfl

theorem fn3_fill (hσ : ∀ i, (σ i).atoms = ∅) (t : Tree) : (fn3 t).fillIn σ = fn3 (t.fillIn σ) := by
  rw [fn3, Tree.fill_lams hσ]; rfl

theorem append_congr {α : Type} {a b c d : List α} (h : a = b) (h' : c = d) : a ++ c = b ++ d := by rw [h, h']

theorem items_fill (hσ : ∀ i, (σ i).atoms = ∅) {d : Duty} (h : d.good = true) : (d.fill σ).items = d.items.map (itemFill σ) := by
  obtain ⟨of, vars, claim⟩ := d
  have side : ∀ t A, itemFill σ (sideItem ⟨of, vars, claim⟩ t A) = sideItem ((⟨of, vars, claim⟩ : Duty).fill σ) (t.fillIn σ) (A.fillIn σ) := fun t A => by
    simp only [itemFill, sideItem, Option.map_some, Tree.fill_pis hσ, Tree.fill_lams hσ, Duty.fill]
  cases claim with
  | eq a b =>
    have h1 := cod_fill (σ := σ) (Bool.and_eq_true _ _ ▸ h).2
    simp only [Duty.items, List.map_cons, List.map_nil, side, fill_cod]
    simp only [Duty.fill, h1]
  | row es a b =>
    simp only [Duty.good, Bool.and_eq_true, List.all_eq_true] at h
    have h1 := cod_fill (σ := σ) h.1.1.1.2
    simp only [Duty.items, List.map_append, List.map_cons, List.map_nil, side, fill_cod, List.map_map, List.map_flatMap]
    simp only [Duty.fill, h1, List.length_map, List.flatMap_map]
    refine append_congr (congrArg _ (List.map_congr_left fun i _ => ?_)) (flatMap_same fun e he => ?_)
    · simp only [Function.comp_apply, itemFill, proofItem, Option.map_some, Tree.fill_pis hσ, Tree.fill_lams hσ, List.map_take]
      congr 2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases vars[3 + i]? <;> rfl
    · obtain ⟨c, x, y, e1, -, -, -, e2⟩ := callOk.ok (h.2 e he)
      obtain ⟨e1', e2'⟩ := e
      obtain rfl : e1' = _ := e1
      simp only [condItems, condOf, Tree.fillIn, List.map_cons, List.map_nil, itemFill, Option.map_some, fn3_fill hσ, Tree.fill_pis hσ,
        outTy_fill e2]
  | ty a A => simp only [Duty.items, List.map_cons, List.map_nil, side]; rfl
  | uses cs => simp only [Duty.items, List.map_map]; rfl

theorem rows_fill (hσ : ∀ i, (σ i).atoms = ∅) {d : Duty} (h : d.good = true) : (d.fill σ).rows = d.rows.map (rowFill σ) := by
  obtain ⟨of, vars, claim⟩ := d
  cases claim with
  | eq a b => simp only [Duty.rows, Duty.fill, List.map_cons, List.map_nil, rowFill, Tree.fill_lams hσ]
  | row es a b =>
    simp only [Duty.good, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Duty.rows, Duty.fill, List.map_cons, List.map_nil, rowFill, Tree.fill_lams hσ, List.length_map, List.map_map]
    congr 2
    refine List.map_congr_left fun e he => ?_
    obtain ⟨c, x, y, e1, -⟩ := callOk.ok (h.2 e he)
    obtain ⟨e1', e2'⟩ := e
    obtain rfl : e1' = _ := e1
    rfl
  | _ => rfl

theorem allItems_fill (hσ : ∀ i, (σ i).atoms = ∅) (once : Bool) : allItems σ once = (allItems markers once).map (itemFill σ) := by
  simp only [allItems, ← duties_fill hσ, List.flatMap_map, List.map_flatMap]
  exact flatMap_same fun d hd => items_fill hσ (List.all_eq_true.mp (duties_good once) d hd)

end Soulgem
