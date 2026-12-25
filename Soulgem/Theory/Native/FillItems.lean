module

public import Soulgem.Theory.Native.FillDuties
public import Soulgem.Theory.Native.RowsWOk

/-! The items and rows of a file's duties are those with markers, filled in. -/

@[expose] public section

namespace Soulgem

open Metalean Tree R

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

theorem outTy_fill (t : Tree) (h : t.fillIn σ = t) : (outTy t).fillIn σ = outTy (t.fillIn σ) := by
  rw [h]; unfold outTy; split <;> rfl

theorem fn3_fill (hσ : ∀ i, (σ i).atoms = ∅) (t : Tree) : (fn3 t).fillIn σ = fn3 (t.fillIn σ) := by
  rw [fn3, Tree.fill_lams hσ]; rfl

structure Duty.Steady (σ : Nat → Tree) (d : Duty) : Prop where
  head : match d.claim with
    | .eq a _ | .row _ a _ => cod (a.fillIn σ) = cod a
    | _ => True
  outs : match d.claim with
    | .row es _ _ => ∀ e ∈ es, (∃ c a b, e.1 = op₂ c a b) ∧ e.2.fillIn σ = e.2
    | _ => True

theorem append_congr {α : Type} {a b c d : List α} (h : a = b) (h' : c = d) : a ++ c = b ++ d := by rw [h, h']

theorem items_fill (hσ : ∀ i, (σ i).atoms = ∅) {d : Duty} (h : d.Steady σ) : (d.fill σ).items = d.items.map (itemFill σ) := by
  obtain ⟨of, vars, claim⟩ := d
  have side : ∀ t A, itemFill σ (sideItem ⟨of, vars, claim⟩ t A) = sideItem ((⟨of, vars, claim⟩ : Duty).fill σ) (t.fillIn σ) (A.fillIn σ) := fun t A => by
    simp only [itemFill, sideItem, Option.map_some, Tree.fill_pis hσ, Tree.fill_lams hσ, Duty.fill]
  obtain ⟨h1, h2⟩ := h
  cases claim with
  | eq a b =>
    simp only [Duty.items, List.map_cons, List.map_nil, side, Tree.fill_cod]
    simp only [Duty.fill, show cod (a.fillIn σ) = cod a from h1]
  | row es a b =>
    simp only [Duty.items, List.map_append, List.map_cons, List.map_nil, side, Tree.fill_cod, List.map_map, List.map_flatMap]
    simp only [Duty.fill, show cod (a.fillIn σ) = cod a from h1, List.length_map, List.flatMap_map]
    refine append_congr (congrArg _ (List.map_congr_left fun i _ => ?_)) (flatMap_same fun e he => ?_)
    · simp only [Function.comp_apply, itemFill, proofItem, Option.map_some, Tree.fill_pis hσ, Tree.fill_lams hσ, List.map_take]
      congr 2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases vars[3 + i]? <;> rfl
    · obtain ⟨⟨c, x, y, e1⟩, e2⟩ := h2 e he
      obtain ⟨e1', e2'⟩ := e
      obtain rfl : e1' = _ := e1
      simp only [condItems, condOf, Tree.fillIn, List.map_cons, List.map_nil, itemFill, Option.map_some, fn3_fill hσ, Tree.fill_pis hσ,
        outTy_fill _ e2]
  | ty a A => simp only [Duty.items, List.map_cons, List.map_nil, side]; rfl
  | uses cs => simp only [Duty.items, List.map_map]; rfl

theorem rows_fill (hσ : ∀ i, (σ i).atoms = ∅) {d : Duty} (h : d.Steady σ) : (d.fill σ).rows = d.rows.map (rowFill σ) := by
  obtain ⟨of, vars, claim⟩ := d
  obtain ⟨h1, h2⟩ := h
  cases claim with
  | eq a b => simp only [Duty.rows, Duty.fill, List.map_cons, List.map_nil, rowFill, Tree.fill_lams hσ]
  | row es a b =>
    simp only [Duty.rows, Duty.fill, List.map_cons, List.map_nil, rowFill, Tree.fill_lams hσ, List.length_map, List.map_map]
    congr 2
    refine List.map_congr_left fun e he => ?_
    obtain ⟨⟨c, x, y, e1⟩, e2⟩ := h2 e he
    obtain ⟨e1', e2'⟩ := e
    obtain rfl : e1' = _ := e1
    rfl
  | _ => rfl

theorem term_head (j : Fn) : ∃ c us, (term markers j).headArgs.1 = .const c us := by
  cases j <;> exact ⟨_, _, rfl⟩

theorem spine_sub {s : Nat × Tree → Tree} {a : Tree} {c : Name} {us} (h : a.headArgs.1 = .const c us) : (a.sub s).headArgs.1 = .const c us := by
  induction a with
  | app f x ih _ => exact ih h
  | const => exact h
  | _ => cases h

theorem duties_steady (hσ : ∀ i, (σ i).atoms = ∅) (once : Bool) : ∀ d ∈ duties markers once, d.Steady σ := by
  have plain : ∀ (d : Duty), d.fill σ = d → (∀ es a b, d.claim ≠ .row es a b) → d.Steady σ := fun d h hr => by
    obtain ⟨of, vars, claim⟩ := d
    cases claim with
    | eq a b => exact ⟨by have := congrArg Duty.claim h; simp only [Duty.fill, DutyClaim.eq.injEq] at this; simp only [this.1], trivial⟩
    | row es a b => exact absurd rfl (hr es a b)
    | _ => exact ⟨trivial, trivial⟩
  have fixed : ∀ (ds : List Duty), ds.map (Duty.fill σ) = ds → (∀ d ∈ ds, ∀ es a b, d.claim ≠ .row es a b) → ∀ d ∈ ds, d.Steady σ := fun ds h hr d hd => by
    refine plain d ?_ (hr d hd)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    have := congrArg (·[k]?) h
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] using this
  intro d hd
  simp only [duties, List.mem_append] at hd
  rcases hd with ((((((((hd | hd) | hd) | hd) | hd) | hd) | hd) | hd) | hd) | hd
  · exact fixed baseDuties rfl (by simp [baseDuties]) d hd
  · obtain ⟨j, -, hd⟩ := List.mem_flatMap.mp hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨trivial, trivial⟩
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hd
      refine ⟨?_, fun e he => ?_⟩
      · obtain ⟨c, us, h⟩ := term_head r.fn
        exact Tree.cod_fill (c := c) (us := us) (spine_sub h)
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp he
        exact ⟨⟨_, _, _, rfl⟩, e.out_fill⟩
  · exact fixed (testDuties true) rfl (by simp [testDuties]) d hd
  · exact fixed (testDuties false) rfl (by simp [testDuties]) d hd
  · exact fixed byteDuties rfl (by simp [byteDuties, listDuties]) d hd
  · exact fixed sizeDuties rfl (by simp [sizeDuties]) d hd
  · exact fixed getDuties rfl (by simp [getDuties]) d hd
  · cases once
    · exact fixed (arrayDuties false) rfl (by simp [arrayDuties]) d hd
    · exact fixed (arrayDuties true) rfl (by simp [arrayDuties]) d hd
  · exact fixed strDuties rfl (by simp [strDuties, listDuties]) d hd
  · simp only [charDuties, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (rfl | rfl) | hd
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hd
      refine ⟨rfl, fun e he => ?_⟩
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp he
      exact ⟨⟨_, _, _, rfl⟩, e.out_fill⟩

theorem allItems_fill (hσ : ∀ i, (σ i).atoms = ∅) (once : Bool) : allItems (holesOf σ) once = (allItems markers once).map (itemFill σ) := by
  simp only [allItems, ← duties_fill hσ, List.flatMap_map, List.map_flatMap]
  exact flatMap_same fun d hd => items_fill hσ (duties_steady hσ once d hd)

theorem allRows_fill (hσ : ∀ i, (σ i).atoms = ∅) (once : Bool) : allRows (holesOf σ) once = (allRows markers once).map (rowFill σ) := by
  simp only [allRows, ← duties_fill hσ, List.flatMap_map, List.map_flatMap]
  exact flatMap_same fun d hd => rows_fill hσ (duties_steady hσ once d hd)

end Soulgem
