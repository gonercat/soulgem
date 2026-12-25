module

public import Soulgem.Theory.Native.NatLayout
public import Soulgem.Theory.Native.FillItems
public import Soulgem.Theory.Native.NativeOk

/-! The tables of a file's duties, and the items and rows that they stand for. -/

@[expose] public section

namespace Soulgem.R

open Lean (Name)
open Soulgem.Tree

variable {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G : Ghost} {l : Loc} {σ : Nat → Tree}

/-- Item: type or 0, term, `4 * place + count` of its names in `pairs` (0: as the item before). -/
structure Tab where
  ents : List Ent
  bytes : List Nat
  pairs : List (Nat × Nat)
  items : List (Nat × Nat × Nat)
  rows : List (Nat × Nat × Nat × Nat × Nat)

def Tab.append (T U : Tab) : Tab :=
  ⟨T.ents ++ U.ents, T.bytes ++ U.bytes, T.pairs ++ U.pairs, T.items ++ U.items, T.rows ++ U.rows⟩

namespace Tab
variable (T : Tab)

def term (a : Nat) : Option Tree := match meanAt T.ents a with
  | .tree t => some t
  | _ => none

def cellAt (j : Nat) : Nat := match T.pairs[j / 2]? with
  | some x => if j % 2 = 0 then x.1 else x.2
  | none => 0

def constAt (j : Nat) : Option Name := match T.term (T.cellAt j) with
  | some (.const c _) => some c
  | _ => none

def namesFrom (s : Nat) : Nat → Option (List Name)
  | 0 => some []
  | k + 1 => match T.constAt s, namesFrom (s + 1) k with
    | some c, some cs => some (c :: cs)
    | _, _ => none

def itemsFrom : Option (List Name) → List (Nat × Nat × Nat) → Option (List Item)
  | _, [] => some []
  | prev, (a, t, g) :: xs =>
    match (if g % 4 = 0 then prev else T.namesFrom (g / 4) (g % 4)), T.term t, (if a = 0 then some none else (T.term a).map some) with
    | some cs, some tt, some A => (itemsFrom (some cs) xs).map (⟨cs, A, tt⟩ :: ·)
    | _, _, _ => none

def condsFrom (s : Nat) : Nat → Option (List (Tree × Tree × Tree × Tree))
  | 0 => some []
  | k + 1 => match T.term (T.cellAt s), T.term (T.cellAt (s + 1)), T.term (T.cellAt (s + 2)), T.term (T.cellAt (s + 3)), condsFrom (s + 4) k with
    | some o, some a, some b, some c, some l => some ((o, a, b, c) :: l)
    | _, _, _, _, _ => none

def rowsFrom : List (Nat × Nat × Nat × Nat × Nat) → Option (List RawRow)
  | [] => some []
  | (a, b, c, s, k) :: xs => match T.condsFrom s k, T.term a, T.term b, rowsFrom xs with
    | some l, some x, some y, some r => some (⟨l, x, y, c⟩ :: r)
    | _, _, _, _ => none

def pairWord (x : Nat × Nat) : Nat := x.1 * 2 ^ 16 + x.2
def itemWord (x : Nat × Nat × Nat) : Nat := x.1 * 2 ^ 20 + x.2.1 * 2 ^ 8 + x.2.2
def rowWord (x : Nat × Nat × Nat × Nat × Nat) : Nat := x.1 * 2 ^ 16 + x.2.1
def condWord (x : Nat × Nat × Nat × Nat × Nat) : Nat := x.2.2.2.1 * 2 ^ 8 + x.2.2.1 * 2 ^ 4 + x.2.2.2.2

def pairBase : Nat := 2 ^ 31 + 3 * 2 ^ 14
def itemBase : Nat := 2 ^ 31 + 4 * 2 ^ 14
def rowBase : Nat := 2 ^ 31 + 5 * 2 ^ 14
def condBase : Nat := 2 ^ 31 + 6 * 2 ^ 14
/-- From here on the loader leaves for each item the cell where its list of names to open begins. -/
def hopBase : Nat := 2 ^ 31 + 7 * 2 ^ 14

def cells (U : Tab) : List (Nat × List Nat) :=
  [(entBase + U.ents.length, T.ents.map Ent.code), (byteBase + U.bytes.length, T.bytes), (pairBase + U.pairs.length, T.pairs.map pairWord),
   (itemBase + U.items.length, T.items.map itemWord), (rowBase + U.rows.length, T.rows.map rowWord), (condBase + U.rows.length, T.rows.map condWord)]

def isAnon : Option Ent → Bool
  | some .anon => true
  | _ => false

def fits : Bool :=
  decide (T.ents.length ≤ 2 ^ 12) && decide (T.bytes.length ≤ 2 ^ 14) && decide (T.pairs.length ≤ 2 ^ 10) && decide (T.items.length ≤ 2 ^ 10) &&
  decide (T.rows.length ≤ 2 ^ 8) && fitsAll T.bytes T.ents 0 && T.bytes.all (fun w => decide (w < 2 ^ 32)) &&
  T.pairs.all (fun x => decide (x.1 < T.ents.length ∧ x.2 < T.ents.length)) &&
  T.items.all (fun x => decide (x.1 < T.ents.length ∧ x.2.1 < T.ents.length ∧ x.2.2 < 2 ^ 8 ∧ x.2.2 / 4 + x.2.2 % 4 ≤ 2 * T.pairs.length)) &&
  T.rows.all (fun x => decide (x.1 < T.ents.length ∧ x.2.1 < T.ents.length ∧ x.2.2.1 < 2 ^ 4 ∧ x.2.2.2.2 < 2 ^ 4 ∧
    x.2.2.2.1 + 4 * x.2.2.2.2 ≤ 2 * T.pairs.length)) &&
  isAnon T.ents[0]?

structure Lies (m : Mem) : Prop where
  ents : TabAt m entBase (T.ents.map Ent.code)
  bytes : TabAt m byteBase T.bytes
  pairs : TabAt m pairBase (T.pairs.map pairWord)
  items : TabAt m itemBase (T.items.map itemWord)
  rows : TabAt m rowBase (T.rows.map rowWord)
  conds : TabAt m condBase (T.rows.map condWord)

end Tab

def hintE (e : Exp) : Exp := L .st (#hintBase ⊞ e)

def itemCells : List Exp :=
  let w : Exp := L .st (#Tab.itemBase ⊞ &1);
  [hintE (.shr 20 w) ⊞ #1 ⊟ .shr 63 (.shr 20 w ⊟ #1), hintE (.low 12 (.shr 8 w)), &14 ⊞ .shr 2 (.low 8 w), .low 2 w, L .st (#Tab.hopBase ⊞ &1)]

def rowCells : List Exp :=
  let w : Exp := L .st (#Tab.rowBase ⊞ &1)
  let c : Exp := L .st (#Tab.condBase ⊞ &1);
  [hintE (.shr 16 w), hintE (.low 16 w), .low 4 (.shr 4 c), .low 4 c, &14 ⊞ .shr 8 c]

def pairCells : List Exp :=
  let w : Exp := L .st (#Tab.pairBase ⊞ &1);
  [hintE (.shr 16 w), hintE (.low 16 w)]

def layP (ni nr np : Nat) : Stmt :=
  13 ≔ &12 ⊞ #(ni * 5) ;; 14 ≔ &13 ⊞ #(nr * 5) ;; 15 ≔ &14 ⊞ #(np * 2) ;;
  blockP ni 12 itemCells ;; blockP nr 13 rowCells ;; blockP np 14 pairCells

structure Laid (T : Tab) (h : Nat → Nat) (m : Mem) (s : Nat) : Prop where
  item : ∀ k (hk : k < T.items.length), rd m .st (s + k * 5) = (if T.items[k].1 = 0 then 0 else h T.items[k].1 + 1) ∧
    rd m .st (s + k * 5 + 1) = h T.items[k].2.1 ∧
    rd m .st (s + k * 5 + 2) = s + T.items.length * 5 + T.rows.length * 5 + T.items[k].2.2 / 4 ∧ rd m .st (s + k * 5 + 3) = T.items[k].2.2 % 4
  row : ∀ k (hk : k < T.rows.length), rd m .st (s + T.items.length * 5 + k * 5) = h T.rows[k].1 ∧
    rd m .st (s + T.items.length * 5 + k * 5 + 1) = h T.rows[k].2.1 ∧ rd m .st (s + T.items.length * 5 + k * 5 + 2) = T.rows[k].2.2.1 ∧
    rd m .st (s + T.items.length * 5 + k * 5 + 3) = T.rows[k].2.2.2.2 ∧
    rd m .st (s + T.items.length * 5 + k * 5 + 4) = s + T.items.length * 5 + T.rows.length * 5 + T.rows[k].2.2.2.1
  pair : ∀ j < 2 * T.pairs.length, rd m .st (s + T.items.length * 5 + T.rows.length * 5 + j) = h (T.cellAt j)

def itemVal (h : Nat → Nat) (d hop : Nat) (x : Nat × Nat × Nat) : Nat → Nat
  | 0 => if x.1 = 0 then 0 else h x.1 + 1
  | 1 => h x.2.1
  | 2 => d + x.2.2 / 4
  | 3 => x.2.2 % 4
  | _ => hop

def rowVal (h : Nat → Nat) (d : Nat) (x : Nat × Nat × Nat × Nat × Nat) : Nat → Nat
  | 0 => h x.1
  | 1 => h x.2.1
  | 2 => x.2.2.1
  | 3 => x.2.2.2.2
  | _ => d + x.2.2.2.1

def pairVal (h : Nat → Nat) (x : Nat × Nat) : Nat → Nat
  | 0 => h x.1
  | _ => h x.2

theorem lay_ok {T : Tab} (hf : T.fits = true) (hT : T.Lies m) (h0 : hintOf m 0 = 0) (hh : ∀ x ∈ T.items, x.1 ≠ 0 → hintOf m x.1 < 2 ^ 32 - 1) {s : Nat}
    (l12 : l 12 = s) (hs : s + 2 ^ 14 ≤ 2 ^ 31)
    {Q : Mem → Loc → Prop} (hQ : ∀ m' l', Within m m' s (s + T.items.length * 5 + T.rows.length * 5 + T.pairs.length * 2) →
      Laid T (hintOf m) m' s → l' 0 = l 0 → l' 12 = s → l' 13 = s + T.items.length * 5 →
      l' 15 = s + T.items.length * 5 + T.rows.length * 5 + T.pairs.length * 2 → (∀ y, 16 ≤ y → l' y = l y) → Q m' l') :
    wp P (fun _ => True) n (layP T.items.length T.rows.length T.pairs.length) Q m l := by
  simp only [Tab.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩, f9⟩, f10⟩, f11⟩ := hf
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))
  generalize hl0 : R.set (R.set (R.set l 13 _) 14 _) 15 _ = l₀
  have a0 : l₀ 0 = l 0 := by subst hl0; rfl
  have a12 : l₀ 12 = s := by subst hl0; exact l12
  have a13 : l₀ 13 = s + T.items.length * 5 := by
    subst hl0; simp only [set, Exp.eval, Nat.reduceEqDiff, ite_true, ite_false, l12]; omega
  have a14 : l₀ 14 = s + T.items.length * 5 + T.rows.length * 5 := by
    subst hl0; simp only [set, Exp.eval, Nat.reduceEqDiff, ite_true, ite_false, l12]; omega
  have a15 : l₀ 15 = s + T.items.length * 5 + T.rows.length * 5 + T.pairs.length * 2 := by
    subst hl0; simp only [set, Exp.eval, Nat.reduceEqDiff, ite_true, ite_false, l12]; omega
  have a16 : ∀ y, 16 ≤ y → l₀ y = l y := fun y hy => by
    subst hl0; simp only [set, show ¬ y = 13 by omega, show ¬ y = 14 by omega, show ¬ y = 15 by omega, ite_false]
  generalize he : s + T.items.length * 5 + T.rows.length * 5 + T.pairs.length * 2 = e at *
  have high : ∀ {m'}, Within m m' s e → ∀ i, 2 ^ 31 ≤ i → i < 2 ^ 32 → rd m' .st i = rd m .st i := fun h i h1 h2 => h.2 i h2 (.inr (by omega))
  have hintE_eval : ∀ {m'} {v : Loc} {x : Exp}, Within m m' s e → x.eval m' v < T.ents.length → (hintE x).eval m' v = hintOf m (x.eval m' v) :=
    fun {m' v x} h hx => by
      show rd m' .st ((hintBase + x.eval m' v) % 2 ^ 64) = _
      rw [rd_wrap]; exact high h _ (by unfold hintBase; omega) (by unfold hintBase; omega)
  refine wp_seq (block_ok (m := m) (s := s) (e := e) (f := fun k => itemVal (hintOf m) (s + T.items.length * 5 + T.rows.length * 5) (rd m .st (Tab.hopBase + k)) (T.items.getD k default)) (by decide) (by omega) (by rw [a12]; show s + _ * 5 ≤ e; omega) (by omega) (by omega) (.refl ..) ?_ ?_)
  · intro m' v hm hv hk j hj
    have hx := f9 _ (List.getElem_mem hk)
    have hb := hh _ (List.getElem_mem hk)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    have hw : (L .st (#Tab.itemBase ⊞ &1)).eval m' v = Tab.itemWord T.items[v 1] := by
      show rd m' .st ((Tab.itemBase + v 1) % 2 ^ 64) = _
      rw [rd_wrap, high hm _ (by unfold Tab.itemBase; omega) (by unfold Tab.itemBase; omega), hT.items _ (by rw [List.length_map]; exact hk), List.getElem_map]
    generalize T.items[v 1] = x at *
    obtain ⟨x1, x2, x3⟩ := x
    simp only [Tab.itemWord] at hx hw
    have h14 : v 14 = s + T.items.length * 5 + T.rows.length * 5 := (hv 14 (by decide)).trans a14
    match j, hj with
    | 0, _ =>
      have e1 : (Exp.shr 20 (L .st (#Tab.itemBase ⊞ &1))).eval m' v = x1 := by
        show (L .st (#Tab.itemBase ⊞ &1)).eval m' v / 2 ^ 20 = x1; rw [hw]; omega
      have e2 := hintE_eval hm (x := .shr 20 (L .st (#Tab.itemBase ⊞ &1))) (by rw [e1]; exact hx.1)
      rw [e1] at e2
      show (((hintE (.shr 20 (L .st (#Tab.itemBase ⊞ &1)))).eval m' v + 1) % 2 ^ 64 + 2 ^ 64 -
        ((Exp.shr 20 (L .st (#Tab.itemBase ⊞ &1))).eval m' v + 2 ^ 64 - 1) % 2 ^ 64 / 2 ^ 63) % 2 ^ 64 % 2 ^ 32 = if x1 = 0 then 0 else hintOf m x1 + 1
      rw [e1, e2]
      split
      · next h => subst h; rw [h0]
      · next h => have := hb h; dsimp only at this; omega
    | 1, _ =>
      have e1 : (Exp.low 12 (.shr 8 (L .st (#Tab.itemBase ⊞ &1)))).eval m' v = x2 := by
        show (L .st (#Tab.itemBase ⊞ &1)).eval m' v / 2 ^ 8 % 2 ^ 12 = x2; rw [hw]; omega
      have e2 := hintE_eval hm (x := .low 12 (.shr 8 (L .st (#Tab.itemBase ⊞ &1)))) (by rw [e1]; exact hx.2.1)
      rw [e1] at e2
      exact (congrArg (· % 2 ^ 32) e2).trans (Nat.mod_eq_of_lt (st_lt ..))
    | 2, _ =>
      show (v 14 + (L .st (#Tab.itemBase ⊞ &1)).eval m' v % 2 ^ 8 / 2 ^ 2) % 2 ^ 64 % 2 ^ 32 = s + T.items.length * 5 + T.rows.length * 5 + x3 / 4
      rw [hw, h14]; omega
    | 3, _ =>
      show (L .st (#Tab.itemBase ⊞ &1)).eval m' v % 2 ^ 2 % 2 ^ 32 = x3 % 4
      rw [hw]; omega
    | 4, _ =>
      show rd m' .st ((Tab.hopBase + v 1) % 2 ^ 64) % 2 ^ 32 = _
      rw [rd_wrap, high hm _ (by unfold Tab.hopBase; omega) (by unfold Tab.hopBase; omega)]
      exact Nat.mod_eq_of_lt (st_lt ..)
  intro m₁ l₁ w₁ _ v₁ z₁ c₁
  rw [a12] at c₁
  refine wp_seq (block_ok (m := m) (s := s) (e := e) (f := fun k => rowVal (hintOf m) (s + T.items.length * 5 + T.rows.length * 5) (T.rows.getD k default)) (by decide) (by omega)
      (by rw [v₁ 13 (by decide), a13]; show s + _ + _ * 5 ≤ e; omega) (by rw [v₁ 13 (by decide), a13]; omega) (by omega) w₁ ?_ ?_)
  · intro m' v hm hv hk j hj
    have hx := f10 _ (List.getElem_mem hk)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    have hw : (L .st (#Tab.rowBase ⊞ &1)).eval m' v = Tab.rowWord T.rows[v 1] := by
      show rd m' .st ((Tab.rowBase + v 1) % 2 ^ 64) = _
      rw [rd_wrap, high hm _ (by unfold Tab.rowBase; omega) (by unfold Tab.rowBase; omega), hT.rows _ (by rw [List.length_map]; exact hk), List.getElem_map]
    have hc : (L .st (#Tab.condBase ⊞ &1)).eval m' v = Tab.condWord T.rows[v 1] := by
      show rd m' .st ((Tab.condBase + v 1) % 2 ^ 64) = _
      rw [rd_wrap, high hm _ (by unfold Tab.condBase; omega) (by unfold Tab.condBase; omega), hT.conds _ (by rw [List.length_map]; exact hk), List.getElem_map]
    generalize T.rows[v 1] = x at *
    obtain ⟨x1, x2, x3, x4, x5⟩ := x
    simp only [Tab.rowWord, Tab.condWord] at hx hw hc
    have h14 : v 14 = s + T.items.length * 5 + T.rows.length * 5 := (hv 14 (by decide)).trans ((v₁ 14 (by decide)).trans a14)
    match j, hj with
    | 0, _ =>
      have e1 : (Exp.shr 16 (L .st (#Tab.rowBase ⊞ &1))).eval m' v = x1 := by
        show (L .st (#Tab.rowBase ⊞ &1)).eval m' v / 2 ^ 16 = x1; rw [hw]; omega
      have e2 := hintE_eval hm (x := .shr 16 (L .st (#Tab.rowBase ⊞ &1))) (by rw [e1]; exact hx.1)
      rw [e1] at e2
      exact (congrArg (· % 2 ^ 32) e2).trans (Nat.mod_eq_of_lt (st_lt ..))
    | 1, _ =>
      have e1 : (Exp.low 16 (L .st (#Tab.rowBase ⊞ &1))).eval m' v = x2 := by
        show (L .st (#Tab.rowBase ⊞ &1)).eval m' v % 2 ^ 16 = x2; rw [hw]; omega
      have e2 := hintE_eval hm (x := .low 16 (L .st (#Tab.rowBase ⊞ &1))) (by rw [e1]; exact hx.2.1)
      rw [e1] at e2
      exact (congrArg (· % 2 ^ 32) e2).trans (Nat.mod_eq_of_lt (st_lt ..))
    | 2, _ =>
      show (L .st (#Tab.condBase ⊞ &1)).eval m' v / 2 ^ 4 % 2 ^ 4 % 2 ^ 32 = x3
      rw [hc]; omega
    | 3, _ =>
      show (L .st (#Tab.condBase ⊞ &1)).eval m' v % 2 ^ 4 % 2 ^ 32 = x5
      rw [hc]; omega
    | 4, _ =>
      show (v 14 + (L .st (#Tab.condBase ⊞ &1)).eval m' v / 2 ^ 8) % 2 ^ 64 % 2 ^ 32 = s + T.items.length * 5 + T.rows.length * 5 + x4
      rw [hc, h14]; omega
  intro m₂ l₂ w₂ d₂ v₂ z₂ c₂
  rw [v₁ 13 (by decide), a13] at c₂ d₂
  refine block_ok (m := m) (s := s) (e := e) (f := fun k => pairVal (hintOf m) (T.pairs.getD k default)) (by decide) (by omega)
      (by rw [v₂ 14 (by decide), v₁ 14 (by decide), a14]; show s + _ + _ + _ * 2 ≤ e; omega) (by rw [v₂ 14 (by decide), v₁ 14 (by decide), a14]; omega) (by omega) w₂ ?_ ?_
  · intro m' v hm hv hk j hj
    have hx := f8 _ (List.getElem_mem hk)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    have hw : (L .st (#Tab.pairBase ⊞ &1)).eval m' v = Tab.pairWord T.pairs[v 1] := by
      show rd m' .st ((Tab.pairBase + v 1) % 2 ^ 64) = _
      rw [rd_wrap, high hm _ (by unfold Tab.pairBase; omega) (by unfold Tab.pairBase; omega), hT.pairs _ (by rw [List.length_map]; exact hk), List.getElem_map]
    generalize T.pairs[v 1] = x at *
    obtain ⟨x1, x2⟩ := x
    simp only [Tab.pairWord] at hx hw
    match j, hj with
    | 0, _ =>
      have e1 : (Exp.shr 16 (L .st (#Tab.pairBase ⊞ &1))).eval m' v = x1 := by
        show (L .st (#Tab.pairBase ⊞ &1)).eval m' v / 2 ^ 16 = x1; rw [hw]; omega
      have e2 := hintE_eval hm (x := .shr 16 (L .st (#Tab.pairBase ⊞ &1))) (by rw [e1]; exact hx.1)
      rw [e1] at e2
      exact (congrArg (· % 2 ^ 32) e2).trans (Nat.mod_eq_of_lt (st_lt ..))
    | 1, _ =>
      have e1 : (Exp.low 16 (L .st (#Tab.pairBase ⊞ &1))).eval m' v = x2 := by
        show (L .st (#Tab.pairBase ⊞ &1)).eval m' v % 2 ^ 16 = x2; rw [hw]; omega
      have e2 := hintE_eval hm (x := .low 16 (L .st (#Tab.pairBase ⊞ &1))) (by rw [e1]; exact hx.2)
      rw [e1] at e2
      exact (congrArg (· % 2 ^ 32) e2).trans (Nat.mod_eq_of_lt (st_lt ..))
  intro m₃ l₃ w₃ d₃ v₃ z₃ c₃
  rw [v₂ 14 (by decide), v₁ 14 (by decide), a14] at c₃ d₃
  have vv : ∀ y, 12 ≤ y → l₃ y = l₀ y := fun y hy => (v₃ y hy).trans ((v₂ y hy).trans (v₁ y hy))
  refine hQ m₃ l₃ w₃ ⟨fun k hk => ?_, fun k hk => ?_, fun j hj => ?_⟩ (z₃.trans (z₂.trans (z₁.trans a0))) ((vv 12 (by decide)).trans a12)
    ((vv 13 (by decide)).trans a13) ((vv 15 (by decide)).trans a15) fun y hy => (vv y (by omega)).trans (a16 y hy)
  · have c : ∀ j < 5, rd m₃ .st (s + k * 5 + j) = rd m₁ .st (s + k * 5 + j) := fun j hj =>
      (d₃.2 _ (by omega) (.inl (by omega))).trans (d₂.2 _ (by omega) (.inl (by omega)))
    have c' := fun j (hj : j < 5) => (c j hj).trans (c₁ k hk j hj)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at c'
    exact ⟨c' 0 (by decide), c' 1 (by decide), c' 2 (by decide), c' 3 (by decide)⟩
  · have c : ∀ j < 5, rd m₃ .st (s + T.items.length * 5 + k * 5 + j) = rd m₂ .st (s + T.items.length * 5 + k * 5 + j) := fun j hj =>
      d₃.2 _ (by omega) (.inl (by omega))
    have c' := fun j (hj : j < 5) => (c j hj).trans (c₂ k hk j hj)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at c'
    exact ⟨c' 0 (by decide), c' 1 (by decide), c' 2 (by decide), c' 3 (by decide), c' 4 (by decide)⟩
  · have hk : j / 2 < T.pairs.length := by omega
    have c := c₃ (j / 2) hk (j % 2) (Nat.mod_lt j (show 0 < 2 by decide))
    rw [show s + T.items.length * 5 + T.rows.length * 5 + j / 2 * pairCells.length + j % 2 = s + T.items.length * 5 + T.rows.length * 5 + j by
      show _ + j / 2 * 2 + j % 2 = _; omega] at c
    rw [c]
    simp only [Tab.cellAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] <;> rfl

end Soulgem.R
