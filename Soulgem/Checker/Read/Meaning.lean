module

public import Soulgem.Statement.Term
public import Soulgem.Checker.Evaluate.R
public import Soulgem.Checker.Read.Summary

/-! What names, levels and terms of the store stand for, read off the cells. A part of an entry counts only if its
number is smaller. -/

@[expose] public section

namespace Soulgem.R

def row (w : Nat) : Nat := w / 2 ^ 27 % 2 ^ 31
def left (w : Nat) : Nat := w / 2 ^ 31 % 2 ^ 31
def right (w : Nat) : Nat := w % 2 ^ 31

def items (m : Mem) (o : Nat) : List Nat := (List.range (rd m .dw o)).map fun j => rd m .dw (o + 1 + j)

def bytesOf (m : Mem) (a n : Nat) : List UInt8 := (List.range n).map fun i => .ofNat (rd m .nb (a + i))

def textOf (m : Mem) (a n : Nat) : String := (String.fromUTF8? ⟨(bytesOf m a n).toArray⟩).getD ""

def nameOf (m : Mem) (i : Nat) : Name :=
  let up := rd m .nm (4 * i + 1)
  let p := if up < i then nameOf m up else .anonymous
  if rd m .nm (4 * i) = 1 then .str p (textOf m (rd m .nm (4 * i + 2)) (rd m .nm (4 * i + 3)))
  else if rd m .nm (4 * i) = 2 then .num p (rd m .nm (4 * i + 2)) else .anonymous
termination_by i

def levelOf (m : Mem) (i : Nat) : RawLevel :=
  let w := rd m .rl i
  let a := if left w < i then levelOf m (left w) else .zero
  let b := if right w < i then levelOf m (right w) else .zero
  if i = 0 then .zero else if w / 2 ^ 62 = 0 then .succ a else if w / 2 ^ 62 = 1 then .param (nameOf m (left w))
  else if w / 2 ^ 62 = 2 then .max a b else .imax a b
termination_by i

def longOf (m : Mem) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rd m .ld a + 2 ^ 32 * longOf m (a + 1) n

def letCell (m : Mem) (t j : Nat) : Nat := rd m (if t < 2 ^ 30 then .lt else .wt) (row (rd m .nd t) * 3 + j)
def projCell (m : Mem) (t j : Nat) : Nat := rd m (if t < 2 ^ 30 then .jt else .jw) (row (rd m .nd t) * 3 + j)

def leafOf (m : Mem) (w : Nat) : Tree :=
  if w / 2 ^ 58 = 48 then .bvar (row w)
  else if w / 2 ^ 58 = 49 then .sort (levelOf m (row w))
  else if w / 2 ^ 58 = 50 then .const (nameOf m (row w)) ((items m (w % 2 ^ 27)).map (levelOf m))
  else if w / 2 ^ 58 = 53 then .lit (.nat (if w % 2 ^ 27 = 0 then row w else longOf m (row w) (w % 2 ^ 27)))
  else if w / 2 ^ 58 = 54 then .lit (.str (textOf m (row w) (w % 2 ^ 27)))
  else .lit (.bytes (bytesOf m (row w) (w % 2 ^ 27)))

def treeOf (m : Mem) (t : Nat) : Tree :=
  let w := rd m .nd t
  let sub := fun i => if i < t then treeOf m i else .bvar 0
  if w / 2 ^ 62 = 0 then .app (sub (left w)) (sub (right w))
  else if w / 2 ^ 62 = 1 then .lam (sub (left w)) (sub (right w))
  else if w / 2 ^ 62 = 2 then .pi (sub (left w)) (sub (right w))
  else if w / 2 ^ 58 = 51 then .letE (sub (letCell m t 0)) (sub (letCell m t 1)) (sub (letCell m t 2))
  else if w / 2 ^ 58 = 52 then .proj (nameOf m (projCell m t 0)) (projCell m t 1) (sub (projCell m t 2))
  else leafOf m w
termination_by t

abbrev lastName (m : Mem) : Nat := rd m .gl 144
abbrev levelCount (m : Mem) : Nat := rd m .gl 35

def _root_.Soulgem.RawLevel.depth : RawLevel → Nat
  | .zero => 0
  | .param _ => 1
  | .succ l => l.depth + 1
  | .max a b | .imax a b => Nat.max a.depth b.depth

/-- The greatest depth of the level of a sort. -/
def SORT : Nat := 254

/-- The sum of column `xb` up to the name `n`. -/
def sumX (m : Mem) : Nat → Nat
  | 0 => rd m .xb 0
  | j + 1 => sumX m j + rd m .xb (j + 1)

/-- What the bounds of the names may add up to: with `SORT` and 5 for the end this is 1,000,000. -/
def ROOM : Nat := 999741

def LeafOk (m : Mem) (w : Nat) : Prop := w / 2 ^ 58 < 56 ∧ (w / 2 ^ 58 = 49 → row w < levelCount m ∧ (levelOf m (row w)).depth ≤ SORT) ∧
  (w / 2 ^ 58 = 50 → row w ≤ lastName m ∧ ∀ i ∈ items m (w % 2 ^ 27), i < levelCount m ∧ (levelOf m i).depth ≤ rd m .xb (row w) + 1) ∧
  (w / 2 ^ 58 = 54 → (String.fromUTF8? ⟨(bytesOf m (row w) (w % 2 ^ 27)).toArray⟩).isSome)

inductive Wf (m : Mem) : Nat → Prop
  | pair {t} : Noted (rd m .mk t) (treeOf m t) → rd m .nd t / 2 ^ 62 < 3 → left (rd m .nd t) < t → right (rd m .nd t) < t → Wf m (left (rd m .nd t)) →
      Wf m (right (rd m .nd t)) → Wf m t
  | letE {t} : Noted (rd m .mk t) (treeOf m t) → rd m .nd t / 2 ^ 58 = 51 → (∀ j < 3, letCell m t j < t) → (∀ j < 3, Wf m (letCell m t j)) → Wf m t
  | proj {t} : Noted (rd m .mk t) (treeOf m t) → rd m .nd t / 2 ^ 58 = 52 → projCell m t 0 ≤ lastName m → projCell m t 2 < t → Wf m (projCell m t 2) →
      Wf m t
  | leaf {t} : Noted (rd m .mk t) (treeOf m t) → rd m .nd t / 2 ^ 62 = 3 → rd m .nd t / 2 ^ 58 ≠ 51 → rd m .nd t / 2 ^ 58 ≠ 52 →
      LeafOk m (rd m .nd t) → Wf m t

theorem Wf.note {m : Mem} {t : Nat} (h : Wf m t) : Noted (rd m .mk t) (treeOf m t) := by cases h <;> assumption

theorem Wf.closed {m : Mem} {t : Nat} (W : Wf m t) (s : rd m .mk t % 2 ^ 31 = 0) (j : Nat) : ¬ (treeOf m t).reads j := fun hj => by
  obtain ⟨_, a, -, -⟩ := W.note
  have b : ∀ i < 31, (rd m .mk t).testBit i = false := fun i hi => by
    have := Nat.testBit_mod_two_pow (rd m .mk t) 31 i
    rw [s, Nat.zero_testBit, decide_eq_true hi, Bool.true_and] at this; exact this.symm
  have := ((a (b 30 (by decide)) j).mp hj)
  rw [b j (by omega)] at this; exact absurd this.2 (by simp)

variable {m m' : Mem}

theorem tree_app {t : Nat} (h : rd m .nd t / 2 ^ 62 = 0) (ha : left (rd m .nd t) < t)
    (hb : right (rd m .nd t) < t) :
    treeOf m t = .app (treeOf m (left (rd m .nd t))) (treeOf m (right (rd m .nd t))) := by
  rw [treeOf]; dsimp only; rw [ite_eq_left h, ite_eq_left ha, ite_eq_left hb]

theorem tree_lam {t : Nat} (h : rd m .nd t / 2 ^ 62 = 1) (ha : left (rd m .nd t) < t)
    (hb : right (rd m .nd t) < t) :
    treeOf m t = .lam (treeOf m (left (rd m .nd t))) (treeOf m (right (rd m .nd t))) := by
  rw [treeOf]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left ha, ite_eq_left hb]

theorem tree_pi {t : Nat} (h : rd m .nd t / 2 ^ 62 = 2) (ha : left (rd m .nd t) < t)
    (hb : right (rd m .nd t) < t) :
    treeOf m t = .pi (treeOf m (left (rd m .nd t))) (treeOf m (right (rd m .nd t))) := by
  rw [treeOf]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, ite_eq_left ha, ite_eq_left hb]

theorem tree_let {t : Nat} (h : rd m .nd t / 2 ^ 58 = 51) (h0 : letCell m t 0 < t) (h1 : letCell m t 1 < t)
    (h2 : letCell m t 2 < t) :
    treeOf m t = .letE (treeOf m (letCell m t 0)) (treeOf m (letCell m t 1)) (treeOf m (letCell m t 2)) := by
  rw [treeOf]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, ite_eq_left h0, ite_eq_left h1, ite_eq_left h2]

theorem tree_proj {t : Nat} (h : rd m .nd t / 2 ^ 58 = 52) (hc : projCell m t 2 < t) :
    treeOf m t = .proj (nameOf m (projCell m t 0)) (projCell m t 1) (treeOf m (projCell m t 2)) := by
  rw [treeOf]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, ite_eq_left hc]

theorem tree_leaf {t : Nat} (h : rd m .nd t / 2 ^ 62 = 3) (h1 : rd m .nd t / 2 ^ 58 ≠ 51)
    (h2 : rd m .nd t / 2 ^ 58 ≠ 52) : treeOf m t = leafOf m (rd m .nd t) := by
  rw [treeOf]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]

def meaningCols : List Col := [.dw, .nb, .nm, .ld, .lt, .jt, .xb]
def tableCols : List Col := .dp :: .rl :: meaningCols
def fileCounters : List Nat := [35, 36, 144, 145, 146, 147, 148, 149]

structure Fixes (m m' : Mem) : Prop where
  col : ∀ c ∈ meaningCols, ∀ i, rd m' c i = rd m c i
  last : lastName m' = lastName m
  rl : ∀ i < levelCount m, rd m' .rl i = rd m .rl i
  dp : ∀ i < levelCount m, rd m' .dp i = rd m .dp i
  more : levelCount m ≤ levelCount m'

theorem Fixes.of (h : ∀ c ∈ tableCols, ∀ i, rd m' c i = rd m c i) (g : ∀ i ∈ fileCounters, rd m' .gl i = rd m .gl i) : Fixes m m' :=
  ⟨fun c hc => h c (.tail _ (.tail _ hc)), g 144 (by decide), fun i _ => h .rl (by decide) i, fun i _ => h .dp (by decide) i, Nat.le_of_eq (g 35 (by decide)).symm⟩

theorem Fixes.name (h : Fixes m m') (i : Nat) : nameOf m' i = nameOf m i := by
  have t : ∀ a n, textOf m' a n = textOf m a n := fun a n => by
    simp only [textOf, bytesOf, h.col .nb (by decide)]
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have e : ∀ j, (if j < i then nameOf m' j else Lean.Name.anonymous) = if j < i then nameOf m j else .anonymous :=
      fun j => by split <;> [exact ih _ ‹_›; rfl]
    rw [nameOf, nameOf]
    simp only [h.col .nm (by decide), t, e]

theorem Fixes.level (h : Fixes m m') {i : Nat} (hi : i < levelCount m) : levelOf m' i = levelOf m i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have e : ∀ j, (if j < i then levelOf m' j else RawLevel.zero) = if j < i then levelOf m j else .zero :=
      fun j => by split <;> [exact ih _ ‹_› (by omega); rfl]
    rw [levelOf, levelOf]
    simp only [h.rl i hi, h.name, e]

theorem Fixes.leaf (h : Fixes m m') {w : Nat} (hw : LeafOk m w) : leafOf m' w = leafOf m w := by
  have l : ∀ n a, longOf m' a n = longOf m a n := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro a; simp only [longOf, h.col .ld (by decide), ih]
  simp only [leafOf, items, textOf, bytesOf, h.col .dw (by decide), h.col .nb (by decide), h.name, l]
  by_cases k1 : w / 2 ^ 58 = 49
  · rw [h.level (hw.2.1 k1).1]; simp only [k1, Nat.reduceEqDiff, ite_true, ite_false]
  by_cases k2 : w / 2 ^ 58 = 50
  · have := (hw.2.2.1 k2).2
    simp only [k2, Nat.reduceEqDiff, ite_true, ite_false]
    exact congrArg _ (List.map_congr_left fun i hi => h.level (this i hi).1)
  · simp only [k1, k2, ite_false]

def SameCells (m m' : Mem) (i : Nat) : Prop :=
  (rd m' .nd i = rd m .nd i ∧ rd m' .mk i = rd m .mk i) ∧ (rd m .nd i / 2 ^ 58 = 51 → ∀ j < 3, letCell m' i j = letCell m i j) ∧
    (rd m .nd i / 2 ^ 58 = 52 → ∀ j < 3, projCell m' i j = projCell m i j)

theorem Fixes.tree (h : Fixes m m') {t : Nat} (w : Wf m t) (ht : ∀ i ≤ t, SameCells m m' i) : treeOf m' t = treeOf m t := by
  induction w with
  | @pair t _ h1 h2 h3 _ _ i1 i2 =>
    have e := (ht t (Nat.le_refl _)).1.1
    have i1 := i1 fun i hi => ht i (by omega)
    have i2 := i2 fun i hi => ht i (by omega)
    obtain k | k | k : rd m .nd t / 2 ^ 62 = 0 ∨ rd m .nd t / 2 ^ 62 = 1 ∨ rd m .nd t / 2 ^ 62 = 2 := by omega
    · rw [tree_app k h2 h3, tree_app (by rw [e]; exact k) (by rw [e]; exact h2) (by rw [e]; exact h3), e, i1, i2]
    · rw [tree_lam k h2 h3, tree_lam (by rw [e]; exact k) (by rw [e]; exact h2) (by rw [e]; exact h3), e, i1, i2]
    · rw [tree_pi k h2 h3, tree_pi (by rw [e]; exact k) (by rw [e]; exact h2) (by rw [e]; exact h3), e, i1, i2]
  | @letE t _ h1 h2 _ i1 =>
    obtain ⟨⟨e, _⟩, e1, _⟩ := ht t (Nat.le_refl _)
    have e1 := e1 h1
    have i1 := fun j hj => i1 j hj fun i hi => ht i (by have := h2 j hj; omega)
    rw [tree_let h1 (h2 0 (by decide)) (h2 1 (by decide)) (h2 2 (by decide)), tree_let (by rw [e]; exact h1)
      (by rw [e1 0 (by decide)]; exact h2 0 (by decide)) (by rw [e1 1 (by decide)]; exact h2 1 (by decide)) (by rw [e1 2 (by decide)]; exact h2 2 (by decide)),
      e1 0 (by decide), e1 1 (by decide), e1 2 (by decide), i1 0 (by decide), i1 1 (by decide), i1 2 (by decide)]
  | @proj t _ h1 h2 h3 _ i1 =>
    obtain ⟨⟨e, _⟩, _, e1⟩ := ht t (Nat.le_refl _)
    have e1 := e1 h1
    rw [tree_proj h1 h3, tree_proj (by rw [e]; exact h1) (by rw [e1 2 (by decide)]; exact h3), e1 0 (by decide), e1 1 (by decide), e1 2 (by decide),
      h.name, i1 fun i hi => ht i (by omega)]
  | @leaf t _ h1 h2 h3 hw =>
    have e := (ht t (Nat.le_refl _)).1.1
    rw [tree_leaf h1 h2 h3, tree_leaf (by rw [e]; exact h1) (by rw [e]; exact h2) (by rw [e]; exact h3), e, h.leaf hw]

theorem tree_same (h : ∀ c ∈ [Col.nd, .wt, .jw, .gl] ++ tableCols, ∀ i, rd m' c i = rd m c i) (t : Nat) : treeOf m' t = treeOf m t := by
  have F : Fixes m m' := .of (fun c hc => h c ((by decide : ∀ c ∈ tableCols, c ∈ [Col.nd, .wt, .jw, .gl] ++ tableCols) c hc)) fun i _ => h .gl (by decide) i
  have lv : levelOf m' = levelOf m := funext fun i => by
    induction i using Nat.strongRecOn with
    | _ i ih =>
      have e : ∀ j, (if j < i then levelOf m' j else RawLevel.zero) = if j < i then levelOf m j else .zero :=
        fun j => by split <;> [exact ih _ ‹_›; rfl]
      rw [levelOf, levelOf]
      simp only [h .rl (by decide), F.name, e]
  have ln : ∀ n a, longOf m' a n = longOf m a n := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro a; simp only [longOf, h .ld (by decide), ih]
  have lf : ∀ w, leafOf m' w = leafOf m w := fun w => by
    simp only [leafOf, items, textOf, bytesOf, h .dw (by decide), h .nb (by decide), F.name, lv, ln]
  have l : ∀ i j, letCell m' i j = letCell m i j := fun i j => by simp only [letCell, h .nd (by decide)]; split <;> exact h _ (by decide) _
  have p : ∀ i j, projCell m' i j = projCell m i j := fun i j => by simp only [projCell, h .nd (by decide)]; split <;> exact h _ (by decide) _
  induction t using Nat.strongRecOn with
  | _ t ih =>
    have e : ∀ j, (if j < t then treeOf m' j else Tree.bvar 0) = if j < t then treeOf m j else .bvar 0 :=
      fun j => by split <;> [exact ih _ ‹_›; rfl]
    rw [treeOf, treeOf]
    simp only [h .nd (by decide), F.name, lf, e, l, p]

theorem Fixes.leafOk (h : Fixes m m') {w : Nat} (h4 : LeafOk m w) : LeafOk m' w := by
  have g1 : rd m' .gl 144 = rd m .gl 144 := h.last
  have g2 := h.more
  simp only [LeafOk, items, bytesOf, lastName, g1, h.col .dw (by decide), h.col .nb (by decide), h.col .xb (by decide)] at h4 ⊢
  have lv {i d : Nat} (q : i < levelCount m ∧ (levelOf m i).depth ≤ d) : i < levelCount m' ∧ (levelOf m' i).depth ≤ d :=
    ⟨Nat.lt_of_lt_of_le q.1 g2, by rw [h.level q.1]; exact q.2⟩
  exact ⟨h4.1, fun k => lv (h4.2.1 k), fun k => ⟨(h4.2.2.1 k).1, fun i hi => lv ((h4.2.2.1 k).2 i hi)⟩, h4.2.2.2⟩

theorem Fixes.wf (h : Fixes m m') {t : Nat} (w : Wf m t) (ht : ∀ i ≤ t, SameCells m m' i) : Wf m' t := by
  have g1 : rd m' .gl 144 = rd m .gl 144 := h.last
  have g2 := h.more
  have n : ∀ {t}, Wf m t → (∀ i ≤ t, SameCells m m' i) → Noted (rd m' .mk t) (treeOf m' t) :=
    fun w ht => by rw [h.tree w ht, (ht _ (Nat.le_refl _)).1.2]; exact w.note
  induction w with
  | @pair t hn h1 h2 h3 w1 w2 i1 i2 =>
    have hn := n (.pair hn h1 h2 h3 w1 w2) ht
    have e := (ht t (Nat.le_refl _)).1.1
    rw [← e] at h1 h2 h3 i1 i2
    exact .pair hn h1 h2 h3 (i1 fun i hi => ht i (by omega)) (i2 fun i hi => ht i (by omega))
  | @letE t hn h1 h2 w1 i1 =>
    have hn := n (.letE hn h1 h2 w1) ht
    obtain ⟨⟨e, _⟩, e1, _⟩ := ht t (Nat.le_refl _)
    refine .letE hn (e ▸ h1) (fun j hj => by rw [e1 h1 j hj]; exact h2 j hj) fun j hj => ?_
    rw [e1 h1 j hj]; exact i1 j hj fun i hi => ht i (by have := h2 j hj; omega)
  | @proj t hn h1 h2 h3 w1 i1 =>
    have hn := n (.proj hn h1 h2 h3 w1) ht
    obtain ⟨⟨e, _⟩, _, e1⟩ := ht t (Nat.le_refl _)
    refine .proj hn (e ▸ h1) (by rw [e1 h1 0 (by decide), lastName, g1]; exact h2) (by rw [e1 h1 2 (by decide)]; exact h3) ?_
    rw [e1 h1 2 (by decide)]; exact i1 fun i hi => ht i (by omega)
  | @leaf t hn h1 h2 h3 h4 =>
    have hn := n (.leaf hn h1 h2 h3 h4) ht
    have e := (ht t (Nat.le_refl _)).1.1
    exact .leaf hn (e ▸ h1) (e ▸ h2) (e ▸ h3) (e ▸ h.leafOk h4)

theorem depth_le {i d : Nat} (h1 : rd m .rl i / 2 ^ 62 = 1 → 1 ≤ d) (h0 : rd m .rl i / 2 ^ 62 = 0 → left (rd m .rl i) < i ∧ (levelOf m (left (rd m .rl i))).depth < d)
    (h2 : 2 ≤ rd m .rl i / 2 ^ 62 → (left (rd m .rl i) < i ∧ (levelOf m (left (rd m .rl i))).depth ≤ d) ∧ right (rd m .rl i) < i ∧ (levelOf m (right (rd m .rl i))).depth ≤ d) :
    (levelOf m i).depth ≤ d := by
  rw [levelOf]; dsimp only
  split
  · exact Nat.zero_le _
  split
  · rw [ite_eq_left (h0 ‹_›).1]; exact (h0 ‹_›).2
  split
  · exact h1 ‹_›
  have h := h2 (by omega)
  rw [ite_eq_left h.1.1, ite_eq_left h.2.1]
  split <;> exact Nat.max_le.mpr ⟨h.1.2, h.2.2⟩

/-- The table of depths bounds the depth of each level. -/
def Deep (m : Mem) : Prop := ∀ i < levelCount m, (levelOf m i).depth ≤ rd m .dp i

theorem Fixes.deep (h : Fixes m m') (e : levelCount m' = levelCount m) (D : Deep m) : Deep m' := fun i hi => by
  rw [e] at hi; rw [h.level hi, h.dp i hi]; exact D i hi

structure Reps (m : Mem) (t : Nat) (T : Tree) : Prop where
  tree : treeOf m t = T
  wf : Wf m t

theorem Fixes.reps (h : Fixes m m') {t : Nat} {T : Tree} (r : Reps m t T) (ht : ∀ i ≤ t, SameCells m m' i) : Reps m' t T :=
  ⟨(h.tree r.wf ht).trans r.tree, h.wf r.wf ht⟩

theorem Fixes.cells_low (h : Fixes m m') {i : Nat} (hi : i < 2 ^ 30) (e : rd m' .nd i = rd m .nd i ∧ rd m' .mk i = rd m .mk i) :
    SameCells m m' i :=
  ⟨e, fun _ j _ => by simp only [letCell, e.1, ite_eq_left hi, h.col .lt (by decide)],
    fun _ j _ => by simp only [projCell, e.1, ite_eq_left hi, h.col .jt (by decide)]⟩

theorem reps_let {t a b e : Nat} {X Y Z : Tree} (note : Noted (rd m .mk t) (.letE X Y Z)) (h : rd m .nd t / 2 ^ 58 = 51) (h0 : letCell m t 0 = a)
    (h1 : letCell m t 1 = b) (h2 : letCell m t 2 = e) (ha : a < t) (hb : b < t) (he : e < t) (hX : Reps m a X)
    (hY : Reps m b Y) (hZ : Reps m e Z) : Reps m t (.letE X Y Z) := by
  subst h0 h1 h2
  have T : treeOf m t = .letE X Y Z := by rw [tree_let h ha hb he, hX.tree, hY.tree, hZ.tree]
  refine ⟨T, .letE (T ▸ note) h ?_ ?_⟩ <;> intro j hj <;>
    match j, hj with
    | 0, _ | 1, _ | 2, _ => first | assumption | exact Reps.wf ‹_›

theorem reps_proj {t n i a : Nat} {X : Tree} (note : Noted (rd m .mk t) (.proj (nameOf m n) i X)) (h : rd m .nd t / 2 ^ 58 = 52) (h0 : projCell m t 0 = n)
    (h1 : projCell m t 1 = i) (h2 : projCell m t 2 = a) (hn : n ≤ lastName m) (ha : a < t) (hX : Reps m a X) :
    Reps m t (.proj (nameOf m n) i X) := by
  subst h0 h1 h2
  have T : treeOf m t = .proj (nameOf m (projCell m t 0)) (projCell m t 1) X := by rw [tree_proj h ha, hX.tree]
  exact ⟨T, .proj (T ▸ note) h hn ha hX.wf⟩

end Soulgem.R
