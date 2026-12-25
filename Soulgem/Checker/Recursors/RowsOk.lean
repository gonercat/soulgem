module

public import Soulgem.Checker.Recursors.RowMean
public import Soulgem.Checker.Recursors.RowProg
public import Soulgem.Checker.Evaluate.Spec
public import Soulgem.Checker.Recursors.RowLits

/-! The program of the rows of reduction leaves right rows. -/

@[expose] public section

namespace Soulgem.GateR.Red

open R R.Rows

variable {M m m' : Mem} {w : Nat → Tree} {ds : List Decl} {f : File} {Φ : Table} {P : Fn → Stmt} {n : Nat} {l : Loc}
  {Q : Mem → Loc → Prop}

/-- Only rows of reduction differ. -/
structure Same (M m : Mem) : Prop where
  eq : ∀ c, c ≠ .rr → c ≠ .ru → ∀ i, rd m c i = rd M c i

namespace Same
variable (S : Same M m)
include S
theorem gc (v k : Nat) : rd m .gc ((v * 2 ^ 4 % 2 ^ 64 + k) % 2 ^ 64) = gcAt M v k :=
  (S.eq _ (by decide) (by decide) _).trans (rd_congr _ (by omega))
theorem gd (v k : Nat) : rd m .gd ((v * 2 ^ 3 % 2 ^ 64 + k) % 2 ^ 64) = gdAt M v k :=
  (S.eq _ (by decide) (by decide) _).trans (rd_congr _ (by omega))
theorem gd' (v k : Nat) : rd m .gd (((v + 1) % 2 ^ 64 * 2 ^ 3 % 2 ^ 64 + k) % 2 ^ 64) = gdAt M (v + 1) k :=
  (S.eq _ (by decide) (by decide) _).trans (rd_congr _ (by omega))
theorem gr (v k : Nat) : rd m .gr ((v * 2 ^ 2 % 2 ^ 64 + k) % 2 ^ 64) = grAt M v k :=
  (S.eq _ (by decide) (by decide) _).trans (rd_congr _ (by omega))
theorem nd (i : Nat) : rd m .nd i = rd M .nd i := S.eq _ (by decide) (by decide) i
theorem mask (i : Nat) : rd m .mk i = rd M .mk i := S.eq _ (by decide) (by decide) i
theorem rl (i : Nat) : rd m .rl i = rd M .rl i := S.eq _ (by decide) (by decide) i
theorem ci (i : Nat) : rd m .ci i = rd M .ci i := S.eq _ (by decide) (by decide) i
theorem ck (i : Nat) : rd m .ck i = rd M .ck i := S.eq _ (by decide) (by decide) i
theorem cp (i : Nat) : rd m .cp i = rd M .cp i := S.eq _ (by decide) (by decide) i
theorem gl (i : Nat) : rd m .gl i = rd M .gl i := S.eq _ (by decide) (by decide) i
end Same

theorem rr_rd (m : Mem) (v k : Nat) : rd m .rr (((v + 1) % 2 ^ 64 * 2 ^ 2 % 2 ^ 64 + k) % 2 ^ 64) = cellR m v k := rd_congr _ (by omega)
theorem ru_rd (m : Mem) (v k : Nat) : rd m .ru ((v * 2 ^ 2 % 2 ^ 64 + k) % 2 ^ 64) = cellU m v k := rd_congr _ (by omega)

theorem wr_congr (m : Mem) (c : Col) {i i' : Nat} (v : Nat) (h : i % 2 ^ 32 = i' % 2 ^ 32) : wr m c i v = wr m c i' v := by
  unfold wr; rw [h]
theorem wr_rr (m : Mem) (j k v : Nat) : wr m .rr (((j + 1) % 2 ^ 64 * 2 ^ 2 % 2 ^ 64 + k) % 2 ^ 64) v = wr m .rr (4 * (j + 1) + k) v :=
  wr_congr _ _ _ (by omega)
theorem wr_ru (m : Mem) (x k v : Nat) : wr m .ru ((x * 2 ^ 2 % 2 ^ 64 + k) % 2 ^ 64) v = wr m .ru (4 * x + k) v :=
  wr_congr _ _ _ (by omega)

theorem cellR_wr {j j' k k' : Nat} (hj : j < 2 ^ 28) (hj' : j' < 2 ^ 28) (hk : k < 4) (hk' : k' < 4) (v : Nat) :
    cellR (wr m .rr (4 * (j + 1) + k) v) j' k' = if j' = j ∧ k' = k then v % 2 ^ 32 else cellR m j' k' := by
  rw [cellR, rd_wr]
  by_cases c : j' = j ∧ k' = k
  · obtain ⟨rfl, rfl⟩ := c; simp [Col.size]
  · rw [ite_eq_right c, ite_eq_right (by omega)]

theorem cellU_wr {x x' k k' : Nat} (hx : 4 * x + k < 2 ^ 32) (hx' : 4 * x' + k' < 2 ^ 32) (v : Nat) :
    cellU (wr m .ru (4 * x + k) v) x' k' = if 4 * x' + k' = 4 * x + k then v % 2 ^ 32 else cellU m x' k' := by
  rw [cellU, rd_wr]
  by_cases c : 4 * x' + k' = 4 * x + k
  · simp [c, Col.size]
  · rw [ite_eq_right c, ite_eq_right (by omega)]

theorem cellU_rr (i v x k : Nat) : cellU (wr m .rr i v) x k = cellU m x k := rd_wr_col (by decide) ..
theorem cellR_ru (i v j k : Nat) : cellR (wr m .ru i v) j k = cellR m j k := rd_wr_col (by decide) ..

theorem flag_iff {j b : Nat} : flag M j b = true ↔ gcAt M j 10 / 2 ^ b % 2 ^ 1 = 1 := by
  simp [flag, Nat.testBit_eq_decide_div_mod_eq]

/-- Expressions of the program are read off. -/
macro "ev" S:term loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [gcE, gdE, grE, rrI, ruI, bitE, shutE, topE, tagE, fnE, idxE, Exp.eval,
  Cnd.holds, R.set, Nat.reduceEqDiff, Nat.succ_ne_zero, ite_true, ite_false, ($S).gc, ($S).gd, ($S).gd', ($S).gr, ($S).nd, ($S).mask, ($S).rl, ($S).ci, ($S).ck,
  ($S).cp, ($S).gl, rr_rd, ru_rd, wr_rr, wr_ru] $[$loc]?)

theorem set_ne {l : Loc} {x y v : Nat} (h : y ≠ x) : R.set l x v y = l y := ite_eq_right h

/-- Locals are read past assignments to others, and cells past stores into others. -/
macro "past" : tactic => `(tactic| simp (disch := omega) only [set_ne])
macro "cells" : tactic => `(tactic| simp (disch := omega) only [cellR_wr, cellU_wr, cellU_rr, cellR_ru, ite_eq_left, ite_eq_right, ite_true, ite_false, and_true, true_and,
  Nat.mod_eq_of_lt, Nat.zero_mod])

theorem pred_succ {a : Nat} (h : a + 1 < 2 ^ 64) : (a + 1 + 2 ^ 64 - 1) % 2 ^ 64 = a := by omega

/-! ### What a step of the program may write -/

/-- Beside the row of constant `j` and the rules from `x` on, nothing differs. -/
structure Only (m m' : Mem) (j x : Nat) : Prop where
  cols : ∀ c, c ≠ .rr → c ≠ .ru → ∀ i, rd m' c i = rd m c i
  first : ∀ i < 4, rd m' .rr i = rd m .rr i
  rr : ∀ j' < 2 ^ 28, j' ≠ j → ∀ k < 4, cellR m' j' k = cellR m j' k
  ru : ∀ x' k, 4 * x' + k < 4 * x → cellU m' x' k = cellU m x' k

theorem Only.refl (m : Mem) (j x : Nat) : Only m m j x := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Only.same {j x : Nat} (o : Only m m' j x) (S : Same M m) : Same M m' :=
  ⟨fun c h1 h2 i => (o.cols c h1 h2 i).trans (S.eq c h1 h2 i)⟩

theorem Only.wrR {j x k : Nat} (o : Only m m' j x) (hj : j < 2 ^ 28) (hk : k < 4) (v : Nat) :
    Only m (wr m' .rr (4 * (j + 1) + k) v) j x where
  cols c h1 h2 i := (rd_wr_col h1 ..).trans (o.cols c h1 h2 i)
  first i hi := (rd_wr_ne _ _ _ (by omega)).trans (o.first i hi)
  rr j' h1 h2 k' h3 := by rw [cellR_wr hj h1 hk h3, ite_eq_right (by omega)]; exact o.rr j' h1 h2 k' h3
  ru x' k' h := (cellU_rr ..).trans (o.ru x' k' h)

theorem Only.wrU {j x y k : Nat} (o : Only m m' j x) (h : x ≤ y) (hy : 4 * y + k < 2 ^ 32) (v : Nat) :
    Only m (wr m' .ru (4 * y + k) v) j x where
  cols c h1 h2 i := (rd_wr_col h2 ..).trans (o.cols c h1 h2 i)
  first i hi := (rd_wr_col (by decide) ..).trans (o.first i hi)
  rr j' h1 h2 k' h3 := (cellR_ru ..).trans (o.rr j' h1 h2 k' h3)
  ru x' k' h' := by rw [cellU_wr hy (by omega), ite_eq_right (by omega)]; exact o.ru x' k' h'

/-- A rule, and the row of a constant, written cell by cell. -/
abbrev rule4 (m : Mem) (x a b c d : Nat) : Mem :=
  wr (wr (wr (wr m .ru (4 * x + 0) a) .ru (4 * x + 1) b) .ru (4 * x + 2) c) .ru (4 * x + 3) d
abbrev row4 (m : Mem) (j a b c d : Nat) : Mem :=
  wr (wr (wr (wr m .rr (4 * (j + 1) + 1) b) .rr (4 * (j + 1) + 2) c) .rr (4 * (j + 1) + 3) d) .rr (4 * (j + 1) + 0) a

section
variable {x y j k a b c d : Nat}

theorem rule4_at (hx : x < 2 ^ 28) : cellU (rule4 m x a b c d) x 0 = a % 2 ^ 32 ∧ cellU (rule4 m x a b c d) x 1 = b % 2 ^ 32 ∧
    cellU (rule4 m x a b c d) x 2 = c % 2 ^ 32 ∧ cellU (rule4 m x a b c d) x 3 = d % 2 ^ 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cells

theorem rule4_ne (hx : x < 2 ^ 28) (hy : 4 * y + k < 2 ^ 32) (h : 4 * y + k < 4 * x ∨ 4 * x + 4 ≤ 4 * y + k) :
    cellU (rule4 m x a b c d) y k = cellU m y k := by
  cells

theorem rule4_rr (i : Nat) : rd (rule4 m x a b c d) .rr i = rd m .rr i := by
  simp only [rule4]
  rw [rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide)]

theorem Only.rule4 {x₀ : Nat} (o : Only m m' j x₀) (h : x₀ ≤ x) (hx : x < 2 ^ 28) : Only m (rule4 m' x a b c d) j x₀ :=
  (((o.wrU h (by omega) _).wrU h (by omega) _).wrU h (by omega) _).wrU h (by omega) _

theorem Only.row4 (o : Only m m' j x) (hj : j < 2 ^ 28) : Only m (row4 m' j a b c d) j x :=
  (((o.wrR hj (by decide) _).wrR hj (by decide) _).wrR hj (by decide) _).wrR hj (by decide) _

theorem row4_at (hj : j < 2 ^ 28) : cellR (row4 m j a b c d) j 0 = a % 2 ^ 32 ∧ cellR (row4 m j a b c d) j 1 = b % 2 ^ 32 ∧
    cellR (row4 m j a b c d) j 2 = c % 2 ^ 32 ∧ cellR (row4 m j a b c d) j 3 = d % 2 ^ 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cells

theorem row4_ru (x k : Nat) : cellU (row4 m j a b c d) x k = cellU m x k := by cells

end

/-- The rows of the constants below `j` are filled; the next rule is `x`. -/
structure Part (M m : Mem) (j x : Nat) : Prop where
  same : Same M m
  first : ∀ i < 4, rd m .rr i = 0
  room : x ≤ 2 ^ 28
  fresh : ∀ j' < constCount M, j ≤ j' → ∀ k < 4, cellR m j' k = 0
  rows : ∀ j' < j, RowOf M m x j'
  owned : ∀ y < 2 ^ 30, cellU m y 0 ≠ 0 → y < x ∧ ∃ j' < j, cellU m y 0 = gcAt M j' 0 ∧ (cellR m j' 0 ≠ 0 →
    gcAt M j' 1 = 4 ∧ (∃ z < gcAt M j' 7, y = cellR m j' 2 + z) ∨ gcAt M j' 1 = 5 ∧ y = cellR m j' 2)
  values : ∀ j' < j, rd M .ck (j' + 1) = 4 → rd M .cp (j' + 1) ≠ 0 → Shut M (rd M .cp (j' + 1) - 1)

theorem RowOf.keep {j j' x x' : Nat} (H : RowOf M m x j') (o : Only m m' j x) (hj : j ≤ 2 ^ 28) (h : j' < j) (hx : x ≤ x') : RowOf M m' x' j' := by
  have r := fun k hk => o.rr j' (by omega) (by omega) k hk
  refine ⟨?_, ?_⟩
  · rw [r 0 (by decide), r 1 (by decide), r 2 (by decide), r 3 (by decide)]; exact H.type
  rw [r 0 (by decide)]
  intro h0
  rcases H.rule h0 with ⟨h1, R⟩ | ⟨h1, h2, R⟩
  · left
    rw [r 1 (by decide), r 2 (by decide), r 3 (by decide)]
    refine ⟨by omega, { R with rule := fun z hz => ?_, k := fun hk => ?_ }⟩
    · rw [o.ru _ 1 (by omega), o.ru _ 2 (by omega), o.ru _ 3 (by omega)]; exact R.rule z hz
    · have := (R.k hk).1; rw [o.ru _ 5 (by omega), o.ru _ 6 (by omega), o.ru _ 7 (by omega)]; exact R.k hk
  · right
    refine ⟨h1, by rw [r 2 (by decide)]; omega, ?_⟩
    obtain ⟨a, b, ⟨i, hi, c1, c2, c3, c4, c5⟩, d, e⟩ := R
    have u := fun k (hk : k < 4) => o.ru (cellR m j' 2) k (by omega)
    refine ⟨by rw [r 0 (by decide), r 1 (by decide)]; exact a, by rw [r 3 (by decide)]; exact b, ⟨i, hi, c1, c2, c3, ?_, ?_⟩, ?_, ?_⟩
    · rw [r 2 (by decide), u 1 (by decide)]; exact c4
    · rw [o.rr _ (by omega) (by omega) 3 (by decide)]; exact c5
    · rw [r 2 (by decide), u 2 (by decide)]; exact d
    · rw [r 2 (by decide), u 3 (by decide)]; exact e

/-- One more row. -/
theorem Part.step {j x x' : Nat} (T : Part M m j x) (hj : j < constCount M) (hc : constCount M < 2 ^ 28) (o : Only m m' j x) (hx : x ≤ x')
    (hx' : x' ≤ 2 ^ 28) (row : RowOf M m' x' j) (new : ∀ y < 2 ^ 30, x ≤ y → cellU m' y 0 ≠ 0 → y < x' ∧ cellU m' y 0 = gcAt M j 0 ∧
      (cellR m' j 0 ≠ 0 → gcAt M j 1 = 4 ∧ (∃ z < gcAt M j 7, y = cellR m' j 2 + z) ∨ gcAt M j 1 = 5 ∧ y = cellR m' j 2))
    (val : rd M .ck (j + 1) = 4 → rd M .cp (j + 1) ≠ 0 → Shut M (rd M .cp (j + 1) - 1)) : Part M m' (j + 1) x' where
  same := o.same T.same
  first i hi := (o.first i hi).trans (T.first i hi)
  room := hx'
  fresh j' h1 h2 k hk := (o.rr j' (by omega) (by omega) k hk).trans (T.fresh j' h1 (by omega) k hk)
  rows j' h1 := by
    by_cases c : j' = j
    · subst c; exact row
    · exact (T.rows j' (by omega)).keep o (by omega) (by omega) hx
  owned y hy h0 := by
    by_cases c : x ≤ y
    · obtain ⟨h1, h2, h3⟩ := new y hy c h0
      exact ⟨h1, j, by omega, h2, h3⟩
    · rw [o.ru y 0 (by omega)] at h0 ⊢
      obtain ⟨-, j', h1, h2, h3⟩ := T.owned y hy h0
      refine ⟨by omega, j', by omega, h2, ?_⟩
      rw [o.rr j' (by omega) (by omega) 0 (by decide), o.rr j' (by omega) (by omega) 2 (by decide)]; exact h3
  values j' h1 := by
    by_cases c : j' = j
    · subst c; exact val
    · exact T.values j' (by omega)

/-- The constant `Quot.mk`, if local 4 names one. -/
def MkOk (M m : Mem) (q j : Nat) : Prop := q = 0 ∨ ∃ i < declCount M, gdAt M i 0 = 1 ∧ gdAt M i 5 = 1 ∧ gdAt M i 1 + 1 = q ∧
  gdAt M i 1 < j ∧ cellR m (gdAt M i 1) 3 / 2 = 3

theorem MkOk.keep {q j x : Nat} (H : MkOk M m q j) (o : Only m m' j x) (hj : j < 2 ^ 28) : MkOk M m' q (j + 1) :=
  H.imp id fun ⟨i, hi, h1, h2, h3, h4, h5⟩ => ⟨i, hi, h1, h2, h3, by omega, by rw [o.rr _ (by omega) (by omega) 3 (by decide)]; exact h5⟩

/-- After constant `j` of declaration `i`. -/
def End (M : Mem) (i j e : Nat) (m : Mem) (l : Loc) : Prop :=
  Part M m (j + 1) (l 3) ∧ MkOk M m (l 4) (j + 1) ∧ l 0 = i ∧ l 1 = j ∧ l 2 = e

/-- Before constant `j` of declaration `i`; the value of the constant is tested. -/
structure Now (M m : Mem) (l : Loc) (i j x : Nat) : Prop where
  part : Part M m j x
  quot : MkOk M m (l 4) j
  decl : l 0 = i
  const : l 1 = j
  stop : l 2 = gdAt M i 1 + size M i
  next : l 3 = x
  hi : i < declCount M
  within : Within M i j
  hj : j < constCount M
  small : constCount M < 2 ^ 28
  value : rd M .ck (j + 1) = 4 → rd M .cp (j + 1) ≠ 0 → Shut M (rd M .cp (j + 1) - 1)

namespace Now
variable {i j x : Nat} (N : Now M m l i j x)
include N

/-- A constant without a rule. -/
theorem plain {l' : Loc} (o : Only m m' j x) (hu : ∀ y, cellU m' y 0 = cellU m y 0) (row : RowOf M m' x j) (hl : ∀ y < 5, l' y = l y) :
    End M i j (l 2) m' l' := by
  refine ⟨?_, by rw [hl 4 (by decide)]; exact N.quot.keep o (by have := N.hj; have := N.small; omega), (hl 0 (by decide)).trans N.decl, (hl 1 (by decide)).trans N.const, hl 2 (by decide)⟩
  rw [hl 3 (by decide), N.next]
  refine N.part.step N.hj N.small o (Nat.le_refl _) N.part.room row (fun y hy h1 h2 => ?_) N.value
  rw [hu] at h2
  have := (N.part.owned y hy h2).1; omega

omit N in
theorem zero_row {x : Nat} (h0 : cellR m j 0 = 0) (h1 : cellR m j 1 = 0) : RowOf M m x j :=
  ⟨fun _ h => absurd h1 h, fun h => absurd h0 h⟩

theorem skip {l' : Loc} (hl : ∀ y < 5, l' y = l y) : End M i j (l 2) m l' :=
  N.plain (.refl ..) (fun _ => rfl) (zero_row (N.part.fresh j N.hj (Nat.le_refl _) 0 (by decide)) (N.part.fresh j N.hj (Nat.le_refl _) 1 (by decide))) hl

end Now

/-! ### Going down a type -/

theorem down_succ : ∀ {d t t' : Nat}, down M t d = some t' → rd M .nd t' / 2 ^ 62 = 2 → down M t (d + 1) = some (right (rd M .nd t'))
  | 0, _, _, h, h2 => by cases h; rw [down, ite_eq_left h2]; rfl
  | d + 1, t, t', h, h2 => by
    unfold down at h ⊢
    split at h
    · next c => rw [ite_eq_left c]; exact down_succ h h2
    · cases h

theorem down_wp (S : Same M m) {t k : Nat} (tk : t ≠ k) (hk : l k < 2 ^ 64)
    (h : ∀ l', (∀ y, y ≠ t → y ≠ k → l' y = l y) → (l' k = 0 → down M (l t) (l k) = some (l' t)) → Q m l') :
    wp P (fun _ => True) n (downS t k) Q m l := by
  refine wp_loop (fun m₁ l₁ => m₁ = m ∧ (∀ y, y ≠ t → y ≠ k → l₁ y = l y) ∧ ∃ d, d + l₁ k = l k ∧ down M (l t) d = some (l₁ t))
    ⟨rfl, fun _ _ _ => rfl, 0, Nat.zero_add _, rfl⟩ ?_ ?_
  · rintro _ - _ l₁ ⟨rfl, e, d, h1, h2⟩ hc
    ev S at hc
    refine wp_seq (wp_set (wp_set ⟨rfl, fun y y1 y2 => ?_, d + 1, ?_, ?_⟩))
    · simp only [R.set, y1, y2, ite_false]; exact e y y1 y2
    · simp only [R.set, Exp.eval, ite_true, ite_eq_right tk.symm]; omega
    · simp only [R.set, Exp.eval, ite_true, ite_eq_right tk, S.nd]
      exact down_succ h2 hc.2
  · rintro _ l₁ ⟨rfl, e, d, h1, h2⟩ -
    refine h l₁ e fun h0 => ?_
    rw [show l k = d by omega]; exact h2

/-! ### Levels that are not zero everywhere -/

theorem pos_left {a : RawLevel} (b : RawLevel) : ¬ LevelEq a .zero → ¬ LevelEq (.max a b) .zero :=
  level_pos fun ℓ lv ν z => by simp only [RawLevel.eval, Metalean.Level.eval_max, Nat.max_def] at z; split at z <;> omega

theorem pos_right (a : RawLevel) {b : RawLevel} : ¬ LevelEq b .zero → ¬ LevelEq (.max a b) .zero :=
  level_pos fun ℓ lv ν z => by simp only [RawLevel.eval, Metalean.Level.eval_max, Nat.max_def] at z; split at z <;> omega

theorem pos_imax (a : RawLevel) {b : RawLevel} : ¬ LevelEq b .zero → ¬ LevelEq (.imax a b) .zero :=
  level_pos fun ℓ lv ν z => by
    simp only [RawLevel.eval, Metalean.Level.eval_imax, Nat.imax, Nat.max_def] at z
    split at z
    · assumption
    · split at z <;> omega

theorem pos_wp (S : Same M m) (h : ∀ l', (∀ y, y ≠ 15 → y ≠ 16 → l' y = l y) →
    (l' 15 ≠ 0 → ¬ LevelEq (levelOf M (l 15)) .zero) → Q m l') : wp P (fun _ => True) n posS Q m l := by
  refine wp_loop (fun m₁ l₁ => m₁ = m ∧ (∀ y, y ≠ 15 → y ≠ 16 → l₁ y = l y) ∧
    (l₁ 15 ≠ 0 → ¬ LevelEq (levelOf M (l₁ 15)) .zero → ¬ LevelEq (levelOf M (l 15)) .zero)) ⟨rfl, fun _ _ _ => rfl, fun _ => id⟩ ?_ ?_
  · intro k _ m₁ l₁ ⟨em, e, H⟩ hc
    have S := em ▸ S
    simp only [Cnd.holds, Exp.eval, S.rl] at hc
    obtain ⟨c0, c1⟩ := hc
    have fin : ∀ l₂ : Loc, (∀ y, y ≠ 16 → l₂ y = l₁ y) →
        (l₂ 16 < l₁ 15 → l₂ 16 ≠ 0 → ¬ LevelEq (levelOf M (l₂ 16)) .zero → ¬ LevelEq (levelOf M (l₁ 15)) .zero) →
        wp P (fun _ => True) k (.ite (&16 ≺ &15) (15 ≔ &16) (15 ≔ #0)) (fun m₁ l₁ => m₁ = m ∧ (∀ y, y ≠ 15 → y ≠ 16 → l₁ y = l y) ∧
          (l₁ 15 ≠ 0 → ¬ LevelEq (levelOf M (l₁ 15)) .zero → ¬ LevelEq (levelOf M (l 15)) .zero)) m₁ l₂ := by
      intro l₂ q p
      refine wp_ite (fun hx => wp_set ⟨em, fun y y1 y2 => ?_, ?_⟩) fun _ => wp_set ⟨em, fun y y1 y2 => ?_, fun z => absurd rfl z⟩
      · simp only [R.set, y1, ite_false]; exact (q y y2).trans (e y y1 y2)
      · simp only [R.set, Exp.eval, ite_true]
        have hx : l₂ 16 < l₂ 15 := hx
        rw [q 15 (by decide)] at hx
        exact fun z z' => H c0 (p hx z z')
      · simp only [R.set, y1, ite_false]; exact (q y y2).trans (e y y1 y2)
    have lv := levelOf.eq_1 M (l₁ 15)
    rw [ite_eq_right c0, ite_eq_right (by omega), ite_eq_right (by omega)] at lv
    refine wp_seq (wp_set (wp_seq (wp_when (fun hk => wp_set ?_) fun hk => ?_)))
    · simp only [argE, fnE, Cnd.holds, Exp.eval, R.set, Nat.reduceEqDiff, ite_true, ite_false, S.rl] at hk ⊢
      rw [ite_eq_left hk.2] at lv
      refine fin _ (fun y hy => by simp [R.set, hy]) ?_
      simp only [R.set, ite_true]
      intro hx _ hn
      rw [lv, ite_eq_left (show left (rd M .rl (l₁ 15)) < l₁ 15 from hx)]
      exact pos_left _ hn
    · simp only [argE, fnE, Cnd.holds, Exp.eval, R.set, Nat.reduceEqDiff, ite_true, ite_false, S.rl] at hk ⊢
      refine fin _ (fun y hy => by simp [R.set, hy]) ?_
      simp only [R.set, ite_true]
      intro hx _ hn
      rw [lv, show (if right (rd M .rl (l₁ 15)) < l₁ 15 then levelOf M (right (rd M .rl (l₁ 15))) else .zero) = levelOf M (right (rd M .rl (l₁ 15)))
        from ite_eq_left hx]
      by_cases k2 : rd M .rl (l₁ 15) / 2 ^ 62 = 2
      · rw [ite_eq_left k2]
        exact pos_right _ hn
      · rw [ite_eq_right k2]
        exact pos_imax _ hn
  · rintro _ l₁ ⟨rfl, e, H⟩ hc
    refine h l₁ e fun h0 => H h0 ?_
    simp only [Cnd.holds, Exp.eval, S.rl] at hc
    rw [levelOf, ite_eq_right h0]
    split
    · exact not_zero (by simp [RawLevel.eval])
    · next c =>
      rw [ite_eq_left (by omega)]
      exact not_zero (by simp [RawLevel.eval])

/-! ### Types and constructors -/

/-- Constant `k` is a constructor of declaration `i` whose type is constant `j`. -/
def IsC (M : Mem) (i j k : Nat) : Prop := Within M i k ∧ gcAt M k 1 = 3 ∧ gcAt M k 3 = gcAt M j 0

theorem find_wp (H : Stores M w ds) {i j x : Nat} (N : Now M m l i j x)
    (h : ∀ l', (∀ y, y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → l' y = l y) → (l' 9 = 1 → IsC M i j (l' 10) ∧ ∀ k, IsC M i j k → k = l' 10) → Q m l') :
    wp P (fun _ => True) n findS Q m l := by
  have S := N.part.same
  have hle : gdAt M i 1 + size M i ≤ constCount M := (H.wf i N.hi).next ▸ first_le H (i := i + 1) N.hi
  have sm := N.small
  have hj := N.hj
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))))
  ev S
  rw [N.decl, N.const]
  refine wp_loop (fun m₁ l₁ => m₁ = m ∧ (∀ y, y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → l₁ y = l y) ∧ l₁ 7 = gcAt M j 0 ∧
      gdAt M i 1 ≤ l₁ 8 ∧ l₁ 9 ≤ l₁ 8 ∧ (l₁ 9 = 0 → ∀ k < l₁ 8, ¬ IsC M i j k) ∧
      (l₁ 9 = 1 → IsC M i j (l₁ 10) ∧ ∀ k < l₁ 8, IsC M i j k → k = l₁ 10)) ?_ ?_ ?_
  · refine ⟨rfl, fun y y1 y2 y3 y4 => ?_, rfl, Nat.le_refl _, Nat.zero_le _, fun _ k hk hc => ?_, fun h => ?_⟩
    · simp only [R.set, y1, y2, y3, y4, ite_false]
    · have := hc.1.1; exact absurd hk (Nat.not_lt.mpr this)
    · cases h
  · rintro _ - _ l₁ ⟨rfl, e, e7, h1, h2, h3, h4⟩ hc
    ev S at hc
    rw [e 2 (by decide) (by decide) (by decide) (by decide), N.stop] at hc
    have lt : l₁ 8 + 1 < 2 ^ 64 := by omega
    have ne : ∀ k < l₁ 8 + 1, k ≠ l₁ 8 → k < l₁ 8 := fun k h h' => by omega
    refine wp_seq (wp_when (fun hk => wp_seq (wp_set (wp_set (wp_set ?_)))) fun hk => wp_set ?_) <;> ev S at hk
    · rw [e7] at hk
      have C : IsC M i j (l₁ 8) := ⟨⟨h1, hc⟩, hk⟩
      simp only [R.set, Exp.eval, Nat.reduceEqDiff, ite_true, ite_false, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (show l₁ 9 + 1 < 2 ^ 64 by omega)]
      refine ⟨trivial, fun y y1 y2 y3 y4 => ?_, e7, by omega, by omega, fun h => ?_, fun h => ⟨C, fun k hk' hk'' => ?_⟩⟩
      · simp only [y2, y3, y4, ite_false]; exact e y y1 y2 y3 y4
      · exact h.elim
      · by_cases c : k = l₁ 8
        · exact c
        · exact absurd hk'' (h3 (by omega) k (ne k hk' c))
    · rw [e7] at hk
      have C : ¬ IsC M i j (l₁ 8) := fun h => hk h.2
      simp only [R.set, Exp.eval, Nat.reduceEqDiff, ite_true, ite_false, Nat.mod_eq_of_lt lt]
      refine ⟨trivial, fun y y1 y2 y3 y4 => ?_, e7, by omega, by omega, fun h k hk' => ?_, fun h => ⟨(h4 h).1, fun k hk' hk'' => ?_⟩⟩
      · simp only [y2, ite_false]; exact e y y1 y2 y3 y4
      · by_cases c : k = l₁ 8
        · exact c ▸ C
        · exact h3 h k (ne k hk' c)
      · by_cases c : k = l₁ 8
        · exact absurd (c ▸ hk'') C
        · exact (h4 h).2 k (ne k hk' c) hk''
  · rintro _ l₁ ⟨rfl, e, e7, h1, h2, h3, h4⟩ hc
    ev S at hc
    rw [e 2 (by decide) (by decide) (by decide) (by decide), N.stop] at hc
    exact h l₁ e fun h9 => ⟨(h4 h9).1, fun k hk => (h4 h9).2 k (by have := hk.1.2; omega) hk⟩

theorem type_wp (h : Stores M w ds) {i j x : Nat} (N : Now M m l i j x) (hc : flag M j 0 = false) (hk : gcAt M j 1 = 2) :
    wp P (fun _ => True) n typeS (End M i j (l 2)) m l := by
  have S := N.part.same
  have sm := N.small
  have hj := N.hj
  have g := type_block h N.hi N.within hk
  have fresh := N.part.fresh j hj (Nat.le_refl _)
  refine wp_seq (find_wp h N fun l₁ e C => wp_seq (wp_set (wp_seq (wp_set (wp_when (fun hc1 => ?_) fun _ => ?_)))))
  · ev S at hc1
    have e0 : l₁ 0 = i := (e 0 (by decide) (by decide) (by decide) (by decide)).trans N.decl
    have e1 : l₁ 1 = j := (e 1 (by decide) (by decide) (by decide) (by decide)).trans N.const
    obtain ⟨⟨c1, c2, c3⟩, cu⟩ := C hc1.1
    generalize ek : l₁ 10 = k at *
    have O : One M j k (gcAt M (gdAt M i 1) 8) := ⟨⟨⟨i, N.hi, g, N.within, c1, rfl⟩, hc, hk, c2, c3⟩, fun i' hi' w' k' a b c =>
      cu k' ⟨Within.unique h hi' N.hi w' N.within ▸ a, b, c⟩⟩
    have hp := hc1.2
    rw [e1] at hp
    -- the last cell and the three stores
    have fin : ∀ l₂ : Loc, (∀ y, y < 13 → l₂ y = R.set (R.set l₁ 11 (gcAt M j 10)) 12 (gcAt M (gdAt M i 1) 8) y) →
        l₂ 13 < 2 → (l₂ 17 = 1 → EtaRow M j (gcAt M (gdAt M i 1) 8)) →
        (l₂ 13 = 1 → Large M j (gcAt M (gdAt M i 1) 8)) →
        wp P (fun _ => True) n (when (&17 ≐ #1 ⋏ gcE &10 12 ≺ #(2 ^ 30)) (13 ≔ .shl 1 (gcE &10 12) ⊞ #2 ⊞ &13) ;;
          .store .rr (rrI &1 1) (gcE &10 0 ⊞ #1) ;; .store .rr (rrI &1 2) &12 ;; .store .rr (rrI &1 3) &13)
          (End M i j (l 2)) m l₂ := by
      intro l₀ q₀ u1 u2 u3
      suffices H : ∀ l₂ : Loc, (∀ y, y < 13 → l₂ y = R.set (R.set l₁ 11 (gcAt M j 10)) 12 (gcAt M (gdAt M i 1) 8) y) →
          l₂ 13 < 2 ^ 32 → (l₂ 13 / 2 ≠ 0 → l₂ 13 / 2 = gcAt M k 12 + 1 ∧ EtaRow M j (gcAt M (gdAt M i 1) 8)) →
          (l₂ 13 % 2 = 1 → Large M j (gcAt M (gdAt M i 1) 8)) →
          wp P (fun _ => True) n (.store .rr (rrI &1 1) (gcE &10 0 ⊞ #1) ;; .store .rr (rrI &1 2) &12 ;; .store .rr (rrI &1 3) &13)
            (End M i j (l 2)) m l₂ by
        refine wp_seq (wp_when (fun he => wp_set ?_) fun _ => H l₀ q₀ (by omega) (fun z => by omega) fun z => u3 (by omega))
        ev S at he
        rw [(q₀ 10 (by decide)).trans ek] at he
        have et := u2 he.1
        have lt := he.2
        have v : ((gcAt M k 12 * 2 ^ 1 % 2 ^ 64 + 2) % 2 ^ 64 + l₀ 13) % 2 ^ 64 = 2 * gcAt M k 12 + 2 + l₀ 13 := by omega
        refine H _ (fun y hy => ?_) ?_ ?_ ?_
        · simp only [R.set, show y ≠ 13 by omega, ite_false]; exact q₀ y hy
        all_goals
          ev S
          rw [(q₀ 10 (by decide)).trans ek, v]
        · omega
        · exact fun _ => ⟨by omega, et⟩
        · exact fun z => u3 (by omega)
      intro l₂ q v1 v2 v3
      have q1 : l₂ 1 = j := (q 1 (by decide)).trans e1
      have q10 : l₂ 10 = k := (q 10 (by decide)).trans ek
      have q12 : l₂ 12 = gcAt M (gdAt M i 1) 8 := q 12 (by decide)
      refine wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))
      ev S
      have kn : gcAt M k 0 < 2 ^ 30 := by
        obtain ⟨i', hi', -, -, wk, -⟩ := O.decl
        exact Nat.lt_of_le_of_lt (info_name (w := w) h (wk.count h hi')).2 h.small.1
      rw [q1, q10, q12, Nat.mod_eq_of_lt (show gcAt M k 0 + 1 < 2 ^ 64 by omega)]
      have hj2 : j < 2 ^ 28 := by omega
      have o := (((Only.refl m j x).wrR hj2 (k := 1) (by decide) (gcAt M k 0 + 1)).wrR hj2 (k := 2) (by decide) (gcAt M (gdAt M i 1) 8)).wrR
        hj2 (k := 3) (by decide) (l₂ 13)
      have gk := gc_lt (M := M) k 0
      have gn := gc_lt (M := M) (gdAt M i 1) 8
      refine N.plain o (fun y => by cells) ⟨fun _ _ => ?_, fun h0 => absurd ?_ h0⟩ fun y hy => ?_
      · cells
        exact ⟨⟨k, O, rfl, fun z => (v2 z).1⟩, fun z => (v2 z).2, fun z => flag_iff.mpr (hp.resolve_left fun z' => z' (flag_iff.mp z)), v3⟩
      · cells; exact fresh 0 (by decide)
      · rw [q y (by omega)]; past
        exact e y (by omega) (by omega) (by omega) (by omega)
    have keep : ∀ (l₂ : Loc) (x v : Nat), 13 ≤ x → (∀ y, y < 13 → l₂ y = R.set (R.set l₁ 11 (gcAt M j 10)) 12 (gcAt M (gdAt M i 1) 8) y) →
        ∀ y, y < 13 → R.set l₂ x v y = R.set (R.set l₁ 11 (gcAt M j 10)) 12 (gcAt M (gdAt M i 1) 8) y := fun l₂ x v hx q y hy => by
      simp only [R.set, show y ≠ x by omega, ite_false]; exact q y hy
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_ite (fun hv => ?_) fun hv => ?_))))) <;> ev S at hv <;> rw [e1] at hv
    · have hv := flag_iff.mpr hv
      refine wp_seq (wp_set (wp_set ?_))
      refine fin _ (keep _ _ _ (by decide) (keep _ _ _ (by decide) (keep _ _ _ (by decide) (keep _ _ _ (by decide) fun y _ => ?_)))) ?_ ?_ ?_
      · ev S; rw [e1, e0]
      · ev S; decide
      · ev S; rw [e1]
        exact fun he => .inl ⟨hv, flag_iff.mpr (hp.resolve_left fun z => z (flag_iff.mp hv)), flag_iff.mpr he⟩
      · exact fun _ => .inl hv
    · have hv : flag M j 2 = false := by
        cases e : flag M j 2 with
        | false => rfl
        | true => exact absurd (flag_iff.mp e) hv
      have last : ∀ (Q : Mem → Loc → Prop) (l₃ : Loc), (∀ l₂ : Loc, (∀ y, y < 13 → l₂ y = R.set (R.set l₁ 11 (gcAt M j 10)) 12 (gcAt M (gdAt M i 1) 8) y) →
          l₂ 13 < 2 → (l₂ 17 = 1 → EtaRow M j (gcAt M (gdAt M i 1) 8)) → (l₂ 13 = 1 → Large M j (gcAt M (gdAt M i 1) 8)) → Q m l₂) →
          (∀ y, y < 13 → l₃ y = R.set (R.set l₁ 11 (gcAt M j 10)) 12 (gcAt M (gdAt M i 1) 8) y) → l₃ 17 = 0 → l₃ 13 < 2 →
          (l₃ 13 = 1 → LargeSort M j (gcAt M (gdAt M i 1) 8)) →
          wp P (fun _ => True) n (when (bitE 1 &11 ≐ #0 ⋏ gcE &1 9 ≐ #0 ⋏ (&13 ≐ #1 ⋎ dataE)) (17 ≔ #1)) Q m l₃ := fun Q l₃ hQ q₃ e17 e13 big => by
        refine wp_when (fun hr => wp_set ?_) fun _ => hQ _ q₃ e13 (fun z => by omega) fun z => .inr (big z)
        have k1 : l₃ 1 = j := (q₃ 1 (by decide)).trans e1
        have k2 : l₃ 2 = gdAt M i 1 + size M i := (q₃ 2 (by decide)).trans ((e 2 (by decide) (by decide) (by decide) (by decide)).trans N.stop)
        have k11 : l₃ 11 = gcAt M j 10 := (q₃ 11 (by decide)).trans (by simp [R.set])
        unfold dataE at hr
        ev S at hr
        rw [k1, k2, k11] at hr
        obtain ⟨r1, r2, r3⟩ := hr
        have f1 : flag M j 1 = false := by
          cases e : flag M j 1 with
          | false => rfl
          | true => have := flag_iff.mp e; omega
        refine hQ _ (keep _ _ _ (by decide) q₃) (by past; exact e13) (fun _ => .inr ⟨hv, f1, r2, ?_⟩) fun z => .inr (big ((set_ne (by decide)).symm.trans z))
        refine r3.imp big fun r4 => ?_
        have w := N.within
        have w1 := w.1
        have w2 := w.2
        have w3 : gdAt M i 1 < 2 ^ 32 := rd_lt ..
        have w4 := first_le h (i := i + 1) N.hi
        rw [(h.wf i N.hi).next] at w4
        rw [S.eq .dw (by decide) (by decide), S.eq .dw (by decide) (by decide),
          show (gdAt M i 1 + size M i + 2 ^ 64 - 1) % 2 ^ 64 = gdAt M i 1 + size M i - 1 by omega,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ (rd_lt ..)) (by decide))] at r4
        exact ⟨i, N.hi, w, _, ⟨by omega, by omega⟩, r4⟩
      refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (down_wp S (by decide) ?_ fun l₂ q d => wp_seq (wp_when (fun hd => ?_) fun _ => ?_))))))
      · ev S; exact Nat.lt_trans (gc_lt _ _) (by decide)
      all_goals
        have q' : ∀ y, y < 13 → l₂ y = R.set (R.set l₁ 11 (gcAt M j 10)) 12 (gcAt M (gdAt M i 1) 8) y := fun y hy => by
          rw [q y (by omega) (by omega)]; past; ev S; rw [e1, e0]
        have q13 : l₂ 13 = 0 := q 13 (by decide) (by decide)
        have q17 : l₂ 17 = 0 := q 17 (by decide) (by decide)
      · ev S at hd d
        rw [e1, e0] at d
        have d := d hd.1
        refine wp_seq (wp_set (wp_seq (pos_wp S fun l₃ q₃ p => ?_)))
        have k3 : ∀ y, y < 13 → l₃ y = R.set (R.set l₁ 11 (gcAt M j 10)) 12 (gcAt M (gdAt M i 1) 8) y := fun y hy => by
          rw [q₃ y (by omega) (by omega)]; exact keep _ _ _ (by decide) q' y hy
        have k17 : l₃ 17 = 0 := by rw [q₃ 17 (by decide) (by decide)]; simpa [R.set] using q17
        have k13 : l₃ 13 = 0 := by rw [q₃ 13 (by decide) (by decide)]; simpa [R.set] using q13
        refine wp_when (fun h0 => wp_set ?_) fun _ => last _ _ fin k3 k17 (by omega) fun z => by omega
        refine last _ _ fin (keep _ _ _ (by decide) k3) (by past; exact k17) (by ev S; decide) fun _ => ⟨_, d, hd.2, ?_⟩
        have := p h0
        simpa only [idxE, Exp.eval, R.set, ite_true, S.nd, row] using this
      · exact last _ _ fin q' q17 (by omega) fun z => by omega
  · refine N.skip fun y hy => ?_
    past; exact e y (by omega) (by omega) (by omega) (by omega)

theorem ctor_wp {i j x : Nat} (N : Now M m l i j x) : wp P (fun _ => True) n ctorS (End M i j (l 2)) m l := by
  have S := N.part.same
  have hj2 : j < 2 ^ 28 := Nat.lt_trans N.hj N.small
  have fresh := N.part.fresh j N.hj (Nat.le_refl _)
  have two (m₁ : Mem) (h0 : cellR m₁ j 0 = 0) (h1 : cellR m₁ j 1 = 0) (k v : Nat) (hk : 1 < k) (hk' : k < 4) :
      cellR (wr m₁ .rr (4 * (j + 1) + k) v) j 0 = 0 ∧ cellR (wr m₁ .rr (4 * (j + 1) + k) v) j 1 = 0 := by
    rw [cellR_wr hj2 hj2 hk' (by decide), cellR_wr hj2 hj2 hk' (by decide), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨h0, h1⟩
  refine wp_seq (wp_store ?_)
  ev S
  rw [N.const]
  have o := (Only.refl m j x).wrR hj2 (k := 2) (by decide) (gcAt M j 9)
  have c := two m (fresh 0 (by decide)) (fresh 1 (by decide)) 2 (gcAt M j 9) (by decide) (by decide)
  refine wp_when (fun _ => wp_store ?_) fun _ => N.plain o (fun y => cellU_rr ..) (Now.zero_row c.1 c.2) fun _ _ => rfl
  simp only [rrI, Exp.eval]
  rw [wr_rr, N.const]
  have c' := fun v => two _ c.1 c.2 3 v (by decide) (by decide)
  exact N.plain (o.wrR hj2 (k := 3) (by decide) _) (fun y => (cellU_rr ..).trans (cellU_rr ..)) (Now.zero_row (c' _).1 (c' _).2) fun _ _ => rfl

theorem def_wp {i j x : Nat} (N : Now M m l i j x) : wp P (fun _ => True) n defS (End M i j (l 2)) m l := by
  have hj2 : j < 2 ^ 28 := Nat.lt_trans N.hj N.small
  have fresh := N.part.fresh j N.hj (Nat.le_refl _)
  have put : ∀ v {l' : Loc}, (∀ y < 5, l' y = l y) → End M i j (l 2) (wr m .rr ((rrI &1 3).eval m l') v) l' := fun v l' q => by
    simp only [rrI, Exp.eval]
    rw [wr_rr, q 1 (by decide), N.const]
    refine N.plain ((Only.refl m j x).wrR hj2 (by decide) v) (fun y => cellU_rr ..) (Now.zero_row ?_ ?_) q <;>
      rw [cellR_wr hj2 hj2 (by decide) (by decide), ite_eq_right (by omega)]
    · exact fresh 0 (by decide)
    · exact fresh 1 (by decide)
  refine wp_when (fun _ => wp_seq (wp_set (wp_seq (wp_loop (fun m₁ l₁ => m₁ = m ∧ ∀ y < 5, l₁ y = l y) ?_ ?_ ?_)))) fun _ => N.skip fun _ _ => rfl
  · exact ⟨rfl, fun y hy => by past⟩
  · rintro _ - _ l₁ ⟨rfl, q⟩ -
    exact wp_set ⟨rfl, fun y hy => by past; exact q y hy⟩
  · rintro _ l₁ ⟨rfl, q⟩ -
    exact wp_ite (fun _ => wp_store (put _ q)) fun _ => wp_when (fun _ => wp_store (put _ q)) fun _ => N.skip q

theorem quot_wp {i j x : Nat} (h : Stores M w ds) (N : Now M m l i j x) (hk : gcAt M j 1 = 5) : wp P (fun _ => True) n quotS (End M i j (l 2)) m l := by
  have S := N.part.same
  have hj2 : j < 2 ^ 28 := Nat.lt_trans N.hj N.small
  have fresh := N.part.fresh j N.hj (Nat.le_refl _)
  have g : gdAt M i 0 = 1 ∧ gdAt M i 1 = j := by
    obtain ⟨i', hi', e, g, -⟩ := (info_kind h N.hj).2.2.2 hk
    have : i' = i := Within.unique h hi' N.hi (j := j) ⟨by omega, by simp [size, g, e]⟩ N.within
    exact this ▸ ⟨g, e⟩
  have hq := (h.wf i N.hi).quot g.1
  have room := N.part.room
  have ex : l 3 = x := N.next
  refine wp_seq (wp_set (wp_ite (fun h1 => wp_seq (wp_store (wp_set ?_))) fun h1 => wp_when (fun h2 => ?_) fun _ => ?_)) <;> ev S at h1 <;>
    rw [N.decl] at h1
  · ev S
    rw [N.const]
    have o := (Only.refl m j x).wrR hj2 (k := 3) (by decide) 7
    have c (k' : Nat) (hk' : k' < 4) := cellR_wr (m := m) hj2 hj2 (k := 3) (by decide) hk' 7
    refine ⟨?_, .inr ⟨i, N.hi, g.1, h1, by rw [g.2]; simp only [R.set, ite_true]; omega, by omega, by rw [g.2, c 3 (by decide)]; simp⟩, N.decl, N.const, rfl⟩
    show Part M _ (j + 1) (l 3)
    rw [ex]
    refine N.part.step N.hj N.small o (Nat.le_refl _) room (Now.zero_row ?_ ?_) (fun y hy h1 h2 => ?_) N.value
    · rw [c 0 (by decide)]; simpa using fresh 0 (by decide)
    · rw [c 1 (by decide)]; simpa using fresh 1 (by decide)
    · rw [cellU_rr] at h2; have := (N.part.owned y hy h2).1; omega
  · ev S at h2
    rw [N.decl] at h2
    obtain ⟨h2, h4, hx⟩ := h2
    rw [ex] at hx
    rcases N.quot with z | ⟨i', hi', g', k', eq, lt, c3⟩
    · exact absurd z h4
    refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store
      (wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))))))))))))))
    have eq' : (l 4 + 2 ^ 64 - 1) % 2 ^ 64 = gdAt M i' 1 := by have := N.hj; omega
    have b1 : (7 + 2 ^ 64 - gdAt M i 5) % 2 ^ 64 = 7 - gdAt M i 5 := by omega
    have b0 : (8 + 2 ^ 64 - gdAt M i 5) % 2 ^ 64 = 8 - gdAt M i 5 := by omega
    have S1 : ∀ v, Same M (wr m .ru (4 * x + 0) v) := fun v => ((Only.refl m j x).wrU (Nat.le_refl _) (by omega) v).same S
    simp only [gcE, ruI, rrI, Exp.eval, R.set, Nat.reduceEqDiff, ite_true, ite_false, S.gc, wr_ru, wr_rr, N.const, N.decl, ex, eq', (S1 _).gc]
    have e6 : rd m .gd ((i * 2 ^ 3 % 2 ^ 64 + 5) % 2 ^ 64) = gdAt M i 5 := S.gd i 5
    simp only [gdE, Exp.eval, N.decl, e6, b1, b0]
    generalize hm : wr _ .rr (4 * (j + 1) + 0) _ = m'
    have hm : row4 (rule4 m x (gcAt M j 0) (gcAt M (gdAt M i' 1) 0) 1 0) j (8 - gdAt M i 5) (7 - gdAt M i 5) x 0 = m' := hm
    have o : Only m m' j x := hm ▸ ((Only.refl m j x).rule4 (Nat.le_refl _) hx).row4 hj2
    obtain ⟨r0, r1, r2, r3⟩ := hm ▸ row4_at (m := rule4 m x (gcAt M j 0) (gcAt M (gdAt M i' 1) 0) 1 0) (a := 8 - gdAt M i 5) (b := 7 - gdAt M i 5)
      (c := x) (d := 0) hj2
    have u := fun y k => hm ▸ row4_ru (m := rule4 m x (gcAt M j 0) (gcAt M (gdAt M i' 1) 0) 1 0) (a := 8 - gdAt M i 5) (b := 7 - gdAt M i 5)
      (c := x) (d := 0) (j := j) y k
    obtain ⟨u0, u1, u2, u3⟩ := rule4_at (m := m) (a := gcAt M j 0) (b := gcAt M (gdAt M i' 1) 0) (c := 1) (d := 0) hx
    rw [Nat.mod_eq_of_lt (gc_lt ..)] at u0 u1
    rw [Nat.mod_eq_of_lt (by omega)] at r0 r1 r2
    refine ⟨?_, show MkOk M m' (l 4) (j + 1) from N.quot.keep o hj2, N.decl, N.const, rfl⟩
    show Part M m' (j + 1) ((x + 1) % 2 ^ 64)
    rw [show (x + 1) % 2 ^ 64 = x + 1 by omega]
    refine N.part.step N.hj N.small o (Nat.le_add_right x 1) (by omega) ⟨fun h => by omega, fun _ => .inr ⟨hk, by omega, ?_⟩⟩ (fun y hy h1 h2 => ?_) N.value
    · refine ⟨⟨i, N.hi, g.2, g.1, by omega⟩, r3, ⟨i', hi', g', k', lt, ?_, ?_⟩, ?_, ?_⟩
      · rw [r2, u, u1]
      · rw [o.rr _ (by omega) (by omega) 3 (by decide)]; exact c3
      · rw [r2, u, u2]
      · rw [r2, u, u3]
    · by_cases c : y = x
      · subst c; exact ⟨by omega, by rw [u, u0], fun _ => .inr ⟨hk, r2.symm⟩⟩
      · rw [u, rule4_ne hx (by omega) (by omega)] at h2
        have := (N.part.owned y hy h2).1; omega
  · exact N.skip fun y hy => by past

/-! ### Recursors -/

theorem Same.wrU (S : Same M m) (i v : Nat) : Same M (wr m .ru i v) :=
  ⟨fun c h1 h2 k => (rd_wr_col h2 ..).trans (S.eq c h1 h2 k)⟩

/-- Rule `z` of recursor `j`, in row `x + z`. -/
def RuleAt (M : Mem) (j x : Nat) (ru : Nat → Nat → Nat) (z : Nat) : Prop :=
  ru (x + z) 1 = grAt M (gcAt M j 4 + z) 0 ∧ ru (x + z) 2 = grAt M (gcAt M j 4 + z) 1 ∧
    ru (x + z) 3 = grAt M (gcAt M j 4 + z) 2 + 1 ∧ Shut M (grAt M (gcAt M j 4 + z) 2) ∧
    ∃ k < constCount M, rd M .ci (grAt M (gcAt M j 4 + z) 0) = k + 1 ∧ flag M k 0 = false ∧ gcAt M k 0 = grAt M (gcAt M j 4 + z) 0 ∧ gcAt M k 9 = z

/-- The cells 0 of the rules `x` to `x + n` name `a` or are as before. -/
def Names (m m' : Mem) (x n a : Nat) : Prop :=
  ∀ y < 2 ^ 30, x ≤ y → cellU m' y 0 = cellU m y 0 ∨ cellU m' y 0 = a ∧ ∃ z < n, y = x + z

section
variable (h : Stores M w ds) (F : GateW.Found (V M) (V M 119 0) (V M 119 1) (V M 119 2) (nameOf M))
  (K : GateW.Marked (V M) (V M 119 0) (V M 119 1) (nameOf M) f)
include h F K

theorem rules_wp (S : Same M m) {j x : Nat} (hj : j < constCount M) (k4 : gcAt M j 1 = 4) (l1 : l 1 = j) (l3 : l 3 = x)
    (l8 : l 8 = gcAt M j 4) (l9 : l 9 = gcAt M j 7) (room : x + gcAt M j 7 < 2 ^ 28)
    (hQ : ∀ m' l', Only m m' j x → (∀ i, rd m' .rr i = rd m .rr i) → Names m m' x (gcAt M j 7) (gcAt M j 0) →
      (∀ y, y < 13 → l' y = l y) → (l' 14 = 1 → ∀ z < gcAt M j 7, RuleAt M j x (cellU m') z) → Q m' l') :
    wp P (fun _ => True) n rulesS Q m l := by
  have small := h.small
  have b4 := gc_lt (M := M) j 4
  refine wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' l' => Only m m' j x ∧ (∀ i, rd m' .rr i = rd m .rr i) ∧ l' 13 ≤ gcAt M j 7 ∧
    Names m m' x (l' 13) (gcAt M j 0) ∧ (∀ y, y < 13 → l' y = l y) ∧ (l' 14 = 1 → ∀ z < l' 13, RuleAt M j x (cellU m') z)) ?_ ?_ ?_))))
  · refine ⟨.refl .., fun _ => rfl, Nat.zero_le _, fun _ _ _ => .inl rfl, fun y hy => ?_, fun _ z hz => absurd hz (Nat.not_lt_zero _)⟩
    past
  · rintro s - m₁ l₁ ⟨o, er, le, nm, e, rls⟩ hc
    have S₁ := o.same S
    ev S₁ at hc
    rw [e 9 (by decide), l9] at hc
    generalize ez : l₁ 13 = z at *
    have r4 : (gcAt M j 4 + z) % 2 ^ 64 = gcAt M j 4 + z := by have := gc_lt (M := M) j 7; omega
    -- what the four stores leave, whatever the test says
    have fin : ∀ l₂ : Loc, (∀ y, y < 14 → l₂ y = l₁ y) → l₂ 15 = gcAt M j 4 + z → l₂ 16 = grAt M (gcAt M j 4 + z) 0 →
        (l₂ 14 = 1 → l₁ 14 = 1 ∧ grAt M (gcAt M j 4 + z) 2 < 2 ^ 31 ∧ Shut M (grAt M (gcAt M j 4 + z) 2) ∧
          ∃ k < constCount M, rd M .ci (grAt M (gcAt M j 4 + z) 0) = k + 1 ∧ flag M k 0 = false ∧ gcAt M k 0 = grAt M (gcAt M j 4 + z) 0 ∧ gcAt M k 9 = z) →
        wp P (fun _ => True) s (.store .ru (ruI (&3 ⊞ &13) 0) (gcE &1 0) ;; .store .ru (ruI (&3 ⊞ &13) 1) &16 ;;
          .store .ru (ruI (&3 ⊞ &13) 2) (grE &15 1) ;; .store .ru (ruI (&3 ⊞ &13) 3) (grE &15 2 ⊞ #1) ;; 13 ≔ &13 ⊞ #1)
          (fun m' l' => Only m m' j x ∧ (∀ i, rd m' .rr i = rd m .rr i) ∧ l' 13 ≤ gcAt M j 7 ∧
            Names m m' x (l' 13) (gcAt M j 0) ∧ (∀ y, y < 13 → l' y = l y) ∧ (l' 14 = 1 → ∀ z < l' 13, RuleAt M j x (cellU m') z)) m₁ l₂ := by
      intro l₂ q q15 q16 t
      have q1 : l₂ 1 = j := (q 1 (by decide)).trans ((e 1 (by decide)).trans l1)
      have q3 : l₂ 3 = x := (q 3 (by decide)).trans ((e 3 (by decide)).trans l3)
      have q13 : l₂ 13 = z := (q 13 (by decide)).trans ez
      refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))))))
      have xz : (x + z) % 2 ^ 64 = x + z := by omega
      simp only [gcE, grE, ruI, Exp.eval, R.set, ite_true, q1, q3, q13, q15, q16, xz, wr_ru, S₁.gc, (S₁.wrU _ _).gr, ((S₁.wrU _ _).wrU _ _).gr,
        (((S₁.wrU _ _).wrU _ _).wrU _ _).gr]
      have b2 := gr_lt (M := M) (gcAt M j 4 + z) 2
      have z1 : (z + 1) % 2 ^ 64 = z + 1 := by omega
      rw [z1]
      obtain ⟨u0, u1, u2, u3⟩ := rule4_at (m := m₁) (x := x + z) (a := gcAt M j 0) (b := grAt M (gcAt M j 4 + z) 0)
        (c := grAt M (gcAt M j 4 + z) 1) (d := (grAt M (gcAt M j 4 + z) 2 + 1) % 2 ^ 64) (by omega)
      have un := fun y k hy h' => rule4_ne (m := m₁) (x := x + z) (y := y) (k := k) (a := gcAt M j 0) (b := grAt M (gcAt M j 4 + z) 0)
        (c := grAt M (gcAt M j 4 + z) 1) (d := (grAt M (gcAt M j 4 + z) 2 + 1) % 2 ^ 64) (by omega) hy h'
      rw [Nat.mod_eq_of_lt (gc_lt ..)] at u0
      rw [Nat.mod_eq_of_lt (gr_lt ..)] at u1 u2
      refine ⟨o.rule4 (Nat.le_add_right _ _) (by omega), fun i => (rule4_rr i).trans (er i), hc, fun y hy hxy => ?_,
        fun y hy => ?_, fun h14 z' hz' => ?_⟩
      · by_cases c : y = x + z
        · exact .inr ⟨c ▸ u0, z, by omega, c⟩
        · rw [un y 0 (by omega) (by omega)]
          exact (nm y hy hxy).imp id fun ⟨a, z', b, c⟩ => ⟨a, z', by omega, c⟩
      · simp only [show y ≠ 13 by omega, ite_false]; exact (q y (by omega)).trans (e y hy)
      · simp only [Nat.reduceEqDiff, ite_false] at h14
        obtain ⟨t0, t1, t2, t3⟩ := t h14
        by_cases c : z' = z
        · subst c
          exact ⟨u1, u2, by rw [u3]; omega, t2, t3⟩
        · obtain ⟨a1, a2, a3, a4⟩ := rls t0 z' (by omega)
          exact ⟨by rw [un _ 1 (by omega) (by omega)]; exact a1, by rw [un _ 2 (by omega) (by omega)]; exact a2,
            by rw [un _ 3 (by omega) (by omega)]; exact a3, a4⟩
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_ite (fun ht => wp_skip ?_) fun _ => wp_set ?_)))))))
    · ev S₁ at ht
      rw [e 8 (by decide), l8, ez, r4] at ht
      obtain ⟨t1, t2, t3, t4⟩ := ht
      refine fin _ (fun y hy => by past) ?_ ?_ ?_ <;> ev S₁ <;> try rw [e 8 (by decide), l8, ez, r4]
      · intro h14
        obtain ⟨w1, w2⟩ := ((info_kind h hj).2.2.1 k4).2.rules z hc
        obtain ⟨k, hk, k1, k2, k3⟩ := point h F K w1 t1
        rw [k1, pred_succ (by omega)] at t2
        exact ⟨h14, t3, t4, k, hk, k1, k2, k3.symm, t2⟩
    · refine fin _ (fun y hy => by past) ?_ ?_ ?_ <;> ev S₁ <;> try rw [e 8 (by decide), l8, ez, r4]
      exact nofun
  · rintro m₁ l₁ ⟨o, er, le, nm, e, rls⟩ hc
    ev (o.same S) at hc
    rw [e 9 (by decide), l9] at hc
    have : l₁ 13 = gcAt M j 7 := by omega
    rw [this] at nm rls
    exact hQ m₁ l₁ o er nm e rls

omit h F K in
theorem down_lt : ∀ {d t t' : Nat}, t < 2 ^ 32 → down M t d = some t' → t' < 2 ^ 32
  | 0, _, _, ht, e => by cases e; exact ht
  | d + 1, t, t', _, e => by
    unfold down at e
    split at e
    · exact down_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)) e
    · cases e

/-- What the last cell of a recursor's row says. -/
structure TagOk (M : Mem) (j D c3 : Nat) (c5 c6 c7 : Nat) : Prop where
  lt : c3 < 2 ^ 32
  eta : c3 % 4 = 1 → HeadOf M (c3 / 4) D ∧ 0 < gcAt M j 7 ∧ ∃ s k np, One M s k np ∧ EtaRow M s np ∧
    gcAt M s 0 = c3 / 4 ∧ gcAt M k 0 = grAt M (gcAt M j 4) 0 ∧ gcAt M k 12 = grAt M (gcAt M j 4) 1
  k : c3 % 4 = 2 → c3 / 4 = D ∧ 0 < gcAt M j 7 ∧ grAt M (gcAt M j 4) 1 = 0 ∧ ∃ s k np, Of M s k np ∧ KRow M s np ∧
    gcAt M s 0 = c6 ∧ np = c7 ∧ gcAt M k 0 = grAt M (gcAt M j 4) 0 ∧ Shut M (gcAt M k 6) ∧ down M (gcAt M k 6) np = some c5

/-- What rule K keeps after rule `x`. -/
abbrev after3 (m : Mem) (x a b c : Nat) : Mem := wr (wr (wr m .ru (4 * x + 5) a) .ru (4 * x + 6) b) .ru (4 * x + 7) c

theorem tag_wp (S : Same M m) {i j x D : Nat} (hj : j < constCount M) (hi : i < declCount M) (l0 : l 0 = i)
    (l2 : l 2 = gdAt M i 1 + size M i) (l3 : l 3 = x)
    (l8 : l 8 = gcAt M j 4) (l9 : l 9 = gcAt M j 7) (l12 : l 12 = D) (room : x + gcAt M j 7 < 2 ^ 28)
    (rules : ∀ z < gcAt M j 7, RuleAt M j x (cellU m) z)
    (rows : ∀ j' < constCount M, cellR m j' 0 = 0 → cellR m j' 1 ≠ 0 → TypeRow M j' (cellR m j' 1) (cellR m j' 2) (cellR m j' 3))
    (hQ : ∀ m' l', (m' = m ∨ gcAt M j 7 = 1 ∧ ∃ a b c, m' = after3 m x a b c) → (∀ y, y < 10 → l' y = l y) → TagOk M j D (l' 18) (cellU m' x 5) (cellU m' x 6) (cellU m' x 7) → Q m' l') :
    wp P (fun _ => True) n tagS Q m l := by
  have small := h.small
  have zero : TagOk M j D 0 (cellU m x 5) (cellU m x 6) (cellU m x 7) := ⟨by decide, fun h => (by cases h), fun h => (by cases h)⟩
  -- leaving with the last cell 0
  have out : ∀ l₂ : Loc, (∀ y, y < 10 → l₂ y = l y) → l₂ 18 = 0 → Q m l₂ := fun l₂ q h0 => hQ m l₂ (.inl rfl) q (h0 ▸ zero)
  refine wp_seq (wp_set (wp_when (fun hn => ?_) fun _ => out _ (fun y hy => by past) (by simp [R.set, Exp.eval])))
  ev S at hn
  rw [l9] at hn
  obtain ⟨-, r2, -, -, k, hk, k1, k2, k3, k9⟩ := rules 0 (by omega)
  rw [Nat.add_zero] at k1 k3 r2
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_when (fun h1 => ?_) fun _ => out _ (fun y hy => by past) (by simp [R.set, Exp.eval])))))))))
  ev S at h1
  rw [l8, k1, pred_succ (by omega)] at h1
  have wf := ((info_kind h hk).2.1 h1.2).2
  obtain ⟨s, hs, s1, s2, s3⟩ := point h F K wf.induct h1.1
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))
  have same : ∀ {z np}, One M s z np → gcAt M z 0 = grAt M (gcAt M j 4) 0 → One M s k np := fun {z np} O e => by
    have hz : z < constCount M := by obtain ⟨i, hi, _, _, wk, _⟩ := O.decl; exact wk.count h hi
    have : z = k := name_inj h F hz hk (by rw [constName, constName, e, k3])
    exact this ▸ O
  have big : cellR m s 0 = 0 → cellR m s 1 = grAt M (gcAt M j 4) 0 + 1 → One M s k (cellR m s 2) ∧ TypeRow M s (cellR m s 1) (cellR m s 2) (cellR m s 3) := fun c0 c1 =>
    have T := rows s hs c0 (by rw [c1]; exact Nat.succ_ne_zero _)
    have ⟨z, O, o1, _⟩ := T.one
    ⟨same O (Nat.succ_inj.mp (o1.trans c1)), T⟩
  refine wp_ite (fun h3 => ?_) fun _ => wp_when (fun h3 => ?_) fun _ => out _ (fun y hy => by past) (by simp [R.set, Exp.eval])
  · -- eta
    ev S at h3
    simp (disch := omega) only [l8, k1, s1, pred_succ] at h3
    obtain ⟨c0, c1, h3⟩ := h3
    rw [Nat.mod_eq_of_lt (by have := gr_lt (M := M) (gcAt M j 4) 0; omega)] at c1
    obtain ⟨O, T⟩ := big c0 c1
    have b1 := gr_lt (M := M) (gcAt M j 4) 1
    have h3 : cellR m s 3 / 2 = grAt M (gcAt M j 4) 1 + 1 := by omega
    have f6 := T.eta (by omega)
    have nf : gcAt M k 12 = grAt M (gcAt M j 4) 1 := by
      obtain ⟨z, O', o1, o2⟩ := T.one
      have hz : z < constCount M := by obtain ⟨i, hi, _, _, wk, _⟩ := O'.decl; exact wk.count h hi
      have : z = k := name_inj h F hz hk (by rw [constName, constName, show gcAt M z 0 = grAt M (gcAt M j 4) 0 by omega, k3])
      have := o2 (by omega)
      subst z; omega
    refine wp_seq (wp_set (wp_seq (wp_loop (fun m₁ l₁ => m₁ = m ∧ (∀ y, y < 10 → l₁ y = l y) ∧ l₁ 18 = 0 ∧ l₁ 19 = gcAt M k 3 ∧
      (HeadOf M (gcAt M k 3) (l₁ 23) → HeadOf M (gcAt M k 3) D)) ?_ ?_ ?_)))
    · refine ⟨rfl, fun y hy => by past, by simp [R.set, Exp.eval], ?_, ?_⟩
      · ev S; simp (disch := omega) only [l8, k1, pred_succ]
      · ev S; rw [l12]; exact id
    · rintro _ - _ l₁ ⟨rfl, q, q18, q19, H⟩ hc
      ev S at hc
      refine wp_set ⟨rfl, fun y hy => ?_, by simpa [R.set] using q18, by simpa [R.set] using q19, ?_⟩
      · past; exact q y hy
      · ev S; exact fun H' => H (.app hc H')
    · rintro _ l₁ ⟨rfl, q, q18, q19, H⟩ -
      refine wp_when (fun hc => wp_set ?_) fun _ => out _ q q18
      ev S at hc
      rw [q19] at hc
      have e : l₁ 19 * 2 ^ 2 % 2 ^ 64 = 4 * gcAt M k 3 := by rw [q19]; omega
      refine hQ _ _ (.inl rfl) (fun y hy => ?_) ?_
      · past; exact q y hy
      · ev S
        rw [e, Nat.mod_eq_of_lt (show 4 * gcAt M k 3 + 1 < 2 ^ 64 by omega)]
        have d4 : (4 * gcAt M k 3 + 1) / 4 = gcAt M k 3 := by omega
        refine ⟨by omega, fun _ => ⟨by rw [d4]; exact H (.const hc.1 hc.2.1), by omega, s, k, _, O, f6, by rw [d4, ← s3], k3, nf⟩, fun h => by omega⟩
  · -- K
    ev S at h3
    simp (disch := omega) only [l8, l12, k1, s1, pred_succ] at h3
    obtain ⟨st, g0, dl, sh, w1, w2, w3, w4⟩ := h3
    rw [l0] at w1 w3
    rw [l2] at w2 w4
    have ws : Within M i s := ⟨by omega, w2⟩
    have O : Of M s k (gcAt M (gdAt M i 1) 8) := ⟨⟨i, hi, type_block h hi ws st, ws, ⟨by omega, w4⟩, rfl⟩, s2, st, h1.2, s3⟩
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (down_wp S (by decide) ?_ fun l₄ q₄ d₄ => wp_seq (wp_set (wp_seq (wp_set (wp_seq
      (down_wp S (by decide) ?_ fun l₂ q d => wp_when (fun hd => wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))))) fun _ => out _ (fun y hy => ?_) ?_))))))))))
    · ev S; omega
    · ev S; exact Nat.lt_trans (gc_lt ..) (by decide)
    all_goals
      have low : ∀ y, y ≠ 10 → y ≠ 11 → y ≠ 24 → y ≠ 25 → l₂ y = R.set (R.set (R.set (R.set (R.set (R.set (R.set (R.set l 18 0)
          16 (grAt M (gcAt M j 4) 0)) 17 k) 19 (gcAt M k 3)) 20 (s + 1)) 20 s) 21 (gcAt M s 10)) 22 (grAt M (gcAt M j 4) 1) y := fun y y1 y2 y3 y4 => by
        rw [q y y1 y2]
        simp only [R.set, y1, y2, ite_false]
        rw [q₄ y y3 y4]
        simp only [R.set, y3, y4, ite_false]
        ev S
        simp (disch := omega) only [l8, k1, s1, pred_succ]
    · ev S at hd d d₄
      simp (disch := omega) only [k1, s1, l8, pred_succ, l0] at d d₄
      have q24 : l₂ 24 = l₄ 24 := by rw [q 24 (by decide) (by decide)]; simp only [R.set, Nat.reduceEqDiff, ite_false]
      have q25 : l₂ 25 = l₄ 25 := by rw [q 25 (by decide) (by decide)]; simp only [R.set, Nat.reduceEqDiff, ite_false]
      have q21 : l₂ 21 = gcAt M s 10 := by rw [low 21 (by decide) (by decide) (by decide) (by decide)]; simp [R.set]
      obtain ⟨h11, hk⟩ := hd
      have kr : KRow M s (gcAt M (gdAt M i 1) 8) := by
        rcases hk with ⟨a, b⟩ | ⟨a, b, c⟩
        · rw [q21] at a b; exact .inl ⟨flag_iff.mpr a, flag_iff.mpr b⟩
        · rw [q25] at a
          rw [q24] at b c
          have := d₄ a
          rw [Nat.mod_eq_of_lt (by have := gc_lt (M := M) (gdAt M i 1) 8; have := gc_lt (M := M) s 9; omega)] at this
          exact .inr ⟨_, this, b, c⟩
      have q17 : l₄ 17 = k := by rw [q₄ 17 (by decide) (by decide)]; ev S; simp (disch := omega) only [l8, k1, pred_succ]
      have q00 : l₄ 0 = i := by rw [q₄ 0 (by decide) (by decide)]; simpa [R.set] using l0
      rw [q17, q00] at d
      have d := d h11
      have lt := down_lt (gc_lt ..) d
      have q3 : l₂ 3 = x := by rw [low 3 (by decide) (by decide) (by decide) (by decide)]; simpa [R.set] using l3
      have q12 : l₂ 12 = D := by rw [low 12 (by decide) (by decide) (by decide) (by decide)]; simpa [R.set] using l12
      have q0 : l₂ 0 = i := by rw [low 0 (by decide) (by decide) (by decide) (by decide)]; simpa [R.set] using l0
      have q19 : l₂ 19 = gcAt M s 0 := by
        rw [low 19 (by decide) (by decide) (by decide) (by decide)]; simpa [R.set] using s3
      have S' : ∀ v v', Same M (wr (wr m .ru (4 * x + 5) v) .ru (4 * x + 6) v') := fun v v' => (S.wrU _ _).wrU _ _
      simp only [ruI, gcE, gdE, Exp.eval, R.set, Nat.reduceEqDiff, ite_true, ite_false, q3, q12, q0, q19, wr_ru, (S' _ _).gd, (S' _ _).gc]
      have n8 := gc_lt (M := M) (gdAt M i 1) 8
      have n0 := gc_lt (M := M) s 0
      refine hQ _ _ (.inr ⟨by omega, _, _, _, rfl⟩) (fun y hy => ?_) ?_
      · past
        rw [low y (by omega) (by omega) (by omega) (by omega)]; past
      · simp only [R.set, ite_true]
        rw [show (D * 2 ^ 2 % 2 ^ 64 + 2) % 2 ^ 64 = 4 * D + 2 by omega]
        cells
        have d4 : (4 * D + 2) / 4 = D := by omega
        exact ⟨by omega, fun h => by omega, fun _ => ⟨d4, by omega, g0, s, k, _, O, kr, rfl, rfl, k3, sh, d⟩⟩
    · rw [low y (by omega) (by omega) (by omega) (by omega)]
      past
    · rw [low 18 (by decide) (by decide) (by decide) (by decide)]; simp [R.set]

theorem rec_wp {i j x : Nat} (N : Now M m l i j x) (hk : gcAt M j 1 = 4) :
    wp P (fun _ => True) n recS (End M i j (l 2)) m l := by
  have S := N.part.same
  have small := h.small
  have hj2 : j < 2 ^ 28 := Nat.lt_trans N.hj N.small
  have fresh := N.part.fresh j N.hj (Nat.le_refl _)
  have b8 := gc_lt (M := M) j 8
  have b11 := gc_lt (M := M) j 11
  have b12 := gc_lt (M := M) j 12
  have b9 := gc_lt (M := M) j 9
  have b7 := gc_lt (M := M) j 7
  have room := N.part.room
  have ex := N.next
  have e6 : ((gcAt M j 8 + gcAt M j 11) % 2 ^ 64 + gcAt M j 12) % 2 ^ 64 = gcAt M j 8 + gcAt M j 11 + gcAt M j 12 := by omega
  generalize eq6 : gcAt M j 8 + gcAt M j 11 + gcAt M j 12 = c1 at *
  have e7 : (c1 + gcAt M j 9) % 2 ^ 64 = c1 + gcAt M j 9 := by omega
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set
    (wp_when (fun h1 => ?_) fun _ => N.skip fun y hy => by past))))))))))))
  ev S at h1
  simp only [N.const, e6, e7, ex] at h1
  obtain ⟨q30, xn, shut⟩ := h1
  have xn : x + gcAt M j 7 < 2 ^ 28 := by omega
  refine wp_seq (down_wp S (by decide) ?_ fun l₂ q d => wp_when (fun h2 => ?_) fun _ => N.skip fun y hy => ?_)
  · ev S; rw [N.const, e6, e7]; omega
  swap
  · rw [q y (by omega) (by omega)]
    past
  ev S at h2 d
  simp only [N.const, e6, e7] at d
  have d := d h2.1
  have q' : ∀ y < 5, l₂ y = l y := fun y hy => by
    rw [q y (by omega) (by omega)]
    past
  have q6 : l₂ 6 = c1 := by rw [q 6 (by decide) (by decide)]; ev S; rw [N.const, e6]
  have q7 : l₂ 7 = c1 + gcAt M j 9 := by rw [q 7 (by decide) (by decide)]; ev S; rw [N.const, e6, e7]
  have q8 : l₂ 8 = gcAt M j 4 := by rw [q 8 (by decide) (by decide)]; ev S; rw [N.const]
  have q9 : l₂ 9 = gcAt M j 7 := by rw [q 9 (by decide) (by decide)]; ev S; rw [N.const]
  generalize et : l₂ 10 = t at d h2
  refine wp_seq (wp_set (wp_seq (rules_wp h F K S N.hj hk ((q' 1 (by decide)).trans N.const) ((q' 3 (by decide)).trans ex) q8 q9 xn
    fun m₁ l₃ o er nm q3 rls => ?_)))
  have D3 : l₃ 12 = left (rd M .nd t) := by rw [q3 12 (by decide)]; ev S; rw [et]; rfl
  have k5 : ∀ y < 10, l₃ y = l₂ y := fun y hy => by rw [q3 y (by omega)]; past
  have rr3 : ∀ j k, cellR m₁ j k = cellR m j k := fun j k => er _
  -- the end, with or without a row
  have fin : ∀ (m' : Mem) (l' : Loc), Only m m' j x → Names m m' x (gcAt M j 7) (gcAt M j 0) → (∀ y < 5, l' y = l y) → RowOf M m' (x + gcAt M j 7 + 1) j →
      (cellR m' j 0 ≠ 0 → cellR m' j 2 = x) → l' 9 = gcAt M j 7 →
      wp P (fun _ => True) n (3 ≔ &3 ⊞ &9 ⊞ #1) (End M i j (l 2)) m' l' := by
    intro m' l' o' nm' q' W c2 q9'
    refine wp_set ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [R.set, Exp.eval, Nat.reduceEqDiff, ite_true, ite_false]
    · rw [q' 3 (by decide), ex, q9', show ((x + gcAt M j 7) % 2 ^ 64 + 1) % 2 ^ 64 = x + gcAt M j 7 + 1 by omega]
      refine N.part.step N.hj N.small o' (by omega) (by omega) W (fun y hy h1 h2 => ?_) N.value
      rcases nm' y hy h1 with e | ⟨e, z, hz, e'⟩
      · rw [e] at h2; have := (N.part.owned y hy h2).1; omega
      · exact ⟨by omega, e, fun c => .inl ⟨hk, z, hz, by rw [c2 c]; exact e'⟩⟩
    · rw [q' 4 (by decide)]; exact N.quot.keep o' hj2
    · exact (q' 0 (by decide)).trans N.decl
    · exact (q' 1 (by decide)).trans N.const
    · exact q' 2 (by decide)
  refine wp_seq (wp_when (fun h14 => ?_) fun _ => fin m₁ l₃ o nm (fun y hy => (k5 y (by omega)).trans (q' y hy))
    (Now.zero_row ((rr3 ..).trans (fresh 0 (by decide))) ((rr3 ..).trans (fresh 1 (by decide)))) (fun c => absurd ((rr3 ..).trans (fresh 0 (by decide))) c)
    ((k5 9 (by decide)).trans q9))
  have rls := rls h14
  refine wp_seq (tag_wp h F K (o.same S) N.hj N.hi ((k5 0 (by decide)).trans ((q' 0 (by decide)).trans N.decl))
    ((k5 2 (by decide)).trans ((q' 2 (by decide)).trans N.stop)) ((k5 3 (by decide)).trans ((q' 3 (by decide)).trans ex)) ((k5 8 (by decide)).trans q8)
    ((k5 9 (by decide)).trans q9) D3 xn rls (fun j' hj' h0 h1 => ?_) fun m₂ l₄ hm q4 T => ?_)
  · rw [rr3] at h0 h1 ⊢
    rw [rr3, rr3]
    by_cases c : j' < j
    · exact (N.part.rows j' c).type h0 h1
    · exact absurd (N.part.fresh j' hj' (by omega) 1 (by decide)) h1
  have o₂ : Only m m₂ j x ∧ Names m m₂ x (gcAt M j 7) (gcAt M j 0) ∧ ∀ z < gcAt M j 7, RuleAt M j x (cellU m₂) z := by
    rcases hm with rfl | ⟨n1, v₁, v₂, v₃, rfl⟩
    · exact ⟨o, nm, rls⟩
    · have u : ∀ y k, 4 * y + k < 2 ^ 32 → (4 * y + k < 4 * x + 5 ∨ 4 * x + 7 < 4 * y + k) →
          cellU (after3 m₁ x v₁ v₂ v₃) y k = cellU m₁ y k := fun y k hy hn => by
        cells
      have v : ∀ c, c ≠ .ru → ∀ i, rd (after3 m₁ x v₁ v₂ v₃) c i = rd m₁ c i := fun c hc i => by
        rw [rd_wr_col hc, rd_wr_col hc, rd_wr_col hc]
      refine ⟨⟨fun c h1 h2 i => (v c h2 i).trans (o.cols c h1 h2 i), fun i hi => (v _ (by decide) i).trans (o.first i hi),
        fun j' h1 h2 k h3 => (v _ (by decide) _).trans (o.rr j' h1 h2 k h3), fun y k h => (u y k (by omega) (by omega)).trans (o.ru y k h)⟩,
        fun y hy h1 => by rw [u y 0 (by omega) (by omega)]; exact nm y hy h1, fun z hz => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := rls z hz
      exact ⟨(u (x + z) 1 (by omega) (by omega)).trans a1, (u (x + z) 2 (by omega) (by omega)).trans a2, (u (x + z) 3 (by omega) (by omega)).trans a3, a4⟩
  obtain ⟨o₂, nm₂, rls₂⟩ := o₂
  have q₄ : ∀ y < 10, l₄ y = l₂ y := fun y hy => (q4 y hy).trans (k5 y hy)
  have S₂ := o₂.same S
  refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))))
  simp only [rrI, Exp.eval, wr_rr, q₄ 1 (by decide), q₄ 3 (by decide), q₄ 6 (by decide), q₄ 7 (by decide), q' 1 (by decide), q' 3 (by decide), N.const, ex, q6, q7]
  generalize hm : wr _ .rr (4 * (j + 1) + 0) _ = m'
  have hm : row4 m₂ j ((c1 + gcAt M j 9 + 1) % 2 ^ 64) c1 x (l₄ 18) = m' := hm
  have o' : Only m m' j x := hm ▸ o₂.row4 hj2
  obtain ⟨r0, r1, r2, r3⟩ := hm ▸ row4_at (m := m₂) (a := (c1 + gcAt M j 9 + 1) % 2 ^ 64) (b := c1) (c := x) (d := l₄ 18) hj2
  have u := fun y k => hm ▸ row4_ru (m := m₂) (a := (c1 + gcAt M j 9 + 1) % 2 ^ 64) (b := c1) (c := x) (d := l₄ 18) (j := j) y k
  rw [show (c1 + gcAt M j 9 + 1) % 2 ^ 64 % 2 ^ 32 = c1 + gcAt M j 9 + 1 by omega] at r0
  rw [Nat.mod_eq_of_lt (by omega)] at r1 r2
  rw [Nat.mod_eq_of_lt T.lt] at r3
  refine fin m' l₄ o' (fun y hy h1 => by rw [u]; exact nm₂ y hy h1) (fun y hy => (q₄ y (by omega)).trans (q' y hy)) ⟨fun h0 => by omega, fun _ => .inl ⟨by omega, ?_⟩⟩
    (fun _ => r2) ((q₄ 9 (by decide)).trans q9)
  rw [r0, r1, r2, r3]
  refine ⟨hk, eq6.symm, ⟨t, d, rfl, h2.2, fun h => (T.eta h).1, fun h => (T.k h).1⟩, shut, fun z hz => ?_, fun h => (T.eta h).2, fun h => ?_⟩
  · obtain ⟨a1, a2, a3, a4, k, hk, -, -, a5⟩ := rls₂ z hz
    exact ⟨(u ..).trans a1, (u ..).trans a2, (u ..).trans a3, a4, k, hk, a5⟩
  · obtain ⟨-, n0, g0, s, k, np, O, kr, a1, a2, e1, e2, e3⟩ := T.k h
    exact ⟨n0, g0, s, k, np, O, kr, (u x 6) ▸ a1, (u x 7) ▸ a2, e1, e2, (u x 5) ▸ e3⟩

/-! ### All constants -/

theorem one_wp {i j x : Nat} (p : Part M m j x) (mk : MkOk M m (l 4) j) (l0 : l 0 = i) (l1 : l 1 = j)
    (l2 : l 2 = gdAt M i 1 + size M i) (l3 : l 3 = x) (hi : i < declCount M) (hw : Within M i j) :
    wp P (fun _ => True) n oneS (End M i j (l 2)) m l := by
  have S := p.same
  have small := h.small
  have hj := hw.count h hi
  have j1 : (j + 1) % 2 ^ 64 = j + 1 := by omega
  have key : (rd M .ck (j + 1) = 4 → rd M .cp (j + 1) ≠ 0 → Shut M (rd M .cp (j + 1) - 1)) →
      wp P (fun _ => True) n (when (bitE 0 (gcE &1 10) ≐ #0) (5 ≔ gcE &1 1 ;;
        .ite (&5 ≐ #2) typeS (.ite (&5 ≐ #3) ctorS (.ite (&5 ≐ #4) recS (.ite (&5 ≐ #5) quotS defS))))) (End M i j (l 2)) m l := by
    intro val
    have N : Now M m l i j x := ⟨p, mk, l0, l1, l2, l3, hi, hw, hj, small.2.1, val⟩
    refine wp_when (fun hc => ?_) fun _ => N.skip fun _ _ => rfl
    ev S at hc
    rw [l1] at hc
    have hc : flag M j 0 = false := by
      cases e : flag M j 0 with
      | false => rfl
      | true => have := flag_iff.mp e; omega
    refine wp_seq (wp_set ?_)
    have N' : Now M m (R.set l 5 ((gcE &1 1).eval m l)) i j x := ⟨p, mk, l0, l1, l2, l3, hi, hw, hj, small.2.1, val⟩
    have e5 : ∀ v, (Cnd.eq &5 #v).holds m (R.set l 5 ((gcE &1 1).eval m l)) → gcAt M j 1 = v := fun v hv => by
      ev S at hv; rwa [l1] at hv
    exact wp_ite (fun h2 => type_wp h N' hc (e5 _ h2)) fun _ => wp_ite (fun _ => ctor_wp N') fun _ =>
      wp_ite (fun h4 => rec_wp h F K N' (e5 _ h4)) fun _ => wp_ite (fun h5 => quot_wp h N' (e5 _ h5)) fun _ => def_wp N'
  refine wp_seq (wp_when (fun h1 => wp_need fun h2 => key fun _ _ => ?_) fun h1 => key fun a b => absurd ?_ h1)
  · ev S at h1 h2
    rw [l1, j1] at h1 h2
    have := rd_lt M .cp (j + 1)
    rwa [sub_eval (Nat.one_le_iff_ne_zero.mpr h1.2) (Nat.lt_trans this (by decide))] at h2
  · ev S
    rw [l1, j1]; exact ⟨a, b⟩

/-- Before the first rows. -/
theorem Part.zero (h0 : ∀ i, rd M .rr i = 0) (h1 : ∀ i, rd M .ru i = 0) : Part M M 0 4 where
  same := ⟨fun _ _ _ _ => rfl⟩
  first i _ := h0 i
  room := by decide
  fresh _ _ _ _ _ := h0 _
  rows _ h := absurd h (Nat.not_lt_zero _)
  owned _ _ h := absurd (h1 _) h
  values _ h := absurd h (Nat.not_lt_zero _)

/-- The program leaves the rows of reduction filled. -/
theorem rows_ok (h0 : ∀ i, rd M .rr i = 0) (h1 : ∀ i, rd M .ru i = 0) :
    wp P (fun _ => True) n recrowsP (fun m _ => Filled M m ∧ Lits M) M l := by
  have small := h.small
  refine wp_seq (lits_wp fun l lits =>
    wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_))))))))
  refine wp_loop (fun m l => l 0 ≤ declCount M ∧ l 1 = gdAt M (l 0) 1 ∧ Part M m (l 1) (l 3) ∧ MkOk M m (l 4) (l 1)) ?_ ?_ ?_
  · refine ⟨Nat.zero_le _, h.first.symm, Part.zero h F K h0 h1, .inl rfl⟩
  · rintro _ - m l ⟨e0, e1, p, mk⟩ hc
    have S := p.same
    have hc : l 0 < declCount M := by have := hc; simp only [C, Cnd.holds, Exp.eval, S.gl] at this; exact this
    have next := (h.wf _ hc).next
    refine wp_seq (wp_set (wp_seq (wp_loop (fun m₁ l₁ => l₁ 0 = l 0 ∧ l₁ 2 = gdAt M (l 0) 1 + size M (l 0) ∧ gdAt M (l 0) 1 ≤ l₁ 1 ∧
      l₁ 1 ≤ gdAt M (l 0) 1 + size M (l 0) ∧ Part M m₁ (l₁ 1) (l₁ 3) ∧ MkOk M m₁ (l₁ 4) (l₁ 1)) ?_ ?_ ?_)))
    · refine ⟨rfl, ?_, Nat.le_of_eq e1.symm, by show l 1 ≤ _; omega, p, mk⟩
      ev S; rw [show (l 0 + 1) % 2 ^ 64 = l 0 + 1 by omega]; exact next
    · rintro _ - m₁ l₁ ⟨a0, a2, a1, a3, p₁, mk₁⟩ hc₁
      have hc₁ : l₁ 1 < l₁ 2 := hc₁
      refine wp_seq (wp_mono (one_wp h F K p₁ mk₁ a0 rfl a2 rfl hc ⟨a1, a2 ▸ hc₁⟩) fun m₂ l₂ ⟨p₂, mk₂, b0, b1, b2⟩ => wp_set ?_)
      have wc := (show Within M (l 0) (l₁ 1) from ⟨a1, a2 ▸ hc₁⟩).count h hc
      simp only [R.set, Exp.eval, Nat.reduceEqDiff, Nat.zero_ne_one, ite_true, ite_false, b1]
      rw [show (l₁ 1 + 1) % 2 ^ 64 = l₁ 1 + 1 by omega]
      exact ⟨b0, b2.trans a2, by omega, by omega, p₂, mk₂⟩
    · rintro m₁ l₁ ⟨a0, a2, a1, a3, p₁, mk₁⟩ hc₁
      have hc₁ : ¬ l₁ 1 < l₁ 2 := hc₁
      refine wp_set ?_
      simp only [R.set, Exp.eval, Nat.reduceEqDiff, Nat.one_ne_zero, ite_true, ite_false, a0]
      rw [show (l 0 + 1) % 2 ^ 64 = l 0 + 1 by omega]
      exact ⟨hc, by omega, p₁, mk₁⟩
  · rintro m l ⟨e0, e1, p, mk⟩ hc
    have hc : ¬ l 0 < declCount M := fun h => hc (by simp only [C, Cnd.holds, Exp.eval, p.same.gl]; exact h)
    have : l 0 = declCount M := by omega
    rw [this, h.last] at e1
    rw [e1] at p
    have room := p.room
    refine ⟨⟨fun c a b _ => p.same.eq c a b, p.first, fun j hj => (p.rows j hj).keep (.refl m (constCount M) (l 3)) (by omega) hj (by omega), fun y hy hy0 => ?_, p.values⟩, lits⟩
    obtain ⟨-, j, hj, r⟩ := p.owned y hy hy0
    exact ⟨j, hj, r⟩

end

end Soulgem.GateR.Red
