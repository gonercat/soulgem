module

public import Soulgem.Checker.Numbers.Mac

/-! The rows of the product and what they add up to. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m₀ m₁ m' m'' : Mem} {G G' : Ghost}
variable {Q : Mem → Loc → Prop} {l : Loc}

/-- Places and lengths of the three numbers and of the result. -/
structure Lay where
  (ax kx ay ky aw kw z N : Nat) (loc : Loc)

structure Lay.At (q : Lay) (l : Loc) : Prop where
  ax : l 3 = q.ax
  kx : l 4 = q.kx
  ay : l 5 = q.ay
  ky : l 6 = q.ky
  aw : l 7 = q.aw
  kw : l 8 = q.kw
  z : l 9 = q.z
  N : l 10 = q.N
  rest : ∀ y, y < 3 ∨ y = 16 ∨ 17 < y → l y = q.loc y

/-- The locals of a loop. -/
def work (y : Nat) : Prop := 10 < y ∧ y < 18 ∧ y ≠ 16

theorem Lay.At.of {q : Lay} {l l' : Loc} (h : q.At l) (e : ∀ y, ¬ work y → l' y = l y) : q.At l' :=
  ⟨(e 3 (by unfold work; omega)).trans h.ax, (e 4 (by unfold work; omega)).trans h.kx, (e 5 (by unfold work; omega)).trans h.ay,
    (e 6 (by unfold work; omega)).trans h.ky, (e 7 (by unfold work; omega)).trans h.aw, (e 8 (by unfold work; omega)).trans h.kw,
    (e 9 (by unfold work; omega)).trans h.z, (e 10 (by unfold work; omega)).trans h.N,
    fun y hy => (e y (by unfold work; omega)).trans (h.rest y hy)⟩

theorem Lay.At.set {q : Lay} {l : Loc} (h : q.At l) {y v : Nat} (hy : work y) : q.At (R.set l y v) :=
  h.of fun x hx => by rw [R.set, ite_eq_right]; rintro rfl; exact hx hy

structure Lay.Pre (q : Lay) (m : Mem) (x y w : Nat) : Prop where
  x : Opd m q.ax q.kx x
  y : Opd m q.ay q.ky y
  w : Opd m q.aw q.kw w
  ax : q.ax + q.kx ≤ q.z ∨ q.z + q.N ≤ q.ax
  ay : q.ay + q.ky ≤ q.z ∨ q.z + q.N ≤ q.ay
  aw : q.aw + q.kw ≤ q.z ∨ q.z + q.N ≤ q.aw
  top : q.z + q.N < 2 ^ 32

/-- What a loop leaves: `v` at the place of the result. -/
structure Lay.Res (q : Lay) (m : Mem) (v : Nat) (m' : Mem) (l' : Loc) : Prop where
  upto : Upto q.z q.N m m'
  z : l' 9 = q.z
  N : 0 < l' 10 ∧ l' 10 ≤ q.N
  eq : digits (cells m' q.z) (l' 10) = v
  rest : ∀ y, y < 3 ∨ y = 16 ∨ 17 < y → l' y = q.loc y

variable {q : Lay} {x y w : Nat}

/-- One column of a row. `e` is `p` and the old cell and the carry. -/
theorem wp_put (h : q.Pre m₁ x y w) (hm : Upto q.z q.N m₁ m) (hq : q.At l) {i j p : Nat} {e : Exp}
    (h17 : l 17 = q.z + i) (h13 : l 13 = j) (hj : i + j < q.N)
    (he : e.eval m l = p + cells m q.z (i + j) + l 14)
    (hQ : ∀ m' l', Upto q.z q.N m₁ m' → q.At l' → (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → l' y = l y) → l' 13 = j + 1 →
      l' 14 = (p + cells m q.z (i + j) + l 14) / 2 ^ 32 →
      digits (cells m' q.z) q.N + l' 14 * (2 ^ 32) ^ (i + j + 1) =
        digits (cells m q.z) q.N + (p + l 14) * (2 ^ 32) ^ (i + j) → Q m' l') :
    wp (prog X) (fun _ => True) n (macP.put e) Q m l := by
  have ht := h.top
  have e1 : (q.z + i + j) % 2 ^ 64 = q.z + (i + j) := by omega
  have e2 : (j + 1) % 2 ^ 64 = j + 1 := by omega
  refine wp_seq (wp_set (wp_seq (wp_digit (Nat.le_of_lt ht) hj ?_ fun m' u c1 c2 => wp_seq (wp_set (wp_set ?_)))))
  · evloc [h17, h13, e1]
  evloc [h13, he, e2] at c1 ⊢
  refine hQ _ _ (hm.trans u)
    (hq.of fun y hy => ?_) (fun y h1 h2 h3 => ?_) ?_ ?_ ?_
  · unfold work at hy; simp only [set]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [set, h1, h2, h3, ite_false]
  · simp only [set, ite_true]
  · simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
  · simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
    exact digits_col hj c2 c1

/-- Digits `j₀` to `j` of the second number times `d` are added from `i` on. -/
structure RowUpTo (q : Lay) (m₁ m₀ : Mem) (l₀ : Loc) (i d j₀ j : Nat) (m : Mem) (l : Loc) : Prop where
  le : j ≤ q.ky
  upto : Upto q.z q.N m₁ m
  lay : q.At l
  same : l 11 = l₀ 11 ∧ l 12 = d ∧ l 17 = q.z + i
  high : ∀ a < q.N, i + q.ky ≤ a → cells m q.z a = cells m₀ q.z a
  carry : l 14 < 2 ^ 32
  eq : digits (cells m q.z) q.N + l 14 * (2 ^ 32) ^ (i + j) + d * digits (cells m₁ q.ay) j₀ * (2 ^ 32) ^ i =
    digits (cells m₀ q.z) q.N + d * digits (cells m₁ q.ay) j * (2 ^ 32) ^ i

theorem RowUpTo.next {i d j₀ j t : Nat} {l₀ l' : Loc} (a : RowUpTo q m₁ m₀ l₀ i d j₀ j m l) (hd : d < 2 ^ 32) (hj : j < q.ky) (hN : i + j < q.N)
    (ht : t = d * cells m₁ q.ay j + cells m q.z (i + j) + l 14) (u : Upto q.z q.N m m') (c1 : cells m' q.z (i + j) = t % 2 ^ 32)
    (c2 : ∀ a < q.N, a ≠ i + j → cells m' q.z a = cells m q.z a) (f : ∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → l' y = l y)
    (h14 : l' 14 = t / 2 ^ 32) : RowUpTo q m₁ m₀ l₀ i d j₀ (j + 1) m' l' := by
  have b1 := cells_lt m₁ q.ay j
  have b2 := cells_lt m q.z (i + j)
  have b3 : d * cells m₁ q.ay j ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have b4 := a.carry
  refine ⟨hj, a.upto.trans u, a.lay.of fun y hy => f y ?_ ?_ ?_, ⟨(f _ (by decide) (by decide) (by decide)).trans a.same.1, (f _ (by decide) (by decide) (by decide)).trans a.same.2.1,
    (f _ (by decide) (by decide) (by decide)).trans a.same.2.2⟩, fun b hb hb' => (c2 b hb (by omega)).trans (a.high b hb hb'), by rw [h14]; omega, ?_⟩
  iterate 3 (rintro rfl; exact hy (by unfold work; omega))
  have e := digits_put hN c2
  rw [c1] at e
  have s := split_pow (2 ^ 32) t (i + j)
  have a8 := a.eq
  rw [h14, ← Nat.add_assoc, digits]
  have e1 : d * (digits (cells m₁ q.ay) j + cells m₁ q.ay j * (2 ^ 32) ^ j) * (2 ^ 32) ^ i =
    d * digits (cells m₁ q.ay) j * (2 ^ 32) ^ i + d * cells m₁ q.ay j * (2 ^ 32) ^ (i + j) := by rw [Nat.pow_add]; grind
  have e2 : t * (2 ^ 32) ^ (i + j) = d * cells m₁ q.ay j * (2 ^ 32) ^ (i + j) + cells m q.z (i + j) * (2 ^ 32) ^ (i + j) +
    l 14 * (2 ^ 32) ^ (i + j) := by rw [ht]; grind
  omega

theorem wp_run (h : q.Pre m₁ x y w) (hq : q.At l) (hm : Upto q.z q.N m₁ m) {i d j₀ : Nat} (hi : i + q.ky < q.N) (hd : d < 2 ^ 32)
    (h12 : l 12 = d) (h17 : l 17 = q.z + i) (h13 : l 13 = j₀) (hj₀ : j₀ ≤ q.ky) (h14 : l 14 = 0)
    (hQ : ∀ m' l', l' 13 = q.ky → RowUpTo q m₁ m l i d j₀ q.ky m' l' → Q m' l') : wp (prog X) (fun _ => True) n macP.run Q m l := by
  have ht := h.top
  have hz := h.y.le
  have hz' := h.ay
  have read : ∀ {j m' l'}, RowUpTo q m₁ m l i d j₀ j m' l' → j < q.ky → rd m' .av ((q.ay + j) % 2 ^ 64) = cells m₁ q.ay j := fun {j m' l'} a hj => by
    rw [Nat.mod_eq_of_lt (by omega : q.ay + j < 2 ^ 64)]; exact a.upto.cells (by omega) (by omega)
  have sum : ∀ {j m' l'}, RowUpTo q m₁ m l i d j₀ j m' l' → j < q.ky →
      ((d * cells m₁ q.ay j % 2 ^ 64 + cells m' q.z (i + j)) % 2 ^ 64 + l' 14) % 2 ^ 64 = d * cells m₁ q.ay j + cells m' q.z (i + j) + l' 14 := fun {j m' l'} a hj => by
    have b1 := cells_lt m₁ q.ay j
    have b2 := cells_lt m' q.z (i + j)
    have b3 : d * cells m₁ q.ay j ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have b4 := a.carry
    omega
  refine wp_seq (wp_eights (M := q.ky) (RowUpTo q m₁ m l i d j₀) h13
    ⟨hj₀, hm, hq, ⟨rfl, h12, h17⟩, fun _ _ _ => rfl, by rw [h14]; decide, by rw [h14]; omega⟩ (fun j m' l' a _ => ⟨a.lay.ky, by have := a.le; omega⟩)
    (fun j m' l' v a => ⟨a.le, a.upto, a.lay.set (by unfold work; omega), by evloc; exact a.same, a.high, by evloc; exact a.carry, by evloc; exact a.eq⟩)
    (fun j k m' l' n' _ hk e hc a => ?_) fun j m' l' _ e a => ?_)
  · have hj : j + k < q.ky := by omega
    have e1 : ((q.ay + j) % 2 ^ 64 + k) % 2 ^ 64 = (q.ay + (j + k)) % 2 ^ 64 := by omega
    have e2 : (((q.z + i) + j) % 2 ^ 64 + k) % 2 ^ 64 = q.z + (i + (j + k)) := by omega
    refine wp_seq (wp_set (wp_seq (wp_store (wp_set ?_))))
    evloc [e, a.same.2.1, a.same.2.2, a.lay.ay, e1, e2, read a hj]
    change _ ∧ RowUpTo q m₁ m l i d j₀ (j + k + 1) (wr m' .av _ (((d * cells m₁ q.ay (j + k) % 2 ^ 64 + cells m' q.z (i + (j + k))) % 2 ^ 64 + l' 14) % 2 ^ 64)) _
    rw [sum a hj]
    have c := cells_wr (m := m') (v := d * cells m₁ q.ay (j + k) + cells m' q.z (i + (j + k)) + l' 14) (Nat.le_of_lt ht) (by omega : i + (j + k) < q.N)
    refine ⟨trivial, a.next hd hj (by omega) rfl (.wr _ (Nat.le_add_right _ _) (by omega) (by omega)) c.1 c.2 (fun y h1 h2 h3 => ?_) ?_⟩
    · simp only [set, h2, h3, ite_false]
    · simp only [set, ite_true]; exact congrArg (· / 2 ^ 32) (sum a hj)
  refine wp_loop (fun m' l' => ∃ j, l' 13 = j ∧ RowUpTo q m₁ m l i d j₀ j m' l') ⟨j, e, a⟩ ?_ ?_
  · rintro k - m' l' ⟨j, e, a⟩ hc
    evloc [a.lay.ky, e] at hc
    have e1 : (j + 1) % 2 ^ 64 = j + 1 := by omega
    have e2 : (q.z + i + j) % 2 ^ 64 = q.z + (i + j) := by omega
    refine wp_seq (wp_set (wp_seq (wp_digit (Nat.le_of_lt ht) (by omega : i + j < q.N) ?_ fun m₂ u c1 c2 => wp_seq (wp_set (wp_set ?_)))))
    · evloc [a.same.2.2, e, e2]
    evloc [e, a.same.2.1, a.same.2.2, a.lay.ay, e1, e2, read a hc] at c1 ⊢
    change cells m₂ q.z (i + j) = ((d * cells m₁ q.ay j % 2 ^ 64 + cells m' q.z (i + j)) % 2 ^ 64 + l' 14) % 2 ^ 64 % _ at c1
    rw [sum a hc] at c1
    refine ⟨_, rfl, a.next hd hc (by omega) rfl u c1 c2 (fun y h1 h2 h3 => ?_) ?_⟩
    · simp only [set, h1, h2, h3, ite_false]
    · simp only [set, Nat.reduceEqDiff, ite_true, ite_false]; exact congrArg (· / 2 ^ 32) (sum a hc)
  · rintro m' l' ⟨j, e, a⟩ hc
    evloc [a.lay.ky, e] at hc
    have := a.le
    obtain rfl : j = q.ky := by omega
    exact hQ _ _ e a

/-- A row adds a digit times `y`. -/
theorem wp_row (h : q.Pre m₁ x y w) (hxy : q.kx + q.ky < q.N) (hm : Upto q.z q.N m₁ m) (hq : q.At l) {i d : Nat} (hi : i < q.kx)
    (hd : d < 2 ^ 32) (h12 : l 12 = d) (h17 : l 17 = q.z + i) (h13 : l 13 = 0) (h14 : l 14 = 0)
    (hQ : ∀ m' l', Upto q.z q.N m₁ m' → q.At l' → l' 11 = l 11 →
      digits (cells m' q.z) q.N = digits (cells m q.z) q.N + d * y * (2 ^ 32) ^ i → Q m' l') :
    wp (prog X) (fun _ => True) n macP.row Q m l := by
  have ht := h.top
  refine wp_seq (wp_run h hq hm (by omega) hd h12 h17 h13 (Nat.zero_le _) h14 fun m₂ l₂ e a => ?_)
  let J (m' : Mem) (l' : Loc) (j : Nat) : Prop := Upto q.z q.N m₁ m' ∧ q.At l' ∧ l' 11 = l 11 ∧ l' 17 = q.z + i ∧ l' 13 = j ∧
    digits (cells m' q.z) q.N + l' 14 * (2 ^ 32) ^ (i + j) = digits (cells m q.z) q.N + d * y * (2 ^ 32) ^ i ∧ l' 14 < 2 ^ 32
  have a8 := a.eq
  rw [h.y.eq, digits, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at a8
  refine wp_loop (fun m' l' => ∃ j, i + j ≤ q.N ∧ J m' l' j) ⟨_, by omega, a.upto, a.lay, a.same.1, a.same.2.2, e, a8, a.carry⟩ ?_ ?_
  · rintro k - m' l' ⟨j, hj, a1, a2, a3, a5, a6, a8, a7⟩ -
    refine wp_seq (wp_need fun hc => ?_)
    evloc [a2.z, a2.N, a5, a6] at hc
    have b2 := cells_lt m' q.z (i + j)
    have hj' : i + j < q.N := by omega
    refine wp_put h a1 a2 (p := 0) a5 a6 hj' ?_ fun m₂ l₂ c1 c2 c3 c4 c5 c6 => ?_
    · evloc [a5, a6]
      have e2 : (q.z + i + j) % 2 ^ 64 = q.z + (i + j) := by omega
      rw [e2]
      change (cells m' q.z (i + j) + l' 14) % 2 ^ 64 = _
      omega
    · refine ⟨j + 1, by omega, c1, c2, (c3 _ (by decide) (by decide) (by decide)).trans a3,
        (c3 _ (by decide) (by decide) (by decide)).trans a5, c4, ?_, by rw [c5]; omega⟩
      rw [← Nat.add_assoc, c6, Nat.zero_add]; exact a8
  · rintro m' l' ⟨j, -, a1, a2, a3, -, -, a8, -⟩ hc
    evloc [Classical.not_not] at hc
    rw [hc, Nat.zero_mul, Nat.add_zero] at a8
    exact hQ _ _ a1 a2 a3 a8

theorem wp_rows (h : q.Pre m₁ x y w) (hxy : q.kx + q.ky < q.N) (hm : Upto q.z q.N m₁ m) (hq : q.At l) (hw : digits (cells m q.z) q.N = w)
    (hQ : ∀ m' l', Upto q.z q.N m₁ m' → q.At l' → digits (cells m' q.z) q.N = x * y + w → Q m' l') :
    wp (prog X) (fun _ => True) n macP.rows Q m l := by
  have ht := h.top
  have hz := h.x.le
  have hz' := h.ax
  refine wp_seq (wp_set (wp_loop (fun m' l' => Upto q.z q.N m₁ m' ∧ q.At l' ∧ ∃ i ≤ q.kx, l' 11 = i ∧
    digits (cells m' q.z) q.N = digits (cells m₁ q.ax) i * y + w) ?_ ?_ ?_))
  · exact ⟨hm, hq.set (by unfold work; omega), 0, Nat.zero_le _, rfl, by rw [hw]; simp [digits]⟩
  · rintro k - m' l' ⟨a1, a2, i, hi, a3, a4⟩ hc
    evloc [a2.kx, a3] at hc
    refine wp_seq (wp_loop (fun m₂ l' => m₂ = m' ∧ q.At l' ∧ ∃ i < q.kx, l' 11 = i ∧
      digits (cells m' q.z) q.N = digits (cells m₁ q.ax) i * y + w) ⟨rfl, a2, i, hc, a3, a4⟩ ?_ ?_)
    · rintro k - m' l' ⟨rfl, a2, i, hi, a3, a4⟩ ⟨c1, c2⟩
      evloc [a2.kx, a3] at c1
      refine wp_set ⟨rfl, a2.set (by unfold work; omega), i + 4, by omega, by evloc [a3]; omega, ?_⟩
      rw [a4, digits_skip 4 fun k hk => ?_]
      have := zero4_zero c2 k hk
      evloc [a2.ax, a3] at this
      rw [← a1.cells (by omega) (by omega), ← this, cells]; congr 1; omega
    rintro m' l' ⟨rfl, a2, i, hc, a3, a4⟩ -
    have ex : cells m' q.ax i = cells m₁ q.ax i := a1.cells (by omega) (by omega)
    have ed : rd m' .av ((q.ax + i) % 2 ^ 64) = cells m₁ q.ax i := by
      rw [Nat.mod_eq_of_lt (by omega : q.ax + i < 2 ^ 64)]; exact ex
    refine wp_seq (wp_set (wp_seq (wp_when (fun _ => wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))) fun h0 => ?_)))
    rotate_left
    · evloc [a2.ax, a3, ed, Classical.not_not] at h0
      refine wp_set ⟨a1, (a2.set (by unfold work; omega)).set (by unfold work; omega), i + 1, hc, ?_, ?_⟩
      · evloc [a3]; omega
      · rw [a4, digits, h0, Nat.zero_mul, Nat.add_zero]
    refine wp_row h hxy a1 (i := i) (d := cells m₁ q.ax i) ((((a2.set (by unfold work; omega)).set (by unfold work; omega)).set (by unfold work; omega)).set (by unfold work; omega))
      hc (cells_lt _ _ _) ?_ ?_ ?_ ?_ fun m₂ l₂ b1 b2 b3 b4 => ?_
    · evloc [a2.ax, a3]
      exact ed
    · evloc [a2.z, a3]; omega
    · evloc
    · evloc
    · refine wp_set ⟨b1, b2.set (by unfold work; omega), i + 1, hc, ?_, ?_⟩
      · evloc at b3 ⊢; rw [b3, a3]; omega
      · rw [b4, a4, digits]; grind
  · rintro m' l' ⟨a1, a2, i, hi, a3, a4⟩ hc
    evloc [a2.kx, a3] at hc
    obtain rfl : i = q.kx := by omega
    exact hQ _ _ a1 a2 (by rw [a4, h.x.eq])

/-- The squares of the first `n` digits. -/
def squares (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => squares f n + f n * f n * (2 ^ 32) ^ (2 * n)

theorem wp_half (h : q.Pre m₁ x x 0) (e1 : q.ax = q.ay) (e2 : q.kx = q.ky) (hxy : q.kx + q.ky < q.N) (hm : Upto q.z q.N m₁ m) (hq : q.At l)
    (hw : ∀ a < q.N, cells m q.z a = 0)
    (hQ : ∀ m' l', Upto q.z q.N m₁ m' → q.At l' → (∀ a < q.N, 2 * q.kx ≤ a → cells m' q.z a = 0) →
      2 * digits (cells m' q.z) q.N + squares (cells m₁ q.ax) q.kx = x * x → Q m' l') :
    wp (prog X) (fun _ => True) n macP.half Q m l := by
  have ht := h.top
  have hz := h.x.le
  have hz' := h.ax
  have ex := h.x.eq
  refine wp_seq (wp_set (wp_loop (fun m' l' => Upto q.z q.N m₁ m' ∧ q.At l' ∧ ∃ i ≤ q.kx, l' 11 = i ∧ (∀ a < q.N, i + q.kx ≤ a → cells m' q.z a = 0) ∧
    2 * digits (cells m' q.z) q.N + squares (cells m₁ q.ax) i + digits (cells m₁ q.ax) i * digits (cells m₁ q.ax) i =
      2 * (digits (cells m₁ q.ax) i * x)) ?_ ?_ ?_))
  · refine ⟨hm, hq.set (by unfold work; omega), 0, Nat.zero_le _, rfl, fun a ha _ => hw a ha, ?_⟩
    rw [digits_pad (Nat.zero_le _) fun i hi _ => hw i hi]; simp [digits, squares]
  · rintro k - m' l' ⟨a1, a2, i, hi, a3, a4, a5⟩ hc
    evloc [a2.kx, a3] at hc
    have ed : rd m' .av ((q.ax + i) % 2 ^ 64) = cells m₁ q.ax i := by
      rw [Nat.mod_eq_of_lt (by omega : q.ax + i < 2 ^ 64)]; exact a1.cells (by omega) (by omega)
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))
    refine wp_run h (i := i) (d := cells m₁ q.ax i) (j₀ := i + 1) ((((a2.set (by unfold work; omega)).set (by unfold work; omega)).set (by unfold work; omega)).set (by unfold work; omega))
      a1 (by omega) (cells_lt _ _ _) ?_ ?_ ?_ (by omega) ?_ fun m₂ l₂ e13 r => ?_
    · evloc [a2.ax, a3]; exact ed
    · evloc [a2.z, a3]; omega
    · evloc [a3]; omega
    · evloc
    have hN : i + q.ky < q.N := by omega
    have e : (q.z + i + q.ky) % 2 ^ 64 = q.z + (i + q.ky) := by omega
    have c := cells_wr (m := m₂) (v := l₂ 14) (Nat.le_of_lt ht) hN
    have z := (r.high _ hN (Nat.le_refl _)).trans (a4 _ hN (by omega))
    have r11 := r.same.1
    evloc [a3] at r11
    refine wp_seq (wp_store (wp_set ?_))
    evloc [r.same.2.2, e13, e, r11]
    refine ⟨r.upto.trans (.wr _ (Nat.le_add_right _ _) (by omega) (by omega)), r.lay.set (by unfold work; omega), i + 1, hc, by omega, fun a h1 h2 => ?_, ?_⟩
    · rw [c.2 a h1 (by omega), r.high a h1 (by omega)]; exact a4 a h1 (by omega)
    · have d1 := digits_put hN c.2
      rw [z, c.1, Nat.mod_eq_of_lt r.carry] at d1
      have d2 := r.eq
      rw [← e1, show digits (cells m₁ q.ax) q.ky = x from e2 ▸ ex] at d2
      simp only [digits, squares] at d2 ⊢
      generalize digits (cells m₁ q.ax) i = X at *
      generalize cells m₁ q.ax i = d at *
      generalize digits (cells m' q.z) q.N = D at *
      generalize digits (cells (wr m₂ .av (q.z + (i + q.ky)) (l₂ 14)) q.z) q.N = D' at d1 ⊢
      generalize digits (cells m₂ q.z) q.N = D₂ at *
      generalize squares (cells m₁ q.ax) i = S at *
      have p : (2 ^ 32) ^ (2 * i) = (2 ^ 32) ^ i * (2 ^ 32) ^ i := by rw [Nat.two_mul, Nat.pow_add]
      rw [p]
      generalize (2 ^ 32) ^ i = b at *
      have f1 : D' + d * (X + d * b) * b = D + d * x * b := by omega
      have g1 : d * (X + d * b) * b = X * (d * b) + d * b * (d * b) := by grind
      have g2 : (X + d * b) * (X + d * b) = X * X + 2 * (X * (d * b)) + d * b * (d * b) := by grind
      have g3 : (X + d * b) * x = X * x + d * x * b := by grind
      have g4 : d * d * (b * b) = d * b * (d * b) := by grind
      rw [g2, g3, g4]
      omega
  · rintro m' l' ⟨a1, a2, i, hi, a3, a4, a5⟩ hc
    evloc [a2.kx, a3] at hc
    obtain rfl : i = q.kx := by omega
    rw [ex] at a5
    exact hQ _ _ a1 a2 (fun a h1 h2 => a4 a h1 (by omega)) (by omega)

theorem wp_twice (h : q.Pre m₁ x x 0) (hxy : 2 * q.kx < q.N) (hm : Upto q.z q.N m₁ m) (hq : q.At l) (hx : x < (2 ^ 32) ^ q.kx)
    (hz0 : ∀ a < q.N, 2 * q.kx ≤ a → cells m q.z a = 0) (hs : 2 * digits (cells m q.z) q.N + squares (cells m₁ q.ax) q.kx = x * x)
    (hQ : ∀ m' l', Upto q.z q.N m₁ m' → q.At l' → digits (cells m' q.z) q.N = x * x → Q m' l') :
    wp (prog X) (fun _ => True) n macP.twice Q m l := by
  have ht := h.top
  have hz := h.x.le
  have hz' := h.ax
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))
  refine wp_loop (fun m' l' => Upto q.z q.N m₁ m' ∧ q.At l' ∧ ∃ i ≤ q.kx, l' 11 = i ∧ l' 17 = q.z + 2 * i ∧ l' 14 ≤ 3 ∧
    (∀ a < q.N, 2 * i ≤ a → cells m' q.z a = cells m q.z a) ∧
    digits (cells m' q.z) (2 * i) + l' 14 * (2 ^ 32) ^ (2 * i) = 2 * digits (cells m q.z) (2 * i) + squares (cells m₁ q.ax) i) ?_ ?_ ?_
  · refine ⟨hm, ((hq.set (by unfold work; omega)).set (by unfold work; omega)).set (by unfold work; omega), 0, Nat.zero_le _, rfl, ?_, ?_, fun _ _ _ => rfl, ?_⟩ <;>
      evloc [hq.z, digits, squares] <;> first | rfl | omega
  · rintro k - m' l' ⟨a1, a2, i, hi, a3, a6, a7, a4, a5⟩ hc
    evloc [a2.kx, a3] at hc
    have ed : rd m' .av ((q.ax + i) % 2 ^ 64) = cells m₁ q.ax i := by
      rw [Nat.mod_eq_of_lt (by omega : q.ax + i < 2 ^ 64)]; exact a1.cells (by omega) (by omega)
    have bd := cells_lt m₁ q.ax i
    have b1 := cells_lt m' q.z (2 * i)
    have b2 := cells_lt m' q.z (2 * i + 1)
    have k1 : 2 * i < q.N := by omega
    have k2 : 2 * i + 1 < q.N := by omega
    have hp : cells m₁ q.ax i * cells m₁ q.ax i ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_set (wp_set ?_))))))))))))))))
    have e : (q.z + 2 * i + 1) % 2 ^ 64 = q.z + (2 * i + 1) := by omega
    evloc [a2.ax, a3, ed, a6, e]
    generalize hv : cells m₁ q.ax i * cells m₁ q.ax i % 2 ^ 64 = v
    have hv' : v = cells m₁ q.ax i * cells m₁ q.ax i := by omega
    change _ ∧ _
    generalize hA : ((rd m' .av (q.z + 2 * i) * 2 ^ 1 % 2 ^ 64 + v % 2 ^ 32) % 2 ^ 64 + l' 14) % 2 ^ 64 = A
    have hA' : A = 2 * cells m' q.z (2 * i) + v % 2 ^ 32 + l' 14 := by rw [← hA]; change ((cells m' q.z (2 * i) * 2 ^ 1 % _ + _) % _ + _) % _ = _; omega
    have c := cells_wr (m := m') (v := A) (Nat.le_of_lt ht) k1
    generalize hm₂ : wr m' .av (q.z + 2 * i) A = m₂ at c ⊢
    have u₂ : Upto q.z q.N m' m₂ := hm₂ ▸ .wr _ (Nat.le_add_right _ _) (by omega) (by omega)
    generalize hB : ((rd m₂ .av (q.z + (2 * i + 1)) * 2 ^ 1 % 2 ^ 64 + v / 2 ^ 32) % 2 ^ 64 + A / 2 ^ 32) % 2 ^ 64 = B
    have hB' : B = 2 * cells m' q.z (2 * i + 1) + v / 2 ^ 32 + A / 2 ^ 32 := by
      rw [← c.2 _ k2 (by omega), ← hB]
      have := cells_lt m₂ q.z (2 * i + 1)
      change ((cells m₂ q.z (2 * i + 1) * 2 ^ 1 % _ + _) % _ + _) % _ = _; omega
    have c' := cells_wr (m := m₂) (v := B) (Nat.le_of_lt ht) k2
    have u₃ : Upto q.z q.N m₂ (wr m₂ .av (q.z + (2 * i + 1)) B) := .wr _ (Nat.le_add_right _ _) (by omega) (by omega)
    generalize wr m₂ .av (q.z + (2 * i + 1)) B = m₃ at c' u₃ ⊢
    refine ⟨(a1.trans u₂).trans u₃, a2.of fun y hy => ?_, i + 1, hc, ?_, ?_, ?_, fun a h1 h2 => ?_, ?_⟩
    · have ne : ∀ z, work z → y ≠ z := fun z hz e => hy (e ▸ hz)
      simp only [set, ne 11 (by unfold work; omega), ne 12 (by unfold work; omega), ne 14 (by unfold work; omega), ne 15 (by unfold work; omega), ne 17 (by unfold work; omega), ite_false]
    · omega
    · omega
    · omega
    · rw [c'.2 a h1 (by omega), c.2 a h1 (by omega)]; exact a4 a h1 (by omega)
    · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      simp only [digits, squares]
      rw [digits_congr fun j hj => c'.2 j (by omega) (by omega), digits_congr fun j hj => c.2 j (by omega) (by omega), c'.2 _ k1 (by omega), c.1, c'.1,
        ← a4 _ k1 (Nat.le_refl _), ← a4 _ k2 (Nat.le_succ _), ← hv']
      have p1 : (2 ^ 32) ^ (2 * i + 1) = 2 ^ 32 * (2 ^ 32) ^ (2 * i) := Nat.pow_succ'
      have p2 : (2 ^ 32) ^ (2 * i + 1 + 1) = 2 ^ 32 * (2 ^ 32 * (2 ^ 32) ^ (2 * i)) := by rw [Nat.pow_succ', p1]
      rw [p1, p2]
      generalize (2 ^ 32) ^ (2 * i) = b at *
      generalize digits (cells m' q.z) (2 * i) = D at *
      generalize digits (cells m q.z) (2 * i) = E at *
      generalize squares (cells m₁ q.ax) i = S at *
      generalize cells m' q.z (2 * i) = c0 at *
      generalize cells m' q.z (2 * i + 1) = c1 at *
      have g : A % 2 ^ 32 + B % 2 ^ 32 * 2 ^ 32 + B / 2 ^ 32 * (2 ^ 32 * 2 ^ 32) = 2 * c0 + 2 * (c1 * 2 ^ 32) + v + l' 14 := by omega
      have g' := congrArg (· * b) g
      simp only [Nat.add_mul, Nat.mul_assoc] at g'
      omega
  · rintro m' l' ⟨a1, a2, i, hi, a3, a6, a7, a4, a5⟩ hc
    evloc [a2.kx, a3] at hc
    obtain rfl : i = q.kx := by omega
    have z1 := digits_pad (Nat.le_of_lt hxy) hz0
    rw [z1] at hs
    refine hQ _ _ a1 a2 ?_
    rw [digits_pad (Nat.le_of_lt hxy) fun a h1 h2 => (a4 a h1 h2).trans (hz0 a h1 h2)]
    have hb : x * x < (2 ^ 32) ^ (2 * q.kx) := by
      rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul'' hx hx
    have h0 : l' 14 = 0 := by
      rcases Nat.eq_zero_or_pos (l' 14) with h | h
      · exact h
      · have := Nat.mul_le_mul_right ((2 ^ 32) ^ (2 * q.kx)) h; omega
    rw [h0] at a5; omega

theorem wp_digits (h : q.Pre m x y w) (hk : q.kw ≤ q.N) (hq : q.At l)
    (hQ : ∀ m' l', Upto q.z q.N m m' → q.At l' → (∀ j < q.N, cells m' q.z j = pad (cells m q.aw) q.kw j) → Q m' l') :
    wp (prog X) (fun _ => True) n macP.copy Q m l := by
  have ht := h.top
  have hz := h.w.le
  have hz' := h.aw
  let K (i : Nat) (m' : Mem) (l' : Loc) : Prop := i ≤ q.N ∧ Upto q.z q.N m m' ∧ q.At l' ∧ ∀ j < i, cells m' q.z j = pad (cells m q.aw) q.kw j
  have h0 : K 0 m (set l 11 0) := ⟨Nat.zero_le _, .refl _ _ _, hq.set (by unfold work; omega), fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => ∃ i, l' 11 = i ∧ K i m' l') (wp_when (fun hc => ?_) fun _ => ⟨0, rfl, h0⟩) ?_)))
  · obtain ⟨-, z1, z2⟩ := hc
    evloc [hq.kw, hq.aw] at z1 z2
    have pz : ∀ i, pad (cells m q.aw) q.kw i = 0 := fun i => by
      unfold pad; split
      · obtain rfl : i = 0 := by omega
        exact z2
      · rfl
    refine wp_eights (M := q.N) K rfl h0 (fun j m' l' a _ => ⟨a.2.2.1.N, by have := a.1; omega⟩)
      (fun j m' l' v a => ⟨a.1, a.2.1, a.2.2.1.set (by unfold work; omega), a.2.2.2⟩) (fun j k m' l' n' _ hk e hc a => wp_store ?_) fun j m' l' _ e a => ⟨j, e, a⟩
    obtain ⟨-, a1, a2, a4⟩ := a
    have e1 : ((q.z + j) % 2 ^ 64 + k) % 2 ^ 64 = q.z + (j + k) := by omega
    evloc [a2.z, e, e1]
    have c := cells_wr (m := m') (v := 0) (Nat.le_of_lt ht) (by omega : j + k < q.N)
    refine ⟨trivial, by omega, a1.trans (.wr _ (Nat.le_add_right _ _) (by omega) (by omega)), a2, fun i hi => ?_⟩
    by_cases h : i = j + k
    · subst h; rw [c.1, pz]
    · rw [c.2 i (by omega) h]; exact a4 i (by omega)
  rintro m₀ l₀ ⟨i₀, e₀, i₀', b1, b2, b3⟩
  refine wp_loop (fun m' l' => Upto q.z q.N m m' ∧ q.At l' ∧ ∃ i ≤ q.N, l' 11 = i ∧
    ∀ j < i, cells m' q.z j = pad (cells m q.aw) q.kw j) ⟨b1, b2, i₀, i₀', e₀, b3⟩ ?_ ?_
  · rintro k - m' l' ⟨a1, a2, i, hi, a3, a4⟩ hc
    evloc [a2.N, a3] at hc
    refine wp_seq (wp_get a3 (by rw [a2.aw]; omega) (wp_seq (wp_digit (Nat.le_of_lt ht) hc ?_ fun m₃ u c1 c2 => wp_set ?_)))
    · evloc [a2.z, a3]; rw [Nat.mod_eq_of_lt (by omega : q.z + i < 2 ^ 64)]
    have e : pad (cells m' q.aw) q.kw i = pad (cells m q.aw) q.kw i := by
      unfold pad; split
      · exact a1.cells (by omega) (by omega)
      · rfl
    evloc [a3, a2.aw, a2.kw, e] at c1 ⊢
    rw [Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
    refine ⟨a1.trans u, (a2.set (by unfold work; omega)).set (by unfold work; omega), i + 1, hc, rfl, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [c2 j (by omega) (by omega)]; exact a4 j hj
    · rw [c1, Nat.mod_eq_of_lt (pad_lt _ _ _ _)]
  · rintro m' l' ⟨a1, a2, i, hi, a3, a4⟩ hc
    evloc [a2.N, a3] at hc
    obtain rfl : i = q.N := by omega
    exact hQ _ _ a1 a2 a4

theorem wp_product (h : q.Pre m x y w) (hq : q.At l) (hxy : q.kx + q.ky < q.N) (hw : q.kw ≤ q.N) (hQ : ∀ m' l', q.Res m (x * y + w) m' l' → Q m' l') :
    wp (prog X) (fun _ => True) n macP.product Q m l := by
  have done : ∀ {v m' l'}, Upto q.z q.N m m' → q.At l' → digits (cells m' q.z) q.N = v → q.Res m v m' l' := fun u₂ q₂ d₂ =>
    ⟨u₂, q₂.z, by rw [q₂.N]; omega, by rw [q₂.N]; exact d₂, q₂.rest⟩
  refine wp_seq (wp_digits h hw hq fun m₁ l₁ u₁ q₁ d₁ => wp_ite (fun hc => ?_) fun _ =>
    wp_rows h hxy u₁ q₁ ((digits_congr d₁).trans (h.w.pad hw)) fun _ _ u₂ q₂ d₂ => hQ _ _ (done u₂ q₂ d₂))
  obtain ⟨c1, c2, ⟨c3, c4⟩, -⟩ := hc
  evloc [q₁.ax, q₁.ay, q₁.kx, q₁.ky, q₁.kw, q₁.aw] at c1 c2 c3 c4
  have hw' := h.aw; have ht := h.top; have lw := h.w.le
  rw [show rd m₁ .av q.aw = rd m .av q.aw from u₁.cells (a := q.aw) (i := 0) (by omega) (by omega)] at c4
  obtain rfl : w = 0 := by rw [← h.w.eq, c3]; simp only [digits, cells, Nat.add_zero, c4]
  obtain rfl : y = x := by rw [← h.x.eq, ← h.y.eq, c1, c2]
  have pz : ∀ j < q.N, cells m₁ q.z j = 0 := fun j hj => by
    rw [d₁ j hj]; unfold pad; split
    · obtain rfl : j = 0 := by omega
      exact c4
    · rfl
  refine wp_seq (wp_half h c1 c2 hxy u₁ q₁ pz fun m₂ l₂ u₂ q₂ z₂ d₂ => wp_twice h (by omega) u₂ q₂ ?_ z₂ d₂ fun m₃ l₃ u₃ q₃ d₃ => hQ _ _ (done u₃ q₃ d₃))
  rw [← h.x.eq]; exact digits_lt (cells_lt _ _) _

end Soulgem.R
