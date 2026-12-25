module

public import Soulgem.Checker.Numbers.MacOk

/-! Operations that go digit by digit with a carry: sum, difference, and, or, xor. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' : Mem}

/-- 3 5 cells of the numbers, 4 6 the lengths, 9 10 of the result; 11 column, 12 13 its digits, 14 carry, 15 sum, 17 the
smaller length, 18 the operation. A difference below 0 is 0. -/
def colsP : Stmt :=
  14 ≔ #0 ;; 11 ≔ #0 ;; when (&21 ≺ #1024) fast ;; .loop (&11 ≺ &10) round ;;
  when (.not (&14 ≐ #0)) (need (&18 ≐ #1) ;; 10 ≔ #1 ;; .store .av &9 #0)
where
  col : Stmt :=
    .ite (&18 ≐ #0) (15 ≔ &12 ⊞ &13 ⊞ &14 ;; 14 ≔ .shr 32 &15) (
    .ite (&18 ≐ #1) (15 ≔ &12 ⊞ #(2 ^ 32) ⊟ &13 ⊟ &14 ;; 14 ≔ #1 ⊟ .shr 32 &15) (
    15 ≔ .and &12 &13 ;; .ite (&18 ≐ #2) .skip (
    .ite (&18 ≐ #3) (15 ≔ .xor (.xor &12 &13) &15) (15 ≔ .xor &12 &13))))
  round : Stmt := getDigit 12 3 4 ;; getDigit 13 5 6 ;; col ;; putDigit (&9 ⊞ &11) 15 ;; 11 ≔ &11 ⊞ #1
  /-- Columns up to `N`: `e` is the sum, `c` the carry after it. -/
  run (N : Exp) (e : Nat → Exp) (c : Exp) : Stmt := eights 11 N fun k => 15 ≔ e k ;; .store .av (&9 ⊞ &11 ⊞ #k) &15 ;; 14 ≔ c
  a (k : Nat) : Exp := L .av (&3 ⊞ &11 ⊞ #k)
  b (k : Nat) : Exp := L .av (&5 ⊞ &11 ⊞ #k)
  both : Stmt :=
    .ite (&18 ≐ #0) (run &17 (fun k => a k ⊞ b k ⊞ &14) (.shr 32 &15)) (.ite (&18 ≐ #1) (run &17 (fun k => a k ⊟ b k ⊟ &14) (.shr 63 &15)) (
    .ite (&18 ≐ #2) (run &17 (fun k => .and (a k) (b k)) &14) (.ite (&18 ≐ #3) (run &17 (fun k => .or (a k) (b k)) &14)
    (run &17 (fun k => .xor (a k) (b k)) &14))))
  /-- Where only one number has digits and the carry is 0. -/
  rest : Stmt := .ite (&18 ≐ #2) (when (.not (&11 ≺ &17)) (run &10 (fun _ => #0) &14))
    (.ite (.not (&11 ≺ &6)) (run &4 a &14) (when (.not (&11 ≺ &4) ⋏ .not (&18 ≐ #1)) (run &6 b &14)))
  fast : Stmt := 17 ≔ &4 ;; when (&6 ≺ &17) (17 ≔ &6) ;; both ;;
    .loop (&11 ≺ &10 ⋏ (&11 ≺ &17 ⋎ .not (&14 ≐ #0))) round ;; when (&14 ≐ #0) rest

/-- After `i` columns: `x`, `y` and `z` are what was read and written, `c` the carry. -/
def Cols (op i x y z c : Nat) : Prop := c ≤ 1 ∧ (op = 0 ∧ z + c * β ^ i = x + y ∨ op = 1 ∧ x + c * β ^ i = y + z ∨
  1 < op ∧ c = 0 ∧ z = opv op x y)

theorem bits_split {f : Nat → Nat → Nat} {g : Bool → Bool → Bool}
    (hf : ∀ a b j, (f a b).testBit j = g (a.testBit j) (b.testBit j))
    (lt : ∀ {a b n}, a < 2 ^ n → b < 2 ^ n → f a b < 2 ^ n) {x y k : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) (d e : Nat) :
    f (x + d * 2 ^ k) (y + e * 2 ^ k) = f x y + f d e * 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  have h {a b : Nat} (hb : b < 2 ^ k) : (b + a * 2 ^ k).testBit j = if j < k then b.testBit j else a.testBit (j - k) := by
    rw [Nat.add_comm, Nat.mul_comm]; exact Nat.testBit_two_pow_mul_add a hb j
  rw [hf, h hx, h hy, h (lt hx hy)]; split <;> rw [hf]

theorem opv_split {op x y i d e : Nat} (h : 1 < op) (hx : x < β ^ i) (hy : y < β ^ i) :
    opv op (x + d * β ^ i) (y + e * β ^ i) = opv op x y + opv op d e * β ^ i := by
  rw [← Nat.pow_mul] at *
  unfold opv
  rw [ite_eq_right (by omega : op ≠ 0), ite_eq_right (by omega : op ≠ 1), ite_eq_right (by omega : op ≠ 0),
    ite_eq_right (by omega : op ≠ 1), ite_eq_right (by omega : op ≠ 0), ite_eq_right (by omega : op ≠ 1)]
  split
  · exact bits_split Nat.testBit_and (fun h _ => Nat.and_lt_two_pow _ ‹_›) hx hy d e
  · split
    · exact bits_split Nat.testBit_or Nat.or_lt_two_pow hx hy d e
    · exact bits_split Nat.testBit_xor Nat.xor_lt_two_pow hx hy d e

theorem or_eq (d e : Nat) : (d ^^^ e) ^^^ (d &&& e) = d ||| e := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit j <;> cases e.testBit j <;> rfl

theorem opv_lt {op d e : Nat} (h : 1 < op) (hd : d < β) (he : e < β) : opv op d e < β := by
  unfold opv
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  split
  · exact Nat.and_lt_two_pow _ he
  · split
    · exact Nat.or_lt_two_pow hd he
    · exact Nat.xor_lt_two_pow hd he

/-- Digits `d` and `e` with carry `c` give the digit `t % 2 ^ 32` and carry `c'`. -/
def Next (op d e c t c' : Nat) : Prop := op = 0 ∧ t = d + e + c ∧ c' = t / 2 ^ 32 ∨ op = 1 ∧ t % 2 ^ 32 + e + c = d + c' * 2 ^ 32 ∧ c' ≤ 1 ∨
  1 < op ∧ t = opv op d e ∧ c' = c

theorem Cols.next {op i x y z c d e t c' : Nat} (h : Cols op i x y z c) (hx : x < β ^ i) (hy : y < β ^ i) (hd : d < β) (he : e < β)
    (hn : Next op d e c t c') : Cols op (i + 1) (x + d * β ^ i) (y + e * β ^ i) (z + t % β * β ^ i) c' := by
  obtain ⟨h1, h⟩ := h
  have hp : β ^ (i + 1) = β * β ^ i := Nat.pow_succ'
  rcases hn with ⟨rfl, hs, rfl⟩ | ⟨rfl, e0, hc⟩ | ⟨h2, ht, rfl⟩
  · obtain ⟨-, h⟩ := h.resolve_right (by omega)
    refine ⟨by omega, .inl ⟨rfl, ?_⟩⟩
    have := split_pow β t i
    have e1 : t * β ^ i = d * β ^ i + e * β ^ i + c * β ^ i := by rw [hs]; ring
    omega
  · obtain ⟨-, h⟩ := (h.resolve_left (by omega)).resolve_right (by omega)
    refine ⟨hc, .inr (.inl ⟨rfl, ?_⟩)⟩
    have e1 := congrArg (· * β ^ i) e0
    simp only [Nat.add_mul, Nat.mul_assoc, ← hp] at e1
    omega
  · obtain ⟨-, h3, h4⟩ := (h.resolve_left (by omega)).resolve_left (by omega)
    exact ⟨h1, .inr (.inr ⟨h2, h3, by rw [opv_split h2 hx hy, h4, ht, Nat.mod_eq_of_lt (opv_lt h2 hd he)]⟩)⟩

theorem wp_col {Q : Mem → Loc → Prop} {l : Loc} {d e : Nat} (h12 : l 12 = d) (h13 : l 13 = e) (hd : d < β) (he : e < β) (hc : l 14 ≤ 1)
    (hQ : ∀ l', (∀ j, j ≠ 14 → j ≠ 15 → l' j = l j) → Next (l 18) d e (l 14) (l' 15) (l' 14) → Q m l') :
    wp (prog X) (fun _ => True) n colsP.col Q m l := by
  refine wp_ite (fun c => wp_seq (wp_set (wp_set (hQ _ (fun j h1 h2 => by simp only [set, h1, h2, ite_false]) (.inl ⟨c, ?_, ?_⟩))))) fun c =>
    wp_ite (fun c' => wp_seq (wp_set (wp_set (hQ _ (fun j h1 h2 => by simp only [set, h1, h2, ite_false]) (.inr (.inl ⟨c', ?_, ?_⟩)))))) fun c' =>
    have h2 : 1 < l 18 := by have c : ¬ l 18 = 0 := c; have c' : ¬ l 18 = 1 := c'; omega
    wp_seq (wp_set (wp_ite (fun c2 => wp_skip (hQ _ (fun j h1 h2 => by simp only [set, h2, ite_false]) (.inr (.inr ⟨h2, ?_, ?_⟩)))) fun c2 =>
      wp_ite (fun c3 => wp_set (hQ _ (fun j h1 h2 => by simp only [set, h2, ite_false]) (.inr (.inr ⟨h2, ?_, ?_⟩)))) fun c3 =>
        wp_set (hQ _ (fun j h1 h2 => by simp only [set, h2, ite_false]) (.inr (.inr ⟨h2, ?_, ?_⟩))))) <;>
    evloc [h12, h13] at *
  · omega
  · omega
  · omega
  · rw [opv, ite_eq_right c, ite_eq_right c', ite_eq_left c2]
  · rw [opv, ite_eq_right c, ite_eq_right c', ite_eq_right c2, ite_eq_left c3, or_eq]
  · rw [opv, ite_eq_right c, ite_eq_right c', ite_eq_right c2, ite_eq_right c3]

theorem Cols.done {op i x y z : Nat} (h : Cols op i x y z 0) : z = opv op x y := by
  rcases h.2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨-, -, h⟩
  · simp only [opv, ite_true]; omega
  · simp only [opv, Nat.succ_ne_zero, ite_true, ite_false]; omega
  · exact h

theorem Cols.less {i x y z c : Nat} (h : Cols 1 i x y z c) (hc : c ≠ 0) (hz : z < β ^ i) : opv 1 x y = 0 := by
  obtain ⟨h1, h⟩ := h
  obtain rfl : c = 1 := by omega
  obtain ⟨-, h⟩ := (h.resolve_left (by omega)).resolve_right (by omega)
  simp only [opv, Nat.succ_ne_zero, ite_true, ite_false]; omega

theorem Cols.start (op : Nat) : Cols op 0 0 0 0 0 := by
  refine ⟨Nat.zero_le _, ?_⟩
  rcases Nat.lt_or_ge 1 op with h | h
  · refine .inr (.inr ⟨h, rfl, ?_⟩)
    simp only [opv]; split <;> simp
  · have : op = 0 ∨ op = 1 := by omega
    exact this.imp (⟨·, rfl⟩) fun h => .inl ⟨h, rfl⟩

variable {q : Lay} {x y w : Nat} {Q : Mem → Loc → Prop} {l : Loc}

/-- `i` columns are done. -/
structure DigDone (q : Lay) (m : Mem) (i : Nat) (m' : Mem) (l' : Loc) : Prop where
  le : i ≤ q.N
  upto : Upto q.z q.N m m'
  lay : q.At l'
  cols : Cols (q.loc 18) i (digits (pad (cells m q.ax) q.kx) i) (digits (pad (cells m q.ay) q.ky) i) (digits (cells m' q.z) i) (l' 14)

theorem DigDone.op {i : Nat} (a : DigDone q m i m' l) : l 18 = q.loc 18 := a.lay.rest 18 (by omega)

theorem DigDone.next {i t c' : Nat} {m₂ : Mem} {l₂ : Loc} (a : DigDone q m i m' l) (hi : i < q.N) (u : Upto q.z q.N m' m₂) (hq : q.At l₂)
    (c1 : cells m₂ q.z i = t % 2 ^ 32) (c2 : ∀ j < q.N, j ≠ i → cells m₂ q.z j = cells m' q.z j)
    (hn : Next (q.loc 18) (pad (cells m q.ax) q.kx i) (pad (cells m q.ay) q.ky i) (l 14) t c') (h14 : l₂ 14 = c') : DigDone q m (i + 1) m₂ l₂ := by
  refine ⟨hi, a.upto.trans u, hq, ?_⟩
  rw [h14]
  simp only [digits]
  rw [digits_congr fun j hj => c2 j (by omega) (by omega), c1]
  exact a.cols.next (digits_lt (pad_lt _ _ _) i) (digits_lt (pad_lt _ _ _) i) (pad_lt _ _ _ i) (pad_lt _ _ _ i) hn

theorem DigDone.read {i a k : Nat} (h : DigDone q m i m' l) (h1 : a + k ≤ 2 ^ 32) (h2 : a + k ≤ q.z ∨ q.z + q.N ≤ a) (j : Nat) :
    pad (cells m' a) k j = pad (cells m a) k j := by
  unfold pad; split
  · exact h.upto.cells (by omega) (by omega)
  · rfl

section
variable (h : q.Pre m x y w)
include h

theorem wp_round {i : Nat} (hi : i < q.N) (e11 : l 11 = i) (a : DigDone q m i m' l)
    (hQ : ∀ m₂ l₂, l₂ 11 = i + 1 → l₂ 17 = l 17 → DigDone q m (i + 1) m₂ l₂ → Q m₂ l₂) : wp (prog X) (fun _ => True) n colsP.round Q m' l := by
  have ht := h.top
  have hx' := h.x.le; have hy' := h.y.le
  refine wp_seq (wp_get e11 (by rw [a.lay.ax]; omega) (wp_seq (wp_get (i := i) ?_ ?_ (wp_seq ?_))))
  · simp only [set, Nat.reduceEqDiff, ite_false, e11]
  · simp only [set, Nat.reduceEqDiff, ite_false, a.lay.ay]; omega
  simp only [set, Nat.reduceEqDiff, ite_false, a.lay.ax, a.lay.kx, a.lay.ay, a.lay.ky]
  rw [a.read hx' h.ax, a.read hy' h.ay]
  refine wp_col rfl rfl (pad_lt _ _ _ i) (pad_lt _ _ _ i) a.cols.1 fun l₅ f₅ s₅ => ?_
  have a₅ : q.At l₅ := a.lay.of fun j hj => by
    unfold work at hj; rw [f₅ j (by omega) (by omega)]; simp only [set]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have e₅ : l₅ 11 = i := (f₅ 11 (by decide) (by decide)).trans e11
  refine wp_seq (wp_digit (Nat.le_of_lt ht) hi ?_ fun m₆ u₆ c1 c2 => wp_set ?_)
  · simp only [Exp.eval, a₅.z, e₅]
    rw [Nat.mod_eq_of_lt (by omega : q.z + i < 2 ^ 64)]
  simp only [Exp.eval, e₅]
  rw [Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
  refine hQ _ _ rfl (f₅ 17 (by decide) (by decide)) (a.next hi u₆ (a₅.set (by unfold work; omega)) c1 c2 ?_ rfl)
  rw [← a.op]; exact s₅

/-- Eight columns at a time: `H` says that `e` and `c` are right for them. -/
theorem wp_columns {i M M' : Nat} {N : Exp} {e : Nat → Exp} {c : Exp} (P : Nat → Prop) (e11 : l 11 = i) (a : DigDone q m i m' l) (h17 : l 17 = M) (hP : P (l 14)) (hM : M' ≤ q.N)
    (hN : ∀ m l, q.At l → l 17 = M → N.eval m l = M')
    (H : ∀ j k m₁ m₂ l₁, i ≤ j + k → j + k < M' → l₁ 11 = j → DigDone q m (j + k) m₁ l₁ → P (l₁ 14) → P (c.eval m₂ (set l₁ 15 ((e k).eval m₁ l₁))) ∧
      Next (q.loc 18) (pad (cells m q.ax) q.kx (j + k)) (pad (cells m q.ay) q.ky (j + k)) (l₁ 14) ((e k).eval m₁ l₁) (c.eval m₂ (set l₁ 15 ((e k).eval m₁ l₁))))
    (hQ : ∀ i m₂ l₂, l₂ 11 = i → l₂ 17 = M → DigDone q m i m₂ l₂ → Q m₂ l₂) : wp (prog X) (fun _ => True) n (colsP.run N e c) Q m' l := by
  have ht := h.top
  refine wp_eights (M := M') (fun j m₁ l₁ => i ≤ j ∧ DigDone q m j m₁ l₁ ∧ l₁ 17 = M ∧ P (l₁ 14)) e11 ⟨Nat.le_refl _, a, h17, hP⟩ (fun j m₁ l₁ a _ => ⟨hN _ _ a.2.1.lay a.2.2.1, by have := a.2.1.le; omega⟩)
    (fun j m₁ l₁ v a => ⟨a.1, ⟨a.2.1.le, a.2.1.upto, a.2.1.lay.set (by unfold work; omega), a.2.1.cols⟩, a.2.2⟩)
    (fun j k m₁ l₁ n' _ hk e' hc ⟨a0, a, a17, aP⟩ => ?_) fun j m₁ l₁ _ e' a => hQ j _ _ e' a.2.2.1 a.2.1
  have hj : j + k < q.N := by omega
  have e2 : ((q.z + j) % 2 ^ 64 + k) % 2 ^ 64 = q.z + (j + k) := by omega
  · refine wp_seq (wp_set (wp_seq (wp_store (wp_set ?_))))
    obtain ⟨hp, hn⟩ := H j k m₁ (wr m₁ .av (q.z + (j + k)) ((e k).eval m₁ l₁)) l₁ a0 (by omega) e' a aP
    generalize (e k).eval m₁ l₁ = t at hp hn ⊢
    have ea : (&9 ⊞ &11 ⊞ #k : Exp).eval m₁ (set l₁ 15 t) = q.z + (j + k) := by evloc [a.lay.z, e', e2]
    have ev : (&15 : Exp).eval m₁ (set l₁ 15 t) = t := by evloc
    rw [ea, ev]
    have c := cells_wr (m := m₁) (v := t) (Nat.le_of_lt ht) hj
    refine ⟨by evloc [e'], by omega, a.next hj (.wr _ (Nat.le_add_right _ _) (by omega) (by omega)) ((a.lay.set (by unfold work; omega)).set (by unfold work; omega)) c.1 c.2 hn ?_, by evloc [a17], ?_⟩
    · simp only [set, ite_true]
    · simp only [set, ite_true]; exact hp

theorem wp_fast (hx : q.kx < q.N) (hy : q.ky < q.N) (e11 : l 11 = 0) (a : DigDone q m 0 m' l)
    (hQ : ∀ i m₂ l₂, l₂ 11 = i → DigDone q m i m₂ l₂ → Q m₂ l₂) : wp (prog X) (fun _ => True) n colsP.fast Q m' l := by
  have ht := h.top
  have hx' := h.x.le; have hy' := h.y.le
  have ra : ∀ {j k m₁ l₁}, l₁ 11 = j → j + k < q.kx → DigDone q m (j + k) m₁ l₁ → (colsP.a k).eval m₁ l₁ = pad (cells m q.ax) q.kx (j + k) := fun {j k m₁ l₁} e hk a => by
    have e2 : ((q.ax + j) % 2 ^ 64 + k) % 2 ^ 64 = q.ax + (j + k) := by omega
    simp only [colsP.a, Exp.eval, a.lay.ax, e, e2]
    rw [← a.read hx' h.ax, pad, ite_eq_left hk]; rfl
  have rb : ∀ {j k m₁ l₁}, l₁ 11 = j → j + k < q.ky → DigDone q m (j + k) m₁ l₁ → (colsP.b k).eval m₁ l₁ = pad (cells m q.ay) q.ky (j + k) := fun {j k m₁ l₁} e hk a => by
    have e2 : ((q.ay + j) % 2 ^ 64 + k) % 2 ^ 64 = q.ay + (j + k) := by omega
    simp only [colsP.b, Exp.eval, a.lay.ay, e, e2]
    rw [← a.read hy' h.ay, pad, ite_eq_left hk]; rfl
  have beyond : ∀ {a k j}, k ≤ j → pad (cells m a) k j = 0 := fun {a k j} hk => by rw [pad, ite_eq_right (by omega)]
  obtain ⟨M, hMx, hMy, hM⟩ : ∃ M, M ≤ q.kx ∧ M ≤ q.ky ∧ (M = q.kx ∨ M = q.ky) := by
    rcases Nat.le_total q.kx q.ky with h | h
    exacts [⟨_, Nat.le_refl _, h, .inl rfl⟩, ⟨_, h, Nat.le_refl _, .inr rfl⟩]
  have lt := pad_lt m
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₂ l₂ => m₂ = m' ∧ l₂ 17 = M ∧ l₂ 11 = 0 ∧ DigDone q m 0 m₂ l₂) ?_ ?_)))
  · have s : ∀ v, DigDone q m 0 m' (set l 17 v) := fun v => ⟨a.le, a.upto, a.lay.set (by unfold work; omega), a.cols⟩
    refine wp_when (fun hc => wp_set ⟨rfl, ?_, by evloc [e11], ?_⟩) fun hc => ⟨rfl, ?_, by evloc [e11], s _⟩
    · evloc [a.lay.kx, a.lay.ky] at hc ⊢; omega
    · exact ⟨a.le, a.upto, (a.lay.set (by unfold work; omega)).set (by unfold work; omega), a.cols⟩
    · evloc [a.lay.kx, a.lay.ky] at hc ⊢; omega
  rintro m₀ l₀ ⟨rfl, h17, e11, a⟩
  have op := a.op
  let J (m₂ : Mem) (l₂ : Loc) : Prop := l₂ 17 = M ∧ ∃ i, l₂ 11 = i ∧ DigDone q m i m₂ l₂
  refine wp_seq (wp_mono (Q' := J) ?_ ?_)
  · have go : ∀ {e : Nat → Exp} {c : Exp}, _ → wp (prog X) (fun _ => True) n (colsP.run &17 e c) J m₀ l₀ := fun {e c} H =>
      wp_columns h (N := &17) (e := e) (c := c) (fun _ => True) e11 a h17 trivial (by omega) (fun _ _ _ h => h) H fun i m₂ l₂ e1 e2 a => ⟨e2, i, e1, a⟩
    have bits : ∀ {f : Nat → Nat → Nat} {e : Nat → Exp}, 1 < l₀ 18 → (∀ d d', opv (l₀ 18) d d' = f d d') →
        (∀ k m l, (e k).eval m l = f ((colsP.a k).eval m l) ((colsP.b k).eval m l)) → wp (prog X) (fun _ => True) n (colsP.run &17 e &14) J m₀ l₀ := fun {f e} h2 h3 h4 =>
      go fun j k m₁ m₂ l₁ _ hk e1 a _ => ⟨trivial, .inr (.inr ⟨op ▸ h2, by rw [h4, ra e1 (by omega) a, rb e1 (by omega) a, ← op, h3], by evloc⟩)⟩
    refine wp_ite (fun c0 => go fun j k m₁ m₂ l₁ _ hk e1 a _ => ⟨trivial, ?_⟩) fun c0 => wp_ite (fun c1 => go fun j k m₁ m₂ l₁ _ hk e1 a _ => ⟨trivial, ?_⟩) fun c1 => ?_
    · refine .inl ⟨op ▸ c0, ?_, by evloc⟩
      simp only [Exp.eval, ra e1 (by omega) a, rb e1 (by omega) a]
      have := lt q.ax q.kx (j + k); have := lt q.ay q.ky (j + k); have := a.cols.1; omega
    · refine .inr (.inl ⟨op ▸ c1, ?_⟩)
      evloc
      simp only [ra e1 (by omega) a, rb e1 (by omega) a]
      have := lt q.ax q.kx (j + k); have := lt q.ay q.ky (j + k); have := a.cols.1; omega
    have c0 : ¬ l₀ 18 = 0 := c0
    have c1 : ¬ l₀ 18 = 1 := c1
    refine wp_ite (fun c2 => bits (f := (· &&& ·)) (by omega) (fun d d' => ?_) fun _ _ _ => rfl) fun c2 => wp_ite (fun c3 => bits (f := (· ||| ·)) (by omega) (fun d d' => ?_) fun _ _ _ => rfl) fun c3 =>
      bits (f := (· ^^^ ·)) (by omega) (fun d d' => ?_) fun _ _ _ => rfl
    · rw [opv, ite_eq_right c0, ite_eq_right c1, ite_eq_left (show l₀ 18 = 2 from c2)]
    · rw [opv, ite_eq_right c0, ite_eq_right c1, ite_eq_right (show ¬ l₀ 18 = 2 from c2), ite_eq_left (show l₀ 18 = 3 from c3)]
    · rw [opv, ite_eq_right c0, ite_eq_right c1, ite_eq_right (show ¬ l₀ 18 = 2 from c2), ite_eq_right (show ¬ l₀ 18 = 3 from c3)]
  rintro m₁ l₁ ⟨h17, i, e11, a⟩
  refine wp_seq (wp_loop J ⟨h17, i, e11, a⟩ ?_ ?_)
  · rintro k - m₂ l₂ ⟨h17, i, e11, a⟩ ⟨hc, -⟩
    evloc [e11, a.lay.N] at hc
    exact wp_round h hc e11 a fun _ _ e1 e2 a => ⟨e2.trans h17, _, e1, a⟩
  rintro m₂ l₂ ⟨h17, i, e11, a⟩ -
  have op := a.op
  have stop := hQ i m₂ l₂ e11 a
  refine wp_when (fun c0 => ?_) fun _ => stop
  have c0 : l₂ 14 = 0 := c0
  have go : ∀ {N : Exp} {M' : Nat} {e : Nat → Exp}, M' ≤ q.N → (∀ m l, q.At l → N.eval m l = M') → (∀ j k m₁ l₁, i ≤ j + k → j + k < M' → l₁ 11 = j →
      DigDone q m (j + k) m₁ l₁ → Next (q.loc 18) (pad (cells m q.ax) q.kx (j + k)) (pad (cells m q.ay) q.ky (j + k)) 0 ((e k).eval m₁ l₁) 0) →
      wp (prog X) (fun _ => True) n (colsP.run N e &14) Q m₂ l₂ := fun {N M' e} h1 h2 H =>
    wp_columns h (N := N) (e := e) (c := &14) (· = 0) e11 a h17 c0 h1 (fun _ _ h _ => h2 _ _ h) (fun j k m₁ m₂ l₁ h3 h4 e1 a ec => by
      have hn := H j k m₁ l₁ h3 h4 e1 a
      simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false, ec]
      exact ⟨trivial, hn⟩) fun i m₂ l₂ e1 _ a => hQ i m₂ l₂ e1 a
  have copy : ∀ {o x}, o ≠ 2 → x < 2 ^ 32 → Next o x 0 0 x 0 := fun {o x} h2 hx => by
    rcases (by omega : o = 0 ∨ o = 1 ∨ 1 < o) with h | h | h
    · exact .inl ⟨h, by omega, by omega⟩
    · exact .inr (.inl ⟨h, by omega, by omega⟩)
    · refine .inr (.inr ⟨h, ?_, rfl⟩)
      rw [opv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2]; split <;> simp
  have copy' : ∀ {o x}, o ≠ 2 → o ≠ 1 → x < 2 ^ 32 → Next o 0 x 0 x 0 := fun {o x} h2 h1 hx => by
    rcases (by omega : o = 0 ∨ 1 < o) with h | h
    · exact .inl ⟨h, by omega, by omega⟩
    · refine .inr (.inr ⟨h, ?_, rfl⟩)
      rw [opv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2]; split <;> simp
  refine wp_ite (fun c2 => wp_when (fun hc => ?_) fun _ => stop) fun c2 => wp_ite (fun hc => ?_) fun _ => wp_when (fun hc => ?_) fun _ => stop
  · have c2 : l₂ 18 = 2 := c2
    evloc [e11, h17] at hc
    refine go (M' := q.N) (Nat.le_refl _) (fun _ _ a => a.N) fun j k m₁ l₁ h3 h4 e1 a => .inr (.inr ⟨by omega, ?_, rfl⟩)
    rw [← op, c2]
    show 0 = _ &&& _
    rcases hM with hM | hM
    · rw [beyond (a := q.ax) (by omega), Nat.zero_and]
    · rw [beyond (a := q.ay) (by omega), Nat.and_zero]
  · have c2 : ¬ l₂ 18 = 2 := c2
    evloc [e11, a.lay.ky] at hc
    refine go (M' := q.kx) (by omega) (fun _ _ a => a.kx) fun j k m₁ l₁ h3 h4 e1 a => ?_
    rw [ra e1 h4 a, beyond (a := q.ay) (by omega)]
    exact copy (op ▸ c2) (lt _ _ _)
  · have c2 : ¬ l₂ 18 = 2 := c2
    obtain ⟨hc, c1⟩ := hc
    have c1 : ¬ l₂ 18 = 1 := c1
    evloc [e11, a.lay.kx] at hc
    refine go (M' := q.ky) (by omega) (fun _ _ a => a.ky) fun j k m₁ l₁ h3 h4 e1 a => ?_
    rw [rb e1 h4 a, beyond (a := q.ax) (by omega)]
    exact copy' (op ▸ c2) (op ▸ c1) (lt _ _ _)
end

theorem wp_cols (h : q.Pre m x y w) (hq : q.At l) (hx : q.kx < q.N) (hy : q.ky < q.N)
    (hQ : ∀ m' l', q.Res m (opv (q.loc 18) x y) m' l' → Q m' l') : wp (prog X) (fun _ => True) n colsP Q m l := by
  have ht := h.top
  have a₀ : DigDone q m 0 m (set (set l 14 0) 11 0) := ⟨Nat.zero_le _, .refl _ _ _, (hq.set (by unfold work; omega)).set (by unfold work; omega), .start _⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => ∃ i, l' 11 = i ∧ DigDone q m i m' l')
    (wp_when (fun _ => wp_fast h hx hy rfl a₀ fun i _ _ e a => ⟨i, e, a⟩) fun _ => ⟨0, rfl, a₀⟩) ?_)))))
  rintro m₁ l₁ ⟨i, e11, a⟩
  refine wp_seq (wp_loop (fun m' l' => ∃ i, l' 11 = i ∧ DigDone q m i m' l') ⟨i, e11, a⟩ ?_ ?_)
  · rintro k - m' l' ⟨i, e11, a⟩ hc
    evloc [a.lay.N, e11] at hc
    exact wp_round h hc e11 a fun _ _ e1 _ a => ⟨_, e1, a⟩
  · rintro m' l' ⟨i, e11, d⟩ hc
    have a := d.lay
    have u := d.upto
    have hs := d.cols
    have := d.le
    evloc [a.N, e11] at hc
    obtain rfl : i = q.N := by omega
    rw [h.x.pad (Nat.le_of_lt hx), h.y.pad (Nat.le_of_lt hy)] at hs
    refine wp_when (fun h0 => wp_seq (wp_need fun h1 => wp_seq (wp_set (wp_store ?_)))) fun h0 => ?_
    · have h1 : l' 18 = 1 := h1
      rw [a.rest 18 (by omega)] at h1
      rw [h1] at hs hQ
      evloc [a.z]
      refine hQ _ _ ⟨u.trans (.wr _ (Nat.le_refl _) (by omega) (by omega)), ?_, ?_, ?_, fun y hy => ?_⟩
      · evloc [a.z]
      · evloc; omega
      · rw [hs.less h0 (digits_lt (fun j => cells_lt _ _ j) _)]
        evloc [digits, cells]; rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]; decide
      · rw [set, ite_eq_right (by omega)]; exact a.rest y hy
    · rw [show l' 14 = 0 from Classical.not_not.mp h0] at hs
      exact hQ _ _ ⟨u, a.z, by rw [a.N]; omega, by rw [a.N]; exact hs.done, a.rest⟩

end Soulgem.R
