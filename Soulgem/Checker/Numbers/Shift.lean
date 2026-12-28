module

public import Soulgem.Checker.Numbers.Cols

/-! A number without its low bits. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m : Mem} {q : Lay} {x y w : Nat}
  {Q : Mem → Loc → Prop} {l : Loc}

/-- 3 cells of the number, 4 its length, 5 the cell of the shift, 9 10 cells and length of the result; 11 digit, 12 digits
that go, 13 bits that go, 14 15 two digits, 17 where digit 0 would go. -/
def shiftP : Stmt :=
  12 ≔ .shr 5 (L .av &5) ;; 13 ≔ .low 5 (L .av &5) ;; 11 ≔ &12 ;; when (&21 ≺ #1024) fast ;;
  .loop (&11 ≺ &12 ⊞ &10) (getDigit 14 3 4 ;; 11 ≔ &11 ⊞ #1 ;; getDigit 15 3 4 ;; 15 ≔ .shrv (&14 ⊞ .shl 32 &15) &13 ;;
    putDigit (&9 ⊞ &11 ⊟ #1 ⊟ &12) 15)
where
  fast : Stmt := 17 ≔ &9 ⊟ &12 ;; 14 ≔ L .av (&3 ⊞ &11) ;; eights 11 (&4 ⊟ #1) fun k =>
    15 ≔ L .av (&3 ⊞ &11 ⊞ #(k + 1)) ;; .store .av (&17 ⊞ &11 ⊞ #k) (.shrv (&14 ⊞ .shl 32 &15) &13) ;; 14 ≔ &15

theorem digits_mod (v n : Nat) : digits (fun i => v / β ^ i % β) n = v % β ^ n := by
  induction n with
  | zero => rw [digits, Nat.pow_zero, Nat.mod_one]
  | succ n ih => rw [digits, ih, Nat.mod_pow_succ (b := β), Nat.mul_comm (β ^ n)]

theorem digit_of {f : Nat → Nat} (h : ∀ i, f i < β) {i n : Nat} (hi : i < n) : digits f n / β ^ i % β = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp : 0 < β ^ i := Nat.pow_pos (by decide)
    rw [digits]
    by_cases e : i = n
    · subst e
      rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (digits_lt h i), Nat.zero_add, Nat.mod_eq_of_lt (h i)]
    · obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by omega⟩
      have : f (i + 1 + d) * β ^ (i + 1 + d) = β ^ i * (β * (β ^ d * f (i + 1 + d))) := by
        rw [Nat.pow_add, Nat.pow_succ]; grind
      rw [this, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]
      exact ih (by omega)

theorem pad_digit (m : Mem) (a k i : Nat) : pad (cells m a) k i = digits (cells m a) k / β ^ i % β := by
  unfold pad; split
  · next h => exact (digit_of (fun j => cells_lt m a j) h).symm
  · next h =>
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (digits_lt (fun j => cells_lt m a j) k) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- Two digits give one of the shifted number. -/
theorem shift_digit (x j s : Nat) (hs : s < 32) :
    (x / β ^ j % β + x / β ^ (j + 1) % β * 2 ^ 32) / 2 ^ s % β = x / 2 ^ (32 * j + s) % β := by
  have e1 : x / β ^ (j + 1) = x / β ^ j / β := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have e2 : x / 2 ^ (32 * j + s) = x / β ^ j / 2 ^ s := by rw [Nat.pow_add, Nat.pow_mul, Nat.div_div_eq_div_mul]
  rw [e1, e2, Nat.mul_comm _ (2 ^ 32), ← Nat.mod_mul]
  generalize x / β ^ j = a
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  obtain ⟨d, hd⟩ : ∃ d, 32 = s + d := ⟨32 - s, by omega⟩
  exact Nat.mul_dvd_mul ⟨2 ^ d, by rw [← Nat.pow_add, ← hd]⟩ (Nat.dvd_refl _)

structure Shifted (q : Lay) (m : Mem) (x y i : Nat) (m' : Mem) (l' : Loc) : Prop where
  le : i ≤ q.N
  upto : Upto q.z q.N m m'
  lay : q.At l'
  by_ : l' 12 = y / 32 ∧ l' 13 = y % 32
  eq : ∀ j < i, cells m' q.z j = x >>> y / β ^ j % β

theorem Shifted.next {i : Nat} {m' m₂ : Mem} {l' l₂ : Loc} (a : Shifted q m x y i m' l') (hi : i < q.N) (u : Upto q.z q.N m' m₂) (hq : q.At l₂)
    (hb : l₂ 12 = y / 32 ∧ l₂ 13 = y % 32)
    (c1 : cells m₂ q.z i = (x / β ^ (y / 32 + i) % β + x / β ^ (y / 32 + i + 1) % β * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 / 2 ^ (y % 32 % 64) % β)
    (c2 : ∀ j < q.N, j ≠ i → cells m₂ q.z j = cells m' q.z j) : Shifted q m x y (i + 1) m₂ l₂ := by
  refine ⟨hi, a.upto.trans u, hq, hb, fun j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · rw [c2 j (by omega) (by omega)]; exact a.eq j hj
  · have b1 : x / β ^ (y / 32 + j) % β < β := Nat.mod_lt _ (by decide)
    have b2 : x / β ^ (y / 32 + j + 1) % β < β := Nat.mod_lt _ (by decide)
    have m1 : y % 32 % 64 = y % 32 := by omega
    have m2 : (x / β ^ (y / 32 + j) % β + x / β ^ (y / 32 + j + 1) % β * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 =
      x / β ^ (y / 32 + j) % β + x / β ^ (y / 32 + j + 1) % β * 2 ^ 32 := by omega
    rw [m1, m2, shift_digit _ _ _ (Nat.mod_lt _ (by decide))] at c1
    rw [c1, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 3; omega

theorem wp_shiftfast (h : q.Pre m x y w) (hy : y < 2 ^ 32) (hk : q.kx ≤ y / 32 + q.N) (e11 : l 11 = y / 32) (a : Shifted q m x y 0 m l)
    (hQ : ∀ i m' l', l' 11 = y / 32 + i → Shifted q m x y i m' l' → Q m' l') : wp (prog X) (fun _ => True) n shiftP.fast Q m l := by
  have ht := h.top
  have hax := h.ax
  have hx' := h.x.le
  have h0 := h.x.pos
  have read : ∀ {i j m' l'}, Shifted q m x y i m' l' → j < q.kx → rd m' .av ((q.ax + j) % 2 ^ 64) = x / β ^ j % β := fun {i j m' l'} a hj => by
    rw [Nat.mod_eq_of_lt (by omega : q.ax + j < 2 ^ 64), show rd m' .av (q.ax + j) = _ from a.upto.cells (by omega) (by omega), ← h.x.eq, ← pad_digit, pad, ite_eq_left hj]
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  refine wp_eights (j₀ := y / 32) (M := q.kx - 1) (fun j m' l' => y / 32 ≤ j ∧ Shifted q m x y (j - y / 32) m' l' ∧ l' 17 = (q.z + 2 ^ 64 - y / 32) % 2 ^ 64 ∧ (j < q.kx → l' 14 = x / β ^ j % β))
    (by evloc [e11]) ⟨Nat.le_refl _, by
      rw [Nat.sub_self]; exact ⟨a.le, a.upto, (a.lay.set (by unfold work; omega)).set (by unfold work; omega), a.by_, a.eq⟩, by evloc [a.lay.z, a.by_.1], fun hj => ?_⟩
    (fun j m' l' b _ => ?_) (fun j m' l' v b => ⟨b.1, ⟨b.2.1.le, b.2.1.upto, b.2.1.lay.set (by unfold work; omega), b.2.1.by_, b.2.1.eq⟩, b.2.2⟩)
    (fun j k m' l' n' _ hk' e hc ⟨b1, b2, b3, b4⟩ => ?_) fun j m' l' _ e b => hQ (j - y / 32) m' l' (by have := b.1; omega) b.2.1
  · evloc [e11, a.lay.ax]; exact read a hj
  · have := b.2.1.le; evloc [b.2.1.lay.kx]; omega
  have e1 : ((q.ax + j) % 2 ^ 64 + (k + 1)) % 2 ^ 64 = (q.ax + (j + k + 1)) % 2 ^ 64 := by omega
  have e2 : (((q.z + 2 ^ 64 - y / 32) % 2 ^ 64 + j) % 2 ^ 64 + k) % 2 ^ 64 = q.z + (j + k - y / 32) := by omega
  have hj : j + k - y / 32 < q.N := by omega
  refine wp_seq (wp_set (wp_seq (wp_store (wp_set ?_))))
  evloc [b2.lay.ax, e, e1, read b2 (by omega : j + k + 1 < q.kx), b3, e2, b4 (by omega), b2.by_.2]
  generalize ht' : (x / β ^ (j + k) % β + x / β ^ (j + k + 1) % β * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 / 2 ^ (y % 32 % 64) = t
  have c := cells_wr (m := m') (v := t) (Nat.le_of_lt ht) hj
  refine ⟨trivial, by omega, ?_, trivial, fun _ => trivial⟩
  rw [show j + k + 1 - y / 32 = j + k - y / 32 + 1 by omega]
  refine b2.next hj (.wr _ (Nat.le_add_right _ _) (by omega) (by omega)) ((b2.lay.set (by unfold work; omega)).set (by unfold work; omega)) (by evloc; exact b2.by_) ?_ c.2
  rw [c.1, ← ht', show y / 32 + (j + k - y / 32) = j + k by omega]

theorem wp_shift (h : q.Pre m x y w) (hq : q.At l) (h1 : q.ky = 1) (hN : 0 < q.N) (hk : q.kx ≤ y / 32 + q.N)
    (hQ : ∀ m' l', q.Res m (x >>> y) m' l' → Q m' l') : wp (prog X) (fun _ => True) n shiftP Q m l := by
  have ht := h.top
  have hax := h.ax
  have hx' := h.x.le
  have ey : rd m .av q.ay = y := by
    have := h.y.eq; rw [h1] at this; simpa [digits, cells] using this
  have hy : y < 2 ^ 32 := ey ▸ rd_lt m .av _
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))
  evloc [hq.ay, ey]
  have s₀ : Shifted q m x y 0 m (set (set (set l 12 (y / 32)) 13 (y % 32)) 11 (y / 32)) :=
    ⟨Nat.zero_le _, .refl _ _ _, ((hq.set (by unfold work; omega)).set (by unfold work; omega)).set (by unfold work; omega), ⟨rfl, rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  refine wp_mono (Q' := fun m' l' => ∃ i, l' 11 = y / 32 + i ∧ Shifted q m x y i m' l')
    (wp_when (fun _ => wp_shiftfast h hy hk rfl s₀ fun i _ _ e a => ⟨i, e, a⟩) fun _ => ⟨0, rfl, s₀⟩) ?_
  rintro m₁ l₁ ⟨i, e, a⟩
  refine wp_loop (fun m' l' => ∃ i, l' 11 = y / 32 + i ∧ Shifted q m x y i m' l') ⟨i, e, a⟩ ?_ ?_
  · rintro k - m' l' ⟨i, e11, s⟩ hc
    have a := s.lay
    have u := s.upto
    obtain ⟨e12, e13⟩ := s.by_
    have hi := s.le
    evloc [a.N, e11, e12] at hc
    have hc : i < q.N := by omega
    have p : ∀ j, pad (cells m' q.ax) q.kx j = x / β ^ j % β := fun j => by
      rw [← h.x.eq, ← pad_digit]
      unfold pad; split
      · exact u.cells (by omega) (by omega)
      · rfl
    have e : (y / 32 + i + 1) % 2 ^ 64 = y / 32 + i + 1 := Nat.mod_eq_of_lt (by omega)
    refine wp_seq (wp_get e11 (by rw [a.ax]; omega) (wp_seq (wp_set (wp_seq (wp_get (i := y / 32 + i + 1) ?_ ?_ (wp_seq (wp_set ?_)))))))
    · evloc [e11, e]
    · evloc [a.ax]; omega
    evloc [a.ax, a.kx, p, e11, e]
    refine wp_digit (Nat.le_of_lt ht) hc ?_ fun m₆ u₆ c1 c2 => ⟨i + 1, ?_, s.next hc u₆ ?_ ?_ ?_ c2⟩
    · evloc [a.z, e12]; omega
    · evloc; omega
    · exact (((a.set (by unfold work; omega)).set (by unfold work; omega)).set (by unfold work; omega)).set (by unfold work; omega)
    · evloc [e12, e13]; exact ⟨trivial, trivial⟩
    · evloc [e13] at c1; exact c1
  · rintro m' l' ⟨i, e11, hi, u, a, ⟨e12, -⟩, hs⟩ hc
    evloc [a.N, e11, e12] at hc
    obtain rfl : i = q.N := by omega
    refine hQ _ _ ⟨u, a.z, by rw [a.N]; omega, ?_, a.rest⟩
    rw [a.N, digits_congr hs, digits_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← h.x.eq]
    refine Nat.lt_of_lt_of_le (digits_lt (fun j => cells_lt m q.ax j) _) ?_
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Soulgem.R
