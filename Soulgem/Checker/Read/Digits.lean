module

public import Soulgem.Theory.Typing.Basics

/-! Up to eight digits at once, from eight bytes read as one number, first byte lowest. -/

@[expose] public section

namespace Soulgem.Reader

def lanes : List Nat → Nat
  | [] => 0
  | a :: s => a + 256 * lanes s

theorem lanes_lt : ∀ {s : List Nat}, (∀ a ∈ s, a < 256) → lanes s < 256 ^ s.length
  | [], _ => by decide
  | a :: s, h => by
    have h1 := h a (by simp)
    have h2 := lanes_lt (s := s) fun b hb => h b (by simp [hb])
    rw [lanes, List.length_cons, Nat.pow_succ]; omega

theorem lanes_append (a b : List Nat) : lanes (a ++ b) = lanes a + 256 ^ a.length * lanes b := by
  induction a with
  | nil => simp [lanes]
  | cons x a ih => simp only [List.cons_append, lanes, ih, List.length_cons, Nat.pow_succ]; grind

theorem lanes_zeros (n : Nat) (s : List Nat) : lanes (List.replicate n 0 ++ s) = 256 ^ n * lanes s := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, lanes, ih, Nat.pow_succ]; grind

theorem and_lane (k : Nat) {a b : Nat} (c d : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a + 2 ^ k * c) &&& (b + 2 ^ k * d) = (a &&& b) + 2 ^ k * (c &&& d) := by
  rw [Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a &&& b)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hb)]
  split <;> simp

theorem or_lane (k : Nat) {a b : Nat} (c d : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a + 2 ^ k * c) ||| (b + 2 ^ k * d) = (a ||| b) + 2 ^ k * (c ||| d) := by
  rw [Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a ||| b)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (Nat.or_lt_two_pow ha hb)]
  split <;> simp

def rep (c : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => c + 256 * rep c k

theorem rep_lt {c : Nat} (h : c < 256) (k : Nat) : rep c k < 256 ^ k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep, Nat.pow_succ]; omega

def less (k x : Nat) : Nat := (x + 256 ^ k - rep 48 k) % 256 ^ k

def marks (k d : Nat) : Nat := ((d + rep 6 k) % 256 ^ k ||| d) &&& rep 240 k

theorem lane_mod {a : Nat} (q p : Nat) (ha : a < 256) (hp : 0 < p) :
    (a + 256 * q) % (p * 256) = a + 256 * (q % p) := by
  have h := Nat.div_add_mod q p
  have h2 := Nat.mod_lt q hp
  have e : a + 256 * q = (a + 256 * (q % p)) + (p * 256) * (q / p) := by
    calc a + 256 * q = a + 256 * (p * (q / p) + q % p) := by rw [h]
      _ = _ := by grind
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem less_digit (k : Nat) {a : Nat} (y : Nat) (ha : 48 ≤ a) (ha' : a < 58) :
    less (k + 1) (a + 256 * y) = (a - 48) + 256 * less k y := by
  have := rep_lt (c := 48) (by decide) k
  simp only [less, rep, Nat.pow_succ]
  rw [← lane_mod _ _ (by omega) (Nat.pow_pos (by decide))]
  congr 1; omega

theorem less_other (k : Nat) {a : Nat} (y : Nat) (ha : a < 48 ∨ 58 ≤ a) (ha' : a < 256) :
    ∃ b c, 10 ≤ b ∧ b < 256 ∧ c < 256 ^ k ∧ less (k + 1) (a + 256 * y) = b + 256 * c := by
  have := rep_lt (c := 48) (by decide) k
  have p : 0 < 256 ^ k := Nat.pow_pos (by decide)
  simp only [less, rep, Nat.pow_succ]
  rcases ha with ha | ha
  · refine ⟨a + 208, (y + 256 ^ k - rep 48 k - 1) % 256 ^ k, by omega, by omega, Nat.mod_lt _ p, ?_⟩
    rw [← lane_mod _ _ (by omega) p]; congr 1; omega
  · refine ⟨a - 48, (y + 256 ^ k - rep 48 k) % 256 ^ k, by omega, by omega, Nat.mod_lt _ p, ?_⟩
    rw [← lane_mod _ _ (by omega) p]; congr 1; omega

theorem marks_lane (k : Nat) {a : Nat} (d : Nat) (ha : a < 256) :
    ∃ f, marks (k + 1) (a + 256 * d) = (((a + 6) % 256 ||| a) &&& 240) + 256 * f ∧
      (a < 250 → f = marks k d) := by
  refine ⟨((d + rep 6 k + (a + 6) / 256) % 256 ^ k ||| d) &&& rep 240 k, ?_, fun h => ?_⟩
  · simp only [marks, rep, Nat.pow_succ]
    rw [show a + 256 * d + (6 + 256 * rep 6 k) = (a + 6) % 256 + 256 * (d + rep 6 k + (a + 6) / 256) by omega,
      lane_mod _ _ (Nat.mod_lt _ (by decide)) (Nat.pow_pos (by decide))]
    have e1 := or_lane 8 ((d + rep 6 k + (a + 6) / 256) % 256 ^ k) d (Nat.mod_lt (a + 6) (by decide)) ha
    have e2 := and_lane 8 ((d + rep 6 k + (a + 6) / 256) % 256 ^ k ||| d) (rep 240 k)
      (Nat.or_lt_two_pow (n := 8) (Nat.mod_lt (a + 6) (by decide)) ha) (show 240 < 2 ^ 8 by decide)
    simp only [Nat.reducePow] at e1 e2
    rw [e1, e2]
  · rw [show (a + 6) / 256 = 0 by omega]; rfl

def IsDigit (a : Nat) : Prop := 48 ≤ a ∧ a < 58

theorem scan_part {ds : List Nat} (hd : ∀ a ∈ ds, IsDigit a) {b : Nat} (hb : b < 256) (hb' : ¬ IsDigit b)
    (s : List Nat) : let k := ds.length + 1 + s.length
    let d := less k (lanes (ds ++ b :: s))
    (∃ j u, 4 ≤ j ∧ j < 8 ∧ marks k d = 2 ^ (8 * ds.length + j) * (2 * u + 1)) ∧
      ∃ r, d = lanes (ds.map (· - 48)) + 256 ^ ds.length * r := by
  induction ds with
  | nil =>
    simp only [List.length_nil, List.nil_append, lanes, Nat.zero_add, Nat.add_comm 1, List.map_nil]
    obtain ⟨x, c, h1, h2, h3, h4⟩ := less_other s.length (lanes s) (a := b) (by unfold IsDigit at hb'; omega) hb
    rw [h4]
    obtain ⟨f, h5, -⟩ := marks_lane s.length c h2
    refine ⟨?_, x + 256 * c, by simp⟩
    have key : ∀ x < 256, 10 ≤ x → ∃ j < 8, ∃ u < 8, 4 ≤ j ∧ ((x + 6) % 256 ||| x) &&& 240 = 2 ^ j * (2 * u + 1) := by
      decide +kernel
    obtain ⟨j, j1, u, -, j2, h6⟩ := key x h2 h1
    refine ⟨j, u + 2 ^ (7 - j) * f, j2, j1, ?_⟩
    rw [h5, h6]
    have : (256 : Nat) = 2 ^ j * (2 * 2 ^ (7 - j)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add, show j + (7 - j).succ = 8 by omega]
    calc _ = 2 ^ j * (2 * u + 1) + 2 ^ j * (2 * 2 ^ (7 - j)) * f := by rw [← this]
      _ = _ := by grind
  | cons a ds ih =>
    obtain ⟨⟨j, u, h1, h2, h3⟩, r, h4⟩ := ih fun a h => hd a (by simp [h])
    have ha := hd a (by simp); unfold IsDigit at ha
    simp only [List.length_cons, List.cons_append, lanes, List.map_cons]
    rw [show ds.length + 1 + 1 + s.length = (ds.length + 1 + s.length) + 1 by omega, less_digit _ _ ha.1 ha.2]
    obtain ⟨f, h5, h6⟩ := marks_lane (ds.length + 1 + s.length)
      (less (ds.length + 1 + s.length) (lanes (ds ++ b :: s))) (a := a - 48) (by omega)
    have low : ∀ x < 10, ((x + 6) % 256 ||| x) &&& 240 = 0 := by decide
    refine ⟨⟨j, u, h1, h2, ?_⟩, r, ?_⟩
    · rw [h5, low _ (by omega), h6 (by omega), h3]
      rw [show 8 * (ds.length + 1) + j = 8 + (8 * ds.length + j) by omega, Nat.pow_add 2 8]; grind
    · rw [h4, Nat.pow_succ]; grind

theorem scan_all {ds : List Nat} (hd : ∀ a ∈ ds, IsDigit a) :
    let d := less ds.length (lanes ds)
    marks ds.length d = 0 ∧ d = lanes (ds.map (· - 48)) := by
  induction ds with
  | nil => decide
  | cons a ds ih =>
    obtain ⟨h1, h2⟩ := ih fun a h => hd a (by simp [h])
    have ha := hd a (by simp); unfold IsDigit at ha
    simp only [List.length_cons, lanes, List.map_cons]
    rw [less_digit _ _ ha.1 ha.2]
    obtain ⟨f, h5, h6⟩ := marks_lane ds.length (less ds.length (lanes ds)) (a := a - 48) (by omega)
    have low : ∀ x < 10, ((x + 6) % 256 ||| x) &&& 240 = 0 := by decide
    exact ⟨by rw [h5, low _ (by omega), h6 (by omega), h1], by rw [h2]⟩

def eight (x : Nat) : Nat :=
  let y := (x * 10 + x / 2 ^ 8) &&& 0x00FF00FF00FF00FF
  let z := (y * 100 + y / 2 ^ 16) &&& 0x0000FFFF0000FFFF
  (z * 10000 + z / 2 ^ 32) % 2 ^ 32

theorem and_ones {k n : Nat} (h : n < 2 ^ k) : n &&& (2 ^ k - 1) = n := by
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt h

theorem eight_eq {a b c d e f g h : Nat} (h0 : a < 10) (h1 : b < 10) (h2 : c < 10) (h3 : d < 10)
    (h4 : e < 10) (h5 : f < 10) (h6 : g < 10) (h7 : h < 10) : eight (lanes [a, b, c, d, e, f, g, h]) =
      10000000 * a + 1000000 * b + 100000 * c + 10000 * d + 1000 * e + 100 * f + 10 * g + h := by
  have hy : (lanes [a, b, c, d, e, f, g, h] * 10 + lanes [a, b, c, d, e, f, g, h] / 2 ^ 8) &&&
      0x00FF00FF00FF00FF = lanes [10 * a + b, 0, 10 * c + d, 0, 10 * e + f, 0, 10 * g + h, 0] := by
    rw [show lanes [a, b, c, d, e, f, g, h] * 10 + lanes [a, b, c, d, e, f, g, h] / 2 ^ 8 =
      lanes [10 * a + b, 10 * b + c, 10 * c + d, 10 * d + e, 10 * e + f, 10 * f + g, 10 * g + h, 10 * h] by
        simp only [lanes]; omega, show 0x00FF00FF00FF00FF = lanes [255, 0, 255, 0, 255, 0, 255, 0] by decide]
    have m : ∀ {n : Nat}, n < 256 → n &&& 255 = n := fun h => and_ones (k := 8) h
    simp only [lanes]
    have L : ∀ {a b : Nat} (c d : Nat), a < 256 → b < 256 →
        (a + 256 * c) &&& (b + 256 * d) = (a &&& b) + 256 * (c &&& d) := fun c d => and_lane 8 c d
    rw [L _ _ (by omega) (by decide), L _ _ (by omega) (by decide), L _ _ (by omega) (by decide),
      L _ _ (by omega) (by decide), L _ _ (by omega) (by decide), L _ _ (by omega) (by decide),
      L _ _ (by omega) (by decide), L _ _ (by omega) (by decide),
      m (by omega), m (by omega), m (by omega), m (by omega)]
    simp only [Nat.and_zero]
  have hz : ∀ A B C D : Nat, A < 100 → B < 100 → C < 100 → D < 100 →
      (lanes [A, 0, B, 0, C, 0, D, 0] * 100 + lanes [A, 0, B, 0, C, 0, D, 0] / 2 ^ 16) &&&
      0x0000FFFF0000FFFF = (100 * A + B) + 2 ^ 32 * (100 * C + D) := by
    intro A B C D hA hB hC hD
    rw [show lanes [A, 0, B, 0, C, 0, D, 0] * 100 + lanes [A, 0, B, 0, C, 0, D, 0] / 2 ^ 16 =
      (100 * A + B) + 2 ^ 16 * ((100 * B + C) + 2 ^ 16 * ((100 * C + D) + 2 ^ 16 * (100 * D))) by
        simp only [lanes]; omega,
      show 0x0000FFFF0000FFFF = 65535 + 2 ^ 16 * (0 + 2 ^ 16 * (65535 + 2 ^ 16 * 0)) by decide]
    have m : ∀ {n : Nat}, n < 65536 → n &&& 65535 = n := fun h => and_ones (k := 16) h
    rw [and_lane 16 _ _ (by omega) (by decide), and_lane 16 _ _ (by omega) (by decide),
      and_lane 16 _ _ (by omega) (by decide), m (by omega), m (by omega)]
    simp only [Nat.and_zero]; omega
  simp only [eight]
  rw [hy, hz _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  have last : ∀ x y : Nat, x < 10000 → y < 10000 →
      ((x + 2 ^ 32 * y) * 10000 + (x + 2 ^ 32 * y) / 2 ^ 32) % 2 ^ 32 = 10000 * x + y := by
    intro x y hx hy
    rw [show (x + 2 ^ 32 * y) / 2 ^ 32 = y by omega,
      show (x + 2 ^ 32 * y) * 10000 + y = (10000 * x + y) + 2 ^ 32 * (10000 * y) by grind]
    omega
  rw [last _ _ (by omega) (by omega)]; omega

def deci (ds : List Nat) : Nat := ds.foldl (fun n d => 10 * n + d) 0

theorem deci_zeros (n : Nat) (ds : List Nat) : deci (List.replicate n 0 ++ ds) = deci ds := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append]; exact ih

theorem eight_deci : ∀ {ds : List Nat}, (∀ a ∈ ds, a < 10) → ds.length = 8 → eight (lanes ds) = deci ds
  | [a, b, c, d, e, f, g, h], hd, _ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hd
    rw [eight_eq h0 h1 h2 h3 h4 h5 h6 h7]; simp only [deci, List.foldl]; omega

theorem eight_part {ds : List Nat} (hd : ∀ a ∈ ds, a < 10) (hl : ds.length ≤ 8) (r : Nat) :
    eight ((lanes ds + 256 ^ ds.length * r) * 2 ^ (64 - 8 * ds.length) % 2 ^ 64) = deci ds := by
  have e : 2 ^ (64 - 8 * ds.length) = 256 ^ (8 - ds.length) := by
    rw [show 64 - 8 * ds.length = 8 * (8 - ds.length) by omega, Nat.pow_mul]
  have p : 256 ^ ds.length * 256 ^ (8 - ds.length) = 2 ^ 64 := by
    rw [← Nat.pow_add, show ds.length + (8 - ds.length) = 8 by omega]
  have z : ∀ a ∈ List.replicate (8 - ds.length) 0 ++ ds, a < 10 := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · rw [(List.mem_replicate.mp h).2]; decide
    · exact hd a h
  have l : (List.replicate (8 - ds.length) 0 ++ ds).length = 8 := by simp; omega
  have w := lanes_lt (s := List.replicate (8 - ds.length) 0 ++ ds) fun a h => Nat.lt_trans (z a h) (by decide)
  rw [l] at w
  rw [e, show (lanes ds + 256 ^ ds.length * r) * 256 ^ (8 - ds.length) =
    256 ^ (8 - ds.length) * lanes ds + (256 ^ ds.length * 256 ^ (8 - ds.length)) * r by grind, p,
    Nat.add_mul_mod_self_left, ← lanes_zeros, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq w (by decide)), eight_deci z l, deci_zeros]

end Soulgem.Reader
