module

public import Soulgem.Checker.Numbers.Num

/-! Digits: where a number's digits stand, and the loops of `x * y + w`. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m₀ m' m'' : Mem} {G : Ghost}
variable {Q : Mem → Loc → Prop} {l : Loc}

macro "loc" : tactic => `(tactic| simp only [set, Nat.reduceEqDiff, ite_true, ite_false])

/-- A number of the third kind has a recipe; its length is in the low bits. -/
def bigC (v : Nat) : Cnd := .not (L .vb &v ≺ #(2 ^ 31))

def ownerE (a : Exp) : Exp := #(TOP + 2 ^ 27) ⊞ .low 10 (.shr 17 a)

def standC (v a k : Nat) : Cnd := #0 ≺ &k ⋏ #0 ≺ &a ⋏ (&a ⊞ &k ≺ C 1 ⊞ #1 ⋎ L .av (ownerE &a) ≐ &v)

def getNum (v a k : Nat) (s : Exp) : Stmt :=
  a ≔ L .va &v ;; k ≔ L .vb &v ;; .ite (&k ≐ #0) (.store .av s &a ;; a ≔ s ;; k ≔ #1)
    (when (.not (&k ≺ #(2 ^ 31))) (k ≔ &k ⊟ #(2 ^ 31) ;; a ≔ L .vm &v ;; need (standC v a k)))

def getDigit (r a k : Nat) : Stmt := .ite (&11 ≺ &k) (r ≔ L .av (&a ⊞ &11)) (r ≔ #0)

/-- The digit in local `x` goes to `i`, unless it is there: cells never written hold 0 and take no memory. -/
def putDigit (i : Exp) (x : Nat) : Stmt := when (.not (L .av i ≐ .low 32 &x)) (.store .av i &x)

/-- Rounds of eight steps while 7 more follow; `f k` is the step for number `&i + k`. -/
def eights (i : Nat) (N : Exp) (f : Nat → Stmt) : Stmt := .loop (&i ⊞ #7 ≺ N)
  (f 0 ;; f 1 ;; f 2 ;; f 3 ;; f 4 ;; f 5 ;; f 6 ;; f 7 ;; i ≔ &i ⊞ #8)

def zero4 (f : Nat → Exp) : Cnd := .or (.or (f 0) (f 1)) (.or (f 2) (f 3)) ≐ #0

abbrev rowsAt : Nat := 3 * 2 ^ 30 + 6

/-! `x * y + w`: 3 5 7 cells of the numbers, 4 6 8 the lengths, 9 10 of the result; 11 row, 12 its factor, 13 column,
14 carry, 15 sum, 17 first cell of the row. -/

namespace macP
def noW : Cnd := &8 ≐ #1 ⋏ L .av &7 ≐ #0
def copy : Stmt := 11 ≔ #0 ;; when (&21 ≺ #1024 ⋏ noW) (eights 11 (&10) fun k => .store .av (&9 ⊞ &11 ⊞ #k) #0) ;; .loop (&11 ≺ &10) (getDigit 15 7 8 ;; putDigit (&9 ⊞ &11) 15 ;; 11 ≔ &11 ⊞ #1)
def put (e : Exp) : Stmt := 15 ≔ e ;; putDigit (&17 ⊞ &13) 15 ;; 14 ≔ .shr 32 &15 ;; 13 ≔ &13 ⊞ #1
def run : Stmt :=
  eights 13 (&6) (fun k => 15 ≔ .mul &12 (L .av (&5 ⊞ &13 ⊞ #k)) ⊞ L .av (&17 ⊞ &13 ⊞ #k) ⊞ &14 ;; .store .av (&17 ⊞ &13 ⊞ #k) &15 ;; 14 ≔ .shr 32 &15) ;;
  .loop (&13 ≺ &6) (put (.mul &12 (L .av (&5 ⊞ &13)) ⊞ L .av (&17 ⊞ &13) ⊞ &14))
def row : Stmt := run ;;
  .loop (.not (&14 ≐ #0)) (need (&17 ⊞ &13 ≺ &9 ⊞ &10) ;; put (L .av (&17 ⊞ &13) ⊞ &14))
def rows : Stmt := 11 ≔ #0 ;; .loop (&11 ≺ &4)
  (.loop (&11 ⊞ #4 ≺ &4 ⋏ zero4 fun k => L .av (&3 ⊞ &11 ⊞ #k)) (11 ≔ &11 ⊞ #4) ;; 12 ≔ L .av (&3 ⊞ &11) ;; when (.not (&12 ≐ #0)) (17 ≔ &9 ⊞ &11 ;; 13 ≔ #0 ;; 14 ≔ #0 ;; row) ;; 11 ≔ &11 ⊞ #1)
/-- A square: the products of two different digits once, then all of them twice and the squares of the digits. -/
def half : Stmt := 11 ≔ #0 ;; .loop (&11 ≺ &4)
  (12 ≔ L .av (&3 ⊞ &11) ;; 17 ≔ &9 ⊞ &11 ;; 13 ≔ &11 ⊞ #1 ;; 14 ≔ #0 ;; run ;; .store .av (&17 ⊞ &13) &14 ;; 11 ≔ &11 ⊞ #1)
def twice : Stmt := 11 ≔ #0 ;; 14 ≔ #0 ;; 17 ≔ &9 ;; .loop (&11 ≺ &4)
  (12 ≔ L .av (&3 ⊞ &11) ;; 12 ≔ .mul &12 &12 ;;
    15 ≔ .shl 1 (L .av &17) ⊞ .low 32 &12 ⊞ &14 ;; .store .av &17 &15 ;;
    15 ≔ .shl 1 (L .av (&17 ⊞ #1)) ⊞ .shr 32 &12 ⊞ .shr 32 &15 ;; .store .av (&17 ⊞ #1) &15 ;; 14 ≔ .shr 32 &15 ;;
    17 ≔ &17 ⊞ #2 ;; 11 ≔ &11 ⊞ #1)
def isSquare : Cnd := &3 ≐ &5 ⋏ &4 ≐ &6 ⋏ noW ⋏ &4 ≺ .shl 3 (L .dg #rowsAt)
def product : Stmt := copy ;; .ite isSquare (half ;; twice) rows
end macP

section
variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m : Mem} {Q : Mem → Loc → Prop} {l : Loc}

theorem wp_eights {i j₀ M : Nat} {N : Exp} {f : Nat → Stmt} (K : Nat → Mem → Loc → Prop) (h1 : l i = j₀) (h0 : K j₀ m l)
    (hN : ∀ j m l, K j m l → l i = j → N.eval m l = M ∧ j < 2 ^ 63) (hv : ∀ j m l v, K j m l → K j m (set l i v))
    (step : ∀ j k m l n', n' ≤ n → k < 8 → l i = j → j + 7 < M → K (j + k) m l →
      wp (prog X) (fun _ => True) n' (f k) (fun m' l' => l' i = j ∧ K (j + k + 1) m' l') m l)
    (hQ : ∀ j m l, j₀ ≤ j → l i = j → K j m l → Q m l) : wp (prog X) (fun _ => True) n (eights i N f) Q m l := by
  refine wp_loop (fun m' l' => ∃ j, j₀ ≤ j ∧ l' i = j ∧ K j m' l') ⟨_, Nat.le_refl _, h1, h0⟩ ?_ fun m' l' ⟨j, a, b, c⟩ _ => hQ j m' l' a b c
  rintro n' hn m' l' ⟨j, hj, e, h⟩ hc
  obtain ⟨e1, e2⟩ := hN _ _ _ h e
  have hc : (l' i + 7) % 2 ^ 64 < N.eval m' l' := hc
  rw [e1, e] at hc
  have hc : j + 7 < M := by omega
  have one : ∀ k < 8, ∀ {s : Stmt} {R : Mem → Loc → Prop}, (∀ m l, l i = j ∧ K (j + k + 1) m l → wp (prog X) (fun _ => True) n' s R m l) →
      ∀ m l, l i = j ∧ K (j + k) m l → wp (prog X) (fun _ => True) n' (f k ;; s) R m l := fun k hk s R hs m l h =>
    wp_seq (wp_mono (step j k m l n' hn hk h.1 hc h.2) hs)
  refine one 0 (by decide) (one 1 (by decide) (one 2 (by decide) (one 3 (by decide) (one 4 (by decide) (one 5 (by decide)
    (one 6 (by decide) (one 7 (by decide) fun m l h => wp_set ⟨j + 8, by omega, ?_, hv _ _ _ _ h.2⟩))))))) m' l' ⟨e, h⟩
  simp only [set, ite_true, Exp.eval, h.1]; omega

theorem zero4_zero {f : Nat → Exp} (h : (zero4 f).holds m l) : ∀ k < 4, (f k).eval m l = 0 := by
  have h : (((f 0).eval m l ||| (f 1).eval m l) ||| ((f 2).eval m l ||| (f 3).eval m l)) = 0 := h
  simp only [Nat.or_eq_zero_iff] at h
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  exacts [h.1.1, h.1.2, h.2.1, h.2.2]

theorem xor_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  have := congrArg (· ^^^ b) h
  simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this

theorem digits_skip {f : Nat → Nat} {i : Nat} (c : Nat) (h : ∀ k < c, f (i + k) = 0) : digits f (i + c) = digits f i := by
  induction c with
  | zero => rfl
  | succ c ih => rw [← Nat.add_assoc, digits, ih fun k hk => h k (by omega), h c (by omega), Nat.zero_mul, Nat.add_zero]
end

scoped notation "β" => (2 ^ 32 : Nat)

def cells (m : Mem) (a : Nat) (i : Nat) : Nat := rd m .av (a + i)

theorem cells_lt (m : Mem) (a i : Nat) : cells m a i < β := rd_lt m .av _

theorem digits_put {f g : Nat → Nat} {k N : Nat} (hk : k < N) (h : ∀ i < N, i ≠ k → g i = f i) :
    digits g N + f k * β ^ k = digits f N + g k * β ^ k := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [digits]
    by_cases e : k = N
    · subst e; rw [digits_congr fun i hi => h i (by omega) (by omega)]; omega
    · have := ih (by omega) fun i hi => h i (by omega)
      rw [h N (by omega) (Ne.symm e)]; omega

theorem digits_lt {f : Nat → Nat} (h : ∀ i, f i < β) (n : Nat) : digits f n < β ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have h2 := Nat.mul_le_mul_right (β ^ n) (h n)
    have h3 : β ^ (n + 1) = β * β ^ n := Nat.pow_succ'
    rw [Nat.succ_mul] at h2; rw [digits, h3]; omega

theorem digits_pad {f : Nat → Nat} {k N : Nat} (hk : k ≤ N) (h : ∀ i < N, k ≤ i → f i = 0) :
    digits f N = digits f k := by
  induction N with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ N ih =>
    by_cases e : k = N + 1
    · rw [e]
    · rw [digits, h N (by omega) (by omega), ih (by omega) fun i hi => h i (by omega)]; omega

theorem split_pow (b t k : Nat) : t * b ^ k = t / b * b ^ (k + 1) + t % b * b ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm (b ^ k), ← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod']

theorem digits_col {f g : Nat → Nat} {k N p c : Nat} (hk : k < N) (h : ∀ i < N, i ≠ k → g i = f i)
    (hg : g k = (p + f k + c) % β) :
    digits g N + (p + f k + c) / β * β ^ (k + 1) = digits f N + (p + c) * β ^ k := by
  have h1 := digits_put hk h
  have h2 : (p + f k + c) * β ^ k = (p + f k + c) / β * β ^ (k + 1) + g k * β ^ k := by
    rw [hg]; exact split_pow _ _ _
  have h3 : (p + f k + c) * β ^ k = (p + c) * β ^ k + f k * β ^ k := by grind
  omega

def Upto (z N : Nat) (m m' : Mem) : Prop := ∀ c i, (c = .av → i % 2 ^ 32 < z ∨ z + N ≤ i % 2 ^ 32) → rd m' c i = rd m c i

theorem Upto.refl (z N : Nat) (m : Mem) : Upto z N m m := fun _ _ _ => rfl

theorem Upto.trans {z N : Nat} (h : Upto z N m m') (h' : Upto z N m' m'') : Upto z N m m'' :=
  fun c i hc => (h' c i hc).trans (h c i hc)

theorem Upto.wide {z N z' N' : Nat} (h : Upto z N m m') (h1 : z' ≤ z) (h2 : z + N ≤ z' + N') : Upto z' N' m m' :=
  fun c i hc => h c i fun e => (hc e).imp (Nat.lt_of_lt_of_le · h1) (Nat.le_trans h2)

theorem Upto.wr {z N i : Nat} (v : Nat) (h : z ≤ i) (hN : i < z + N) (hi : i < 2 ^ 32) : Upto z N m (wr m .av i v) := by
  intro c j hc
  rw [rd_wr, ite_eq_right]; rintro ⟨rfl, h2⟩; have := hc rfl; omega

theorem Upto.cells {z N a i : Nat} (h : Upto z N m m') (hi : a + i < 2 ^ 32) (h' : a + i < z ∨ z + N ≤ a + i) :
    cells m' a i = cells m a i := h _ _ fun _ => by omega

theorem cells_wr {z k v N : Nat} (hz : z + N ≤ 2 ^ 32) (hk : k < N) :
    cells (wr m .av (z + k) v) z k = v % β ∧
      ∀ i < N, i ≠ k → cells (wr m .av (z + k) v) z i = cells m z i := by
  constructor
  · rw [cells, rd_wr, ite_eq_left ⟨rfl, rfl⟩]; rfl
  · intro i hi hne
    rw [cells, rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; rfl

theorem wp_digit {z k N x : Nat} {i : Exp} (hz : z + N ≤ 2 ^ 32) (hk : k < N) (hi : i.eval m l = z + k)
    (hQ : ∀ m', Upto z N m m' → cells m' z k = l x % β → (∀ j < N, j ≠ k → cells m' z j = cells m z j) → Q m' l) :
    wp (prog X) (fun _ => True) n (putDigit i x) Q m l := by
  refine wp_when (fun _ => wp_store ?_) fun h => ?_
  · rw [hi]
    exact hQ _ (.wr _ (Nat.le_add_right _ _) (by omega) (by omega)) (cells_wr hz hk).1 (cells_wr hz hk).2
  · simp only [Cnd.holds, Exp.eval, hi, Classical.not_not] at h
    exact hQ _ (.refl _ _ _) h fun _ _ _ => rfl

structure Opd (m : Mem) (a k v : Nat) : Prop where
  pos : 0 < k
  le : a + k ≤ 2 ^ 32
  eq : digits (cells m a) k = v

theorem Opd.upto {a k v z N : Nat} (h : Opd m a k v) (hm : Upto z N m m') (h' : a + k ≤ z ∨ z + N ≤ a) : Opd m' a k v :=
  ⟨h.pos, h.le, by rw [← h.eq]; exact digits_congr fun i hi => hm.cells (by have := h.le; omega) (by omega)⟩

def pad (f : Nat → Nat) (k i : Nat) : Nat := if i < k then f i else 0

theorem pad_lt (m : Mem) (a k i : Nat) : pad (cells m a) k i < β := by
  unfold pad; split
  · exact cells_lt _ _ _
  · decide

theorem Opd.pad {a k v N : Nat} (h : Opd m a k v) (hN : k ≤ N) : digits (R.pad (cells m a) k) N = v := by
  rw [digits_pad hN fun i _ h => by rw [R.pad, ite_eq_right (by omega)], ← h.eq]
  exact digits_congr fun i hi => by rw [R.pad, ite_eq_left hi]

theorem wp_get {r a k i : Nat} (h11 : l 11 = i) (hi : l a + i < 2 ^ 64)
    (hQ : Q m (set l r (pad (cells m (l a)) (l k) i))) : wp (prog X) (fun _ => True) n (getDigit r a k) Q m l := by
  refine wp_ite (fun h => wp_set ?_) fun h => wp_set ?_ <;> evloc [h11] at h ⊢
  · rw [pad, ite_eq_left h] at hQ; rw [Nat.mod_eq_of_lt hi]; exact hQ
  · rw [pad, ite_eq_right h] at hQ; exact hQ

theorem IsNum.stands (hI : Inv m G B) {v x n : Nat} (hx : IsNum m G v x) (hn : rd m .vb v = 2 ^ 31 + n) (h1 : 0 < n)
    (h2 : 0 < rd m .vm v) (h3 : (rd m .vm v + n) % 2 ^ 64 < (nav m + 1) % 2 ^ 64 ∨
      rd m .av (((15 * 2 ^ 28 + 2 ^ 27) + rd m .vm v / 2 ^ 17 % 2 ^ 10) % 2 ^ 64) = v) :
    (rd m .vm v + n ≤ nav m ∨ TOP ≤ rd m .vm v ∧ rd m .vm v + n ≤ TOP + 2 ^ 27) ∧ digits (cells m (rd m .vm v)) n = x := by
  have hn' := hI.nav
  have lt : rd m .vm v < 2 ^ 32 := rd_lt m .vm _
  have lb : rd m .vb v < 2 ^ 32 := rd_lt m .vb _
  rcases hI.digs _ hx.is hx.kind n x hn hx.leaf with h | ⟨h, h'⟩ | ⟨s', a1, a2, a3, a4⟩
  · omega
  · exact ⟨.inl h, h'⟩
  · unfold placeOf at a2
    refine ⟨.inr (by omega), a4 ?_⟩
    rcases h3 with h3 | h3
    · omega
    · rwa [show ((15 * 2 ^ 28 + 2 ^ 27) + rd m .vm v / 2 ^ 17 % 2 ^ 10) % 2 ^ 64 = ownerOf s' by unfold ownerOf; omega] at h3

theorem wp_getNum (hI : Inv m₀ G B) {v a k x s : Nat} {e : Exp} (hx : IsNum m₀ G (l v) x)
    (hm : Upto (nav m₀) 3 m₀ m) (hs : nav m₀ ≤ s ∧ s < nav m₀ + 3) (ht : nav m₀ + 3 ≤ TOP)
    (he : ∀ m l', (∀ y, y ≠ a → y ≠ k → l' y = l y) → e.eval m l' = s) (hva : v ≠ a) (hvk : v ≠ k) (hak : a ≠ k)
    (hQ : ∀ m' l', Upto s 1 m m' → (∀ y, y ≠ a → y ≠ k → l' y = l y) → Opd m' (l' a) (l' k) x →
      l' a + l' k ≤ s + 1 ∨ TOP ≤ l' a → Q m' l') :
    wp (prog X) (fun _ => True) n (getNum v a k e) Q m l := by
  have ea : rd m .va (l v) = rd m₀ .va (l v) := hm _ _ (by simp)
  have eb : rd m .vb (l v) = rd m₀ .vb (l v) := hm _ _ (by simp)
  have ev : rd m .vm (l v) = rd m₀ .vm (l v) := hm _ _ (by simp)
  refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun hc => wp_seq (wp_store (wp_seq (wp_set (wp_set ?_))))) fun hc => wp_when (fun hb => ?_) fun hb => ?_))))
  · evloc [hva, eb] at hc
    obtain ⟨h1, -⟩ := hx.value hI (by omega)
    rw [he _ _ (fun y h1 h2 => by simp only [set, h1, h2, ite_false]),
      he _ _ (fun y h1 h2 => by simp only [set, h1, h2, ite_false])]
    refine hQ _ _ (Upto.wr _ (Nat.le_refl _) (Nat.lt_succ_self _) (by omega)) (fun y h1 h2 => by simp only [set, h1, h2, ite_false]) ?_ ?_ <;>
      evloc [hak, ea]
    · refine ⟨Nat.one_pos, by omega, ?_⟩
      rw [digits, digits, cells, rd_wr, ite_eq_left ⟨rfl, by simp⟩, h1, num, ite_eq_left hc]
      have : rd m₀ .va (l v) < 2 ^ 32 := rd_lt m₀ .va _
      show 0 + _ % 2 ^ 32 * 1 = _
      omega
    · exact .inl (Nat.le_refl _)
  · evloc [hva, hvk, eb, Nat.not_lt] at hb
    have lt : rd m₀ .vb (l v) < 2 ^ 32 := rd_lt m₀ .vb _
    refine wp_seq (wp_set (wp_seq (wp_set (wp_need fun h => ?_))))
    simp only [standC, ownerE] at h
    evloc [hva, hvk, hak, hak.symm, eb, ev, (show rd m .gl 1 = nav m₀ from hm _ _ (by simp))] at h
    generalize hn : (rd m₀ .vb (l v) + 2 ^ 64 - 2 ^ 31) % 2 ^ 64 = n at h
    have hn' : rd m₀ .vb (l v) = 2 ^ 31 + n := by omega
    obtain ⟨h1, h2, h3⟩ := h
    rw [hm _ _ fun _ => by omega] at h3
    obtain ⟨y1, y2⟩ := hx.stands hI hn' h1 h2 h3
    refine hQ _ _ (.refl _ _ _) (fun y h1 h2 => by simp only [set, h1, h2, ite_false]) ?_ ?_ <;> evloc [hva, hvk, hak, hak.symm, eb, ev, hn]
    · refine ⟨h1, by omega, ?_⟩
      rw [← y2]; exact digits_congr fun i hi => hm.cells (by omega) (by omega)
    · omega
  · evloc [hva, hvk, eb, Classical.not_not] at hc hb
    obtain ⟨h1, h2⟩ := hx.value hI hb
    have h2 := h2 hc
    refine hQ _ _ (.refl _ _ _) (fun y h1 h2 => by simp only [set, h1, h2, ite_false]) ?_ ?_ <;> evloc [hak, hva, ea, eb]
    · refine ⟨Nat.pos_of_ne_zero hc, by omega, ?_⟩
      rw [h1, num, ite_eq_right hc]
      exact digits_congr fun i hi => hm.cells (by omega) (by omega)
    · omega

end Soulgem.R
