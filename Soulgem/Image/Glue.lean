import Soulgem.Compiler.Ev

/-! Splits runs among workers. `cu`: run count, run starts, from 16384 each group's first run. -/

namespace Soulgem.Glue

open R (Mem Loc Exp Cnd Stmt Fn Col rd wr wp set args)
open R.Exp (lit var load)

def ROW : Nat := 16382
/-- A group is named by one byte, its number, or that and 128. -/
def GROUPS : Nat := 118
def LONG : Nat := 2 ^ 27
open R (tight)

local infixr:20 " ;; " => Stmt.seq
def cu (i : Exp) : Exp := .load .cu i
def inc (x : Nat) : Stmt := .set x (.add (var x) (lit 1))
def need (c : Cnd) : Stmt := .ite c .skip .refuse

def cut : Stmt := need (.lt (var 0) (cu (lit 0))) ;; .set 0 (cu (.add (var 0) (lit 1)))

def gap (K : Nat) : Stmt :=
  need (.not (.lt (var 2) (var 1))) ;; .set 0 (.sub (var 2) (var 1)) ;; need (.not (.lt (lit K) (var 0)))

def size : Stmt :=
  .set 2 (cu (.add (var 0) (lit 2))) ;;
  .set 3 (.add (.load .wm (.add (.shr 20 (var 1)) (lit 64))) (.shl 20 (.shr 20 (var 1)))) ;;
  .ite (.and (.lt (var 1) (var 3)) (.lt (var 3) (var 2))) (.set 2 (var 3)) .skip ;; gap LONG

def last : Stmt := .ite (.eq (.add (var 0) (lit 1)) (cu (lit 0))) (.set 0 (lit 1)) (.set 0 (lit 0))

/-- A group has at most one run more: 16 below 512 runs, and beyond so many that `GROUPS` suffices. -/
def most : Exp := .add (lit 15) (.shl 4 (.shr 9 (var 2)))

/-- The groups get smaller towards the end, so that the workers end at about the same time. -/
def crew : Stmt :=
  need (.eq (cu (lit 1)) (lit 0)) ;; .set 2 (cu (lit 0)) ;; need (.lt (lit 0) (var 2)) ;; need (.lt (var 2) (lit (ROW + 1))) ;; .set 0 (lit 0) ;; .set 1 (lit 0) ;;
  .loop (.lt (var 1) (var 2)) (
    .store .cu (.add (var 0) (lit 16384)) (var 1) ;; inc 0 ;;
    .set 3 (.shr 4 (.sub (var 2) (var 1))) ;;
    .ite (.lt most (var 3)) (.set 3 most) .skip ;;
    .set 1 (.add (var 1) (.add (var 3) (lit 1))) ;;
    .ite (.lt (var 2) (var 1)) (.set 1 (var 2)) .skip) ;;
  .store .cu (.add (var 0) (lit 16384)) (var 1) ;; need (.not (.lt (lit GROUPS) (var 0)))

def runs : Stmt := .set 0 (cu (.add (var 0) (lit 16384)))

def seek (x : Exp) : Stmt := .set 3 (lit 0) ;; .loop (.and (.lt (var 3) (var 1)) (.not (.eq (.load .tx (var 3)) x))) (inc 3)

/-- 0 if a worker found a fault. Refuses unless the `l 1` bytes name each number from `b` on and below `e`, where `l 0` is `256 b + e`; then one more than the first group to be done yet,
which is 0 if a worker lacked room and else `e - b`. The table of the first process may then grow to its full size. -/
def cover : Stmt :=
  need (.lt (var 1) (lit 257)) ;; seek (lit 254) ;;
  .ite (.lt (var 3) (var 1)) (.set 0 (lit 0)) (
    .set 2 (.shr 8 (var 0)) ;; .set 0 (.and (var 0) (lit 255)) ;; .set 4 (.add (.sub (var 0) (var 2)) (lit 1)) ;; .loop (.lt (var 2) (var 0)) (seek (var 2) ;;
      .ite (.lt (var 3) (var 1)) .skip (seek (.add (var 2) (lit 128)) ;; need (.lt (var 3) (var 1)) ;; .set 4 (lit 1)) ;; inc 2) ;;
    .store .tx (lit tight) (lit 0) ;; .set 0 (var 4))

variable {P : Fn → Stmt} {m m' : Mem} {l l' : Loc} {n : Nat} {Q : Mem → Loc → Prop}

theorem of_wp {s : Stmt} (h : ∀ n, wp P (fun _ => True) n s Q m l) (he : C.Ev P s m l (.go m' l')) : Q m' l' := by
  obtain ⟨-, n, hn⟩ := he
  have := h n
  rwa [wp, hn] at this

theorem wp_need {I : Mem → Prop} {c : Cnd} (hi : I m) (h : c.holds m l → Q m l) : wp P I n (need c) Q m l :=
  R.wp_ite (fun hc => R.wp_skip (h hc)) fun _ => R.wp_refuse hi

theorem cut_ok {a : Nat} (he : C.Ev P cut m (args [a]) (.go m' l')) : m' = m ∧ a < rd m .cu 0 ∧ l' 0 = rd m .cu ((a + 1) % 2 ^ 64) := by
  refine of_wp (Q := fun m' l' => m' = m ∧ a < rd m .cu 0 ∧ l' 0 = rd m .cu ((a + 1) % 2 ^ 64)) (fun n => ?_) he
  refine R.wp_seq (wp_need trivial fun h => ?_)
  have h : a < rd m .cu 0 := h
  exact R.wp_set ⟨rfl, h, rfl⟩

theorem sub_wrap {x y : Nat} (h : ¬ y < x) (hy : y < 2 ^ 64) : y = x + (y + 2 ^ 64 - x) % 2 ^ 64 := by omega

theorem sub_eval {x y : Nat} (h1 : l 1 = x) (h2 : l 2 = y) : Exp.eval m l (Exp.sub (var 2) (var 1)) = (y + 2 ^ 64 - x) % 2 ^ 64 := by
  simp only [Exp.eval, h1, h2]

theorem bound_ok {K x y v : Nat} (hw : y = x + v) :
    wp P (fun _ => True) n (need (.not (.lt (lit K) (var 0)))) (fun m' l' => m' = m ∧ y = x + l' 0 ∧ l' 0 ≤ K) m (set l 0 v) := by
  refine wp_need trivial fun h => ?_
  have h : ¬ K < v := h
  exact ⟨rfl, hw, Nat.not_lt.mp h⟩

theorem gap_ok {K x y : Nat} (h1 : l 1 = x) (h2 : l 2 = y) (hy : y < 2 ^ 64) :
    wp P (fun _ => True) n (gap K) (fun m' l' => m' = m ∧ y = x + l' 0 ∧ l' 0 ≤ K) m l := by
  refine R.wp_seq (wp_need trivial fun h => ?_)
  have h : ¬ l 2 < l 1 := h
  rw [h1, h2] at h
  refine R.wp_seq (R.wp_set ?_)
  rw [sub_eval h1 h2]
  exact bound_ok (sub_wrap h hy)

theorem size_ok {a o : Nat} (he : C.Ev P size m (args [a, o]) (.go m' l')) :
    m' = m ∧ o + l' 0 ≤ rd m .cu ((a + 2) % 2 ^ 64) ∧ (l' 0 = 0 → o = rd m .cu ((a + 2) % 2 ^ 64)) ∧ l' 0 ≤ LONG := by
  have tail : ∀ {l : Loc} {n z : Nat}, l 1 = o → l 2 = z → z < 2 ^ 64 → wp P (fun _ => True) n (.ite (.and (.lt (var 1) (var 3)) (.lt (var 3) (var 2))) (.set 2 (var 3)) .skip ;; gap LONG)
      (fun m' l' => m' = m ∧ o + l' 0 ≤ z ∧ (l' 0 = 0 → o = z) ∧ l' 0 ≤ LONG) m l := fun {l n z} h1 h2 hz => by
    have cond : ∀ (l : Loc) (y : Nat), l 1 = o → l 2 = y → y ≤ z → (o = y → y = z) → wp P (fun _ => True) n (gap LONG) (fun m' l' => m' = m ∧ o + l' 0 ≤ z ∧ (l' 0 = 0 → o = z) ∧ l' 0 ≤ LONG) m l :=
      fun l y h1 h2 hy hz' => R.wp_mono (gap_ok h1 h2 (Nat.lt_of_le_of_lt hy hz)) fun m' l' ⟨e, h, h'⟩ => ⟨e, by omega, fun h0 => by omega, h'⟩
    refine R.wp_seq (R.wp_ite (fun h => R.wp_set (cond _ (l 3) h1 rfl ?_ ?_)) fun _ => R.wp_skip (cond l z h1 h2 (Nat.le_refl z) fun _ => rfl))
    · have h : l 1 < l 3 ∧ l 3 < l 2 := h
      omega
    · have h : l 1 < l 3 ∧ l 3 < l 2 := h
      omega
  exact of_wp (fun n => R.wp_seq (R.wp_set (R.wp_seq (R.wp_set (tail (z := rd m .cu ((a + 2) % 2 ^ 64)) rfl rfl (R.rd_lt m .cu _)))))) he

theorem last_ok {a : Nat} (he : C.Ev P last m (args [a]) (.go m' l')) : m' = m ∧ (l' 0 = 0 ↔ (a + 1) % 2 ^ 64 ≠ rd m .cu 0) := by
  refine of_wp (Q := fun m' l' => m' = m ∧ (l' 0 = 0 ↔ (a + 1) % 2 ^ 64 ≠ rd m .cu 0)) (fun n => ?_) he
  refine R.wp_ite (fun h => ?_) fun h => ?_
  · have h : (a + 1) % 2 ^ 64 = rd m .cu 0 := h
    exact R.wp_set ⟨rfl, fun h' => absurd (show 1 = 0 from h') (by decide), fun h' => absurd h h'⟩
  · have h : (a + 1) % 2 ^ 64 ≠ rd m .cu 0 := h
    exact R.wp_set ⟨rfl, fun _ => h, fun _ => rfl⟩

structure Planned (m m' : Mem) (G : Nat) : Prop where
  start : rd m .cu 1 = 0
  cols : ∀ c, c ≠ .cu → m' c = m c
  cu : ∀ i < 16384, m' .cu i = m .cu i
  pos : 0 < G
  few : G ≤ GROUPS
  row : rd m .cu 0 ≤ ROW
  low : rd m' .cu 16384 = 0
  up : ∀ j < G, rd m' .cu (16384 + j) < rd m' .cu (16384 + (j + 1))
  high : rd m' .cu (16384 + G) = rd m .cu 0

theorem crew_ok (he : C.Ev P crew m (args []) (.go m' l')) : Planned m m' (l' 0) := by
  refine of_wp (Q := fun m' l' => Planned m m' (l' 0)) (fun n => R.wp_seq (wp_need trivial fun h0 => R.wp_seq (R.wp_set (R.wp_seq (wp_need trivial fun h1 =>
    R.wp_seq (wp_need trivial fun h2 => R.wp_seq (R.wp_set (R.wp_seq (R.wp_set (R.wp_seq ?_)))))))))) he
  have e : ROW = 16382 := rfl
  have eG : GROUPS = 118 := rfl
  have h1 : 0 < rd m .cu 0 := h1
  have h2 : rd m .cu 0 < 16383 := h2
  have back : ∀ (m₁ : Mem) (g v : Nat) (i : Nat), g ≤ 16382 → i ≤ g → rd (wr m₁ .cu ((g + 16384) % 2 ^ 64) v) .cu (16384 + i) = if i = g then v % 2 ^ 64 else rd m₁ .cu (16384 + i) := fun m₁ g v i hg hi => by
    unfold rd wr
    by_cases h : i = g
    · subst h; rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left rfl]; rfl
    · rw [ite_eq_right (by rintro ⟨-, h'⟩; omega), ite_eq_right h]
  have far : ∀ (m₁ : Mem) (g v : Nat) (i : Nat), g ≤ 16382 → i < 16384 → wr m₁ .cu ((g + 16384) % 2 ^ 64) v .cu i = m₁ .cu i := fun m₁ g v i hg hi => by
    unfold wr; rw [ite_eq_right (by rintro ⟨-, h'⟩; omega)]
  have out : ∀ (m₁ : Mem) (g v : Nat) c, c ≠ .cu → wr m₁ .cu g v c = m₁ c := fun m₁ g v c hc => by
    funext j; unfold wr; rw [ite_eq_right (by rintro ⟨h', -⟩; exact hc h')]
  refine R.wp_loop (fun m' l => l 2 = rd m .cu 0 ∧ l 0 ≤ l 1 ∧ l 1 ≤ l 2 ∧ (l 0 = 0 → l 1 = 0) ∧ (∀ c, c ≠ .cu → m' c = m c) ∧ (∀ i < 16384, m' .cu i = m .cu i) ∧
      (0 < l 0 → rd m' .cu 16384 = 0) ∧ (∀ j < l 0, rd m' .cu (16384 + j) < l 1) ∧ ∀ j, j + 1 < l 0 → rd m' .cu (16384 + j) < rd m' .cu (16384 + (j + 1)))
    ⟨rfl, Nat.le_refl _, Nat.zero_le _, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, nofun, nofun, nofun⟩ ?_ ?_
  · intro k _ m₁ l ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ hc
    have hc : l 1 < l 2 := hc
    have g1 : (l 0 + 1) % 2 ^ 64 = l 0 + 1 := by omega
    have key : ∀ x, l 1 < x → x ≤ l 2 → ∀ l' : Loc, l' 2 = l 2 → l' 0 = (l 0 + 1) % 2 ^ 64 → l' 1 = x →
        l' 2 = rd m .cu 0 ∧ l' 0 ≤ l' 1 ∧ l' 1 ≤ l' 2 ∧ (l' 0 = 0 → l' 1 = 0) ∧ (∀ c, c ≠ .cu → wr m₁ .cu ((l 0 + 16384) % 2 ^ 64) (l 1) c = m c) ∧
        (∀ i < 16384, wr m₁ .cu ((l 0 + 16384) % 2 ^ 64) (l 1) .cu i = m .cu i) ∧ (0 < l' 0 → rd (wr m₁ .cu ((l 0 + 16384) % 2 ^ 64) (l 1)) .cu 16384 = 0) ∧
        (∀ j < l' 0, rd (wr m₁ .cu ((l 0 + 16384) % 2 ^ 64) (l 1)) .cu (16384 + j) < l' 1) ∧
        ∀ j, j + 1 < l' 0 → rd (wr m₁ .cu ((l 0 + 16384) % 2 ^ 64) (l 1)) .cu (16384 + j) < rd (wr m₁ .cu ((l 0 + 16384) % 2 ^ 64) (l 1)) .cu (16384 + (j + 1)) := by
      intro x x1 x2 l' b2 b0 b1
      rw [g1] at b0
      rw [b0, b1, b2]
      refine ⟨a1, by omega, x2, nofun, fun c hc => (out _ _ _ c hc).trans (a5 c hc), fun i hi => (far _ _ _ i (by omega) hi).trans (a6 i hi), fun _ => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have := back m₁ (l 0) (l 1) 0 (by omega) (Nat.zero_le _)
        rw [Nat.add_zero] at this
        rw [this]
        split
        · next h => rw [a4 h.symm]
        · exact a7 (by omega)
      · rw [back _ _ _ _ (by omega) (by omega)]
        split
        · omega
        · have := a8 j (by omega); omega
      · rw [back _ _ _ _ (by omega) (by omega), back _ _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
        split
        · have := a8 j (by omega); omega
        · exact a9 j (by omega)
    refine R.wp_seq (R.wp_store (R.wp_seq (R.wp_set (R.wp_seq (R.wp_set (R.wp_seq ?_))))))
    have rest : ∀ (l₁ : Loc) (y : Nat), l₁ 0 = (l 0 + 1) % 2 ^ 64 → l₁ 1 = l 1 → l₁ 2 = l 2 → l₁ 3 = y → y < 2 ^ 15 →
        wp P (fun _ => True) k (.set 1 (.add (var 1) (.add (var 3) (lit 1))) ;; .ite (.lt (var 2) (var 1)) (.set 1 (var 2)) .skip) (fun m' l => l 2 = rd m .cu 0 ∧ l 0 ≤ l 1 ∧ l 1 ≤ l 2 ∧ (l 0 = 0 → l 1 = 0) ∧ (∀ c, c ≠ .cu → m' c = m c) ∧ (∀ i < 16384, m' .cu i = m .cu i) ∧
          (0 < l 0 → rd m' .cu 16384 = 0) ∧ (∀ j < l 0, rd m' .cu (16384 + j) < l 1) ∧ ∀ j, j + 1 < l 0 → rd m' .cu (16384 + j) < rd m' .cu (16384 + (j + 1))) (wr m₁ .cu ((l 0 + 16384) % 2 ^ 64) (l 1)) l₁ := by
      intro l₁ y b0 b1 b2 b3 hy
      have hv : (l₁ 1 + (l₁ 3 + 1) % 2 ^ 64) % 2 ^ 64 = l 1 + (y + 1) := by rw [b1, b3]; omega
      refine R.wp_seq (R.wp_set (R.wp_ite (fun h => R.wp_set ?_) fun h => R.wp_skip ?_))
      · exact key (l 2) hc (Nat.le_refl _) _ b2 b0 b2
      · have h : ¬ l₁ 2 < (l₁ 1 + (l₁ 3 + 1) % 2 ^ 64) % 2 ^ 64 := h
        rw [hv, b2] at h
        exact key (l 1 + (y + 1)) (by omega) (by omega) _ b2 b0 hv
    have cap : ∀ m' l', l' 2 = l 2 → most.eval m' l' < 2 ^ 15 := fun m' l' h => by
      show (15 + l' 2 / 2 ^ 9 * 2 ^ 4 % 2 ^ 64) % 2 ^ 64 < _; omega
    exact R.wp_ite (fun h => R.wp_set (rest _ _ rfl rfl rfl rfl (cap _ _ rfl))) fun h => R.wp_skip (rest _ _ rfl rfl rfl rfl (Nat.lt_of_le_of_lt (Nat.not_lt.mp h) (cap _ _ rfl)))
  · intro m₁ l ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ hc
    have hc : ¬ l 1 < l 2 := hc
    refine R.wp_seq (R.wp_store (wp_need trivial fun h3 => ?_))
    have h3 : ¬ 118 < l 0 := h3
    have e1 : l 1 = rd m .cu 0 := by omega
    have p0 : 0 < l 0 := Nat.pos_of_ne_zero fun h => by have := a4 h; omega
    refine ⟨h0, fun c hc => (out _ _ _ c hc).trans (a5 c hc), fun i hi => (far m₁ (l 0) (l 1) i (by omega) hi).trans (a6 i hi), p0, by omega, by omega, ?_, fun j hj => ?_, ?_⟩
    · have := back m₁ (l 0) (l 1) 0 (by omega) (Nat.zero_le _)
      rw [Nat.add_zero] at this
      exact this.trans ((ite_eq_right (by omega)).trans (a7 p0))
    · refine Eq.mpr (congr (congrArg _ (back m₁ (l 0) (l 1) j (by omega) (by omega))) (back m₁ (l 0) (l 1) (j + 1) (by omega) (by omega))) ?_
      rw [ite_eq_right (by omega)]
      split
      · have := a8 j hj; omega
      · exact a9 j (by omega)
    · refine (back m₁ (l 0) (l 1) (l 0) (by omega) (Nat.le_refl _)).trans ?_
      rw [ite_eq_left rfl]; omega

theorem runs_ok {g : Nat} (hg : g ≤ GROUPS) (he : C.Ev P runs m (args [g]) (.go m' l')) : m' = m ∧ l' 0 = rd m .cu (16384 + g) :=
  of_wp (Q := fun m' l' => m' = m ∧ l' 0 = rd m .cu (16384 + g)) (fun _ => R.wp_set ⟨rfl, by
    have : GROUPS = 118 := rfl
    show rd m .cu ((g + 16384) % 2 ^ 64) = _; rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]⟩) he

theorem seek_ok {x : Exp} {v : Nat} (h1 : l 1 ≤ 256) (hx : ∀ m' l' : _, (∀ r, r ≠ 3 → l' r = l r) → m' = m → x.eval m' l' = v) :
    wp P (fun _ => True) n (seek x) (fun m' l' => m' = m ∧ (∀ r, r ≠ 3 → l' r = l r) ∧ (l' 3 < l 1 → rd m .tx (l' 3) = v)) m l := by
  refine R.wp_seq (R.wp_set ?_)
  refine R.wp_loop (fun m' l' => m' = m ∧ (∀ r, r ≠ 3 → l' r = l r) ∧ l' 3 ≤ l 1) ⟨rfl, fun r hr => ite_eq_right hr, Nat.zero_le _⟩ (fun _ _ m₁ l₁ ⟨a, b, c⟩ hc => ?_) fun m₁ l₁ ⟨a, b, c⟩ hc => ?_
  · obtain ⟨hc, -⟩ := hc
    have hc : l₁ 3 < l₁ 1 := hc
    rw [b 1 (by decide)] at hc
    refine R.wp_set ⟨a, fun r hr => (ite_eq_right hr).trans (b r hr), ?_⟩
    show (l₁ 3 + 1) % 2 ^ 64 ≤ _; omega
  · refine ⟨a, b, fun h => ?_⟩
    refine Classical.byContradiction fun hn => hc ⟨by show l₁ 3 < l₁ 1; rw [b 1 (by decide)]; exact h, fun he => hn ?_⟩
    have he : rd m₁ .tx (l₁ 3) = x.eval m₁ l₁ := he
    rw [hx m₁ l₁ b a, a] at he; exact he

/-- What the first three steps on `256 b + e` leave. -/
theorem split_ok {b N : Nat} {l' l'' : Loc} (hb : b ≤ N) (hN : N ≤ 126) (h : l 0 = b * 256 + N) (e2 : l' 2 = l 0 / 2 ^ 8) (e0 : l' 0 = l 0 &&& 255)
    (f2 : l'' 2 = l 0 / 2 ^ 8) (f0 : l'' 0 = l 0 &&& 255) (e4 : l' 4 = Exp.eval m l'' (.add (.sub (var 0) (var 2)) (lit 1))) : l' 0 = N ∧ l' 2 = b ∧ l' 4 = N - b + 1 := by
  have h0 : l 0 &&& 255 = N := (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (by omega)
  have h2 : l 0 / 2 ^ 8 = b := by omega
  simp only [Exp.eval, f0, f2, h0, h2] at e4
  exact ⟨e0.trans h0, e2.trans h2, by omega⟩

theorem cover_ok {b N k : Nat} (hb : b ≤ N) (hN : N ≤ 126) (he : C.Ev P cover m (args [b * 256 + N, k]) (.go m' l')) : (∀ c, c ≠ .tx → m' c = m c) ∧
    (l' 0 ≠ 0 → (∀ i, b ≤ i → i < N → ∃ j < k, rd m .tx j = i ∨ rd m .tx j = i + 128) ∧ (l' 0 = 1 ∨ l' 0 = N - b + 1 ∧ ∀ i, b ≤ i → i < N → ∃ j < k, rd m .tx j = i)) := by
  refine of_wp (Q := fun m' l' => (∀ c, c ≠ .tx → m' c = m c) ∧
    (l' 0 ≠ 0 → (∀ i, b ≤ i → i < N → ∃ j < k, rd m .tx j = i ∨ rd m .tx j = i + 128) ∧ (l' 0 = 1 ∨ l' 0 = N - b + 1 ∧ ∀ i, b ≤ i → i < N → ∃ j < k, rd m .tx j = i)))
    (fun n => R.wp_seq (wp_need trivial fun h0 => R.wp_seq ?_)) he
  have h0 : k < 257 := h0
  refine R.wp_mono (seek_ok (v := 254) (show k ≤ 256 by omega) fun _ _ _ _ => rfl) fun m₁ l₁ ⟨a, b', _⟩ => ?_
  subst a
  have b0 : l₁ 0 = b * 256 + N := b' 0 (by decide)
  have b1 : l₁ 1 = k := b' 1 (by decide)
  suffices tail : ∀ {l : Loc} {n : Nat}, l 1 = l₁ 1 → l 2 = l₁ 0 / 2 ^ 8 → l 0 = l₁ 0 &&& 255 → (∃ l', l' 0 = l₁ 0 &&& 255 ∧ l' 2 = l₁ 0 / 2 ^ 8 ∧ l 4 = Exp.eval m₁ l' (.add (.sub (var 0) (var 2)) (lit 1))) → wp P (fun _ => True) n
      (.loop (.lt (var 2) (var 0)) (seek (var 2) ;; .ite (.lt (var 3) (var 1)) .skip (seek (.add (var 2) (lit 128)) ;; need (.lt (var 3) (var 1)) ;; .set 4 (lit 1)) ;; inc 2) ;;
        .store .tx (lit tight) (lit 0) ;; .set 0 (var 4))
      (fun m' l' => (∀ c, c ≠ .tx → m' c = m₁ c) ∧ (l' 0 ≠ 0 → (∀ i, b ≤ i → i < N → ∃ j < k, rd m₁ .tx j = i ∨ rd m₁ .tx j = i + 128) ∧ (l' 0 = 1 ∨ l' 0 = N - b + 1 ∧ ∀ i, b ≤ i → i < N → ∃ j < k, rd m₁ .tx j = i))) m₁ l from
    R.wp_ite (fun _ => R.wp_set ⟨fun _ _ => rfl, fun h => absurd (show 0 = 0 from rfl) h⟩) fun _ => R.wp_seq (R.wp_set (R.wp_seq (R.wp_set (R.wp_seq (R.wp_set (tail rfl rfl rfl ⟨R.set (R.set l₁ 2 (l₁ 0 / 2 ^ 8)) 0 (l₁ 0 &&& 255), rfl, rfl, ite_eq_left rfl⟩))))))
  intro l₄ n p1 e2 e0 ⟨l', f0, f2, e4⟩
  obtain ⟨p0, p2, p4⟩ := split_ok hb hN b0 e2 e0 f2 f0 e4
  rw [b1] at p1
  refine R.wp_seq ?_
  refine R.wp_loop (fun m' l => m' = m₁ ∧ l 0 = N ∧ l 1 = k ∧ b ≤ l 2 ∧ l 2 ≤ N ∧ (∀ i, b ≤ i → i < l 2 → ∃ j < k, rd m₁ .tx j = i ∨ rd m₁ .tx j = i + 128) ∧ (l 4 = 1 ∨ l 4 = N - b + 1 ∧ ∀ i, b ≤ i → i < l 2 → ∃ j < k, rd m₁ .tx j = i))
    ⟨rfl, p0, p1, Nat.le_of_eq p2.symm, Nat.le_trans (Nat.le_of_eq p2) hb, fun i h1 h2 => absurd h1 (by omega), .inr ⟨p4, fun i h1 h2 => absurd h1 (by omega)⟩⟩ (fun _ _ m₂ l₂ ⟨c1, c2, c3, c4', c4, c5, c6⟩ hc => ?_)
    fun m₂ l₂ ⟨c1, c2, c3, c4', c4, c5, c6⟩ hc => R.wp_seq (R.wp_store (R.wp_set ⟨fun _ hc => (funext fun _ => ite_eq_right fun h => hc h.1).trans (congrFun c1 _), fun _ => ?_⟩))
  · subst c1
    have hc : l₂ 2 < l₂ 0 := hc
    have next : ∀ {l : Nat}, l = (l₂ 2 + 1) % 2 ^ 64 → ∀ {A : Nat → Prop}, (∀ i, b ≤ i → i < l₂ 2 → A i) → A (l₂ 2) → ∀ i, b ≤ i → i < l → A i := fun e _ h1 h2 i hb hi => by
      by_cases hi' : i < l₂ 2
      · exact h1 i hb hi'
      · obtain rfl : i = l₂ 2 := by omega
        exact h2
    refine R.wp_seq (R.wp_mono (seek_ok (v := l₂ 2) (show l₂ 1 ≤ 256 by omega) fun m' l' h _ => h 2 (by decide)) fun m₃ l₃ ⟨d1, d2, d3⟩ => ?_)
    subst d1
    have e0 := d2 0 (by decide); have e1 := d2 1 (by decide); have e2 := d2 2 (by decide); have e4 := d2 4 (by decide)
    refine R.wp_seq (R.wp_ite (fun h => R.wp_skip (R.wp_set ?_)) fun _ => R.wp_seq ?_)
    · have h : l₃ 3 < l₃ 1 := h
      rw [e1] at h
      have e : (l₃ 2 + 1) % 2 ^ 64 = (l₂ 2 + 1) % 2 ^ 64 := by rw [e2]
      refine ⟨rfl, e0.trans c2, e1.trans c3, by show b ≤ (l₃ 2 + 1) % 2 ^ 64; omega, by show (l₃ 2 + 1) % 2 ^ 64 ≤ _; omega, next e c5 ⟨_, c3 ▸ h, .inl (d3 h)⟩, ?_⟩
      exact c6.imp (fun h => e4.trans h) fun ⟨h1, h2⟩ => ⟨e4.trans h1, next e h2 ⟨_, c3 ▸ h, d3 h⟩⟩
    · refine R.wp_mono (seek_ok (v := l₂ 2 + 128) (show l₃ 1 ≤ 256 by omega) fun m' l' h _ => by show (l' 2 + 128) % 2 ^ 64 = _; rw [h 2 (by decide)]; omega) fun m₄ l₄ ⟨f1, f2, f3⟩ => ?_
      subst f1
      refine R.wp_seq (wp_need trivial fun h => R.wp_set (R.wp_set ?_))
      have h : l₄ 3 < l₄ 1 := h
      have g0 := f2 0 (by decide); have g1 := f2 1 (by decide); have g2 := f2 2 (by decide)
      rw [g1] at h
      have e : (l₄ 2 + 1) % 2 ^ 64 = (l₂ 2 + 1) % 2 ^ 64 := by rw [g2, e2]
      exact ⟨rfl, g0.trans (e0.trans c2), g1.trans (e1.trans c3), by show b ≤ (l₄ 2 + 1) % 2 ^ 64; omega, by show (l₄ 2 + 1) % 2 ^ 64 ≤ _; omega, next e c5 ⟨_, by omega, .inr (f3 h)⟩, .inl rfl⟩
  · have hc : ¬ l₂ 2 < l₂ 0 := hc
    obtain rfl : l₂ 2 = N := by omega
    exact ⟨c5, c6⟩

end Soulgem.Glue
