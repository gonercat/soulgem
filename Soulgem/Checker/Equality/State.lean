module

public import Soulgem.Checker.Equality.Prog
public import Soulgem.Checker.Equality.Ext
public import Soulgem.Checker.Evaluate.Spec

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table}

def eqCols : List Col := [.eq, .gp, .ga]

section
variable (m : Mem) (G : Ghost)

def Row (B : Blocks Φ) (a b : Nat) : Prop := Is m a ∧ Is m b ∧ EqV m G B a b

def Cell (B : Blocks Φ) (w : Nat) : Prop := w = 0 ∨ Row m G B (w / 2 ^ 32) (w % 2 ^ 32)

def Pair (w : Nat) : Prop := Is m (w / 2 ^ 32) ∧ Is m (w % 2 ^ 32)

/-- Goal `k` starts at cell `ga k`: its two sides, then the pairs that make them equal. -/
structure GoalOk (B : Blocks Φ) (k : Nat) : Prop where
  lt : rd m .ga k < rd m .ga (k + 1)
  pairs : ∀ j, rd m .ga k ≤ j → j < rd m .ga (k + 1) → Pair m (rd m .gp j)
  row : (∀ j, rd m .ga k < j → j < rd m .ga (k + 1) → EqV m G B (rd m .gp j / 2 ^ 32) (rd m .gp j % 2 ^ 32)) →
    EqV m G B (rd m .gp (rd m .ga k) / 2 ^ 32) (rd m .gp (rd m .ga k) % 2 ^ 32)

structure Live (B : Blocks Φ) : Prop where
  size : 0 < rd m .gl 65 ∧ rd m .gl 65 ≤ 2 ^ 30
  rows : ∀ i < rd m .gl 65, Cell m G B (rd m .eq (rd m .gl 65 + i))
  goals : rd m .gl 67 ≤ 2 ^ 30 ∧ ∀ k < rd m .gl 67, GoalOk m G B k

/-- The tables are valid only in the epoch in which they were begun. -/
structure EqOk (B : Blocks Φ) : Prop where
  old : rd m .gl 64 ≤ ser m
  live : rd m .gl 64 = epoch m → Live m G B

end

variable {B : Blocks Φ} {m m' m'' : Mem} {G G' : Ghost} {W : Named B} {a b v : Nat} {t : Tree}

theorem Is.inner (V : Vals m G) (h : Is m v) (k : kind m v = 11) : Is m (rd m .va v) := by
  cases (V v h).shape <;> first | assumption | omega

theorem Den.fwd {x : Expr W.ζ W.ℓ W.n} (K : Grow m G m' G') (V : Vals m G) (iv : Is m v) (h : Den m G W v x) :
    Den m' G' W v x := h.imp (fun ⟨t, f, h⟩ => ⟨t, f.fwd K V iv, h⟩) fun ⟨k, s, s', h1, h2⟩ =>
  ⟨(K.kind iv).trans k, s, s', by rw [K.va iv]; exact h1.fwd K V (iv.inner V k), h2⟩

theorem Den.back {x : Expr W.ζ W.ℓ W.n} (K : Grow m G m' G') (V : Vals m G) (iv : Is m v) (h : Den m' G' W v x) :
    Den m G W v x := h.imp (fun ⟨t, f, h⟩ => ⟨t, f.back K V iv, h⟩) fun ⟨k, s, s', h1, h2⟩ => by
  rw [K.kind iv] at k; rw [K.va iv] at h1; exact ⟨k, s, s', h1.back K V (iv.inner V k), h2⟩

theorem EqV.fwd (K : Grow m G m' G') (V : Vals m G) (ia : Is m a) (ib : Is m b) (h : EqV m G B a b) :
    EqV m' G' B a b := fun W x y A C h1 h2 => h W x y A C (h1.back K V ia) (h2.back K V ib)

theorem EqV.back (K : Grow m G m' G') (V : Vals m G) (ia : Is m a) (ib : Is m b) (h : EqV m' G' B a b) :
    EqV m G B a b := fun W x y A C h1 h2 => h W x y A C (h1.fwd K V ia) (h2.fwd K V ib)

theorem Row.fwd (K : Grow m G m' G') (V : Vals m G) (h : Row m G B a b) : Row m' G' B a b :=
  ⟨K.is h.1, K.is h.2.1, h.2.2.fwd K V h.1 h.2.1⟩

theorem Cell.fwd {w : Nat} (K : Grow m G m' G') (V : Vals m G) (h : Cell m G B w) : Cell m' G' B w := h.imp id (·.fwd K V)

def Tables (m m' : Mem) : Prop := (∀ c ∈ eqCols, ∀ i, rd m' c i = rd m c i) ∧
  ∀ i, 64 ≤ i → i < 70 → rd m' .gl i = rd m .gl i

theorem GoalOk.fwd {k : Nat} (K : Grow m G m' G') (V : Vals m G) (e1 : ∀ i, k ≤ i → i ≤ k + 1 → rd m' .ga i = rd m .ga i)
    (e2 : ∀ j, rd m .ga k ≤ j → j < rd m .ga (k + 1) → rd m' .gp j = rd m .gp j) (h : GoalOk m G B k) : GoalOk m' G' B k := by
  have a0 := e1 k (Nat.le_refl _) (Nat.le_succ _)
  have a1 := e1 (k + 1) (Nat.le_succ _) (Nat.le_refl _)
  refine ⟨by rw [a0, a1]; exact h.lt, fun j h1 h2 => ?_, fun h1 => ?_⟩
  · rw [a0] at h1; rw [a1] at h2; rw [e2 j h1 h2]
    exact ⟨K.is (h.pairs j h1 h2).1, K.is (h.pairs j h1 h2).2⟩
  · have p := h.pairs _ (Nat.le_refl _) h.lt
    rw [a0, e2 _ (Nat.le_refl _) h.lt]
    refine (h.row fun j h2 h3 => ?_).fwd K V p.1 p.2
    have q := h.pairs j (Nat.le_of_lt h2) h3
    have := h1 j (a0 ▸ h2) (a1 ▸ h3)
    rw [e2 j (Nat.le_of_lt h2) h3] at this; exact this.back K V q.1 q.2

theorem Live.fwd (K : Grow m G m' G') (V : Vals m G) (e : Tables m m') (h : Live m G B) : Live m' G' B := by
  have g5 := e.2 65 (by decide) (by decide)
  have g7 := e.2 67 (by decide) (by decide)
  refine ⟨g5 ▸ h.size, fun i hi => ?_, g7 ▸ h.goals.1, fun k hk => ?_⟩
  · rw [g5] at hi ⊢; rw [e.1 .eq (by decide)]; exact (h.rows i hi).fwd K V
  · exact (h.goals.2 k (g7 ▸ hk)).fwd K V (fun _ _ _ => e.1 _ (by decide) _) fun _ _ _ => e.1 _ (by decide) _

@[reducible] def eqTabs (B : Blocks Φ) : Tabs B where
  holds m G := EqOk m G B
  keep h _ K e _ q l h' := by
    have t : Tables _ _ := ⟨fun c hc => q.1 c (by revert c; decide), fun i h1 h2 => q.2.1 i (by omega) (by omega)⟩
    have g := t.2 64 (by decide) (by decide)
    exact ⟨by rw [g]; exact Nat.le_trans h'.old l.1, fun h1 => (h'.live (by rw [← g, h1, e])).fwd K h.vals t⟩
  drop h _ D h' := by
    have g := D.gl 64 (by decide) (by decide) (by decide)
    refine ⟨by rw [g]; exact Nat.le_trans h'.old (Nat.le_of_lt D.next), fun h1 => ?_⟩
    have := h'.old; have := D.next; have := D.start; omega

class Host (B : Blocks Φ) [Tabs B] : Prop where
  rows : ∀ {m G}, Tabs.holds B m G → EqOk m G B
  put : ∀ {m m' G}, Core m G B → Tabs.holds B m G → (∀ c, c ∉ .gl :: eqCols → ∀ i, rd m' c i = rd m c i) →
    (∀ i < 2 ^ 32, i < 64 ∨ 70 ≤ i → rd m' .gl i = rd m .gl i) → EqOk m' G B → Tabs.holds B m' G
  dom : ∀ {m G t q A b}, Tabs.holds B m G → G.term t = some (binder q A b) → G.term (fnOf (rd m .nd t)) = some A
  zero : ∀ {m G b t}, Tabs.holds B m G → G.leaf 1 0 b = some t → t = .sort .zero

variable [Tabs B] [Host B]

def Wrote (m m' : Mem) : Prop := (∀ c, c ∉ .gl :: eqCols → ∀ i, rd m' c i = rd m c i) ∧
  ∀ i < 2 ^ 32, i < 64 ∨ 70 ≤ i → rd m' .gl i = rd m .gl i

theorem Wrote.refl (m : Mem) : Wrote m m := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Wrote.trans (h : Wrote m m') (h' : Wrote m' m'') : Wrote m m'' :=
  ⟨fun c hc i => (h'.1 c hc i).trans (h.1 c hc i), fun i h1 h2 => (h'.2 i h1 h2).trans (h.2 i h1 h2)⟩

theorem Wrote.wr {c : Col} {i x : Nat} (h : Wrote m m') (hc : c ∈ eqCols ∨ c = .gl ∧ 64 ≤ i ∧ i < 70) :
    Wrote m (wr m' c i x) := by
  refine h.trans ⟨fun c' hc' j => rd_wr_col ?_ m' i x j, fun j h1 h2 => ?_⟩
  · rintro rfl
    rcases hc with h | ⟨rfl, -⟩
    · exact hc' (.tail _ h)
    · exact hc' (.head _)
  · rcases hc with h | ⟨rfl, h3, h4⟩
    · exact rd_wr_col (by rintro rfl; revert h; decide) m' i x j
    · exact rd_wr_ne m' .gl x (by omega)

theorem Wrote.seen (h : Wrote m m') : ∀ c ∈ .cx :: .st :: R.seen, ∀ i, rd m' c i = rd m c i := fun c hc => h.1 c (by revert c; decide)

theorem Wrote.gl (h : Wrote m m') : ∀ i < 8, rd m' .gl i = rd m .gl i := fun i hi => h.2 i (by omega) (by omega)

theorem Wrote.grow (h : Wrote m m') : Grow m G m' G :=
  .of_seen (fun c hc => h.seen c (.tail _ (.tail _ hc))) fun i hi => h.gl i (by omega)

theorem Wrote.epoch (h : Wrote m m') : R.epoch m' = R.epoch m := h.2 4 (by decide) (by decide)
theorem Wrote.ser (h : Wrote m m') : R.ser m' = R.ser m := h.2 2 (by decide) (by decide)
theorem Wrote.vsp (h : Wrote m m') : R.vsp m' = R.vsp m := h.2 3 (by decide) (by decide)

theorem Inv.wrote (h : Inv m G B) (w : Wrote m m') (hE : EqOk m' G B) : Inv m' G B :=
  (h.of_seen w.seen w.gl (Host.put h.toCore h.tabs w.1 w.2 hE) 0).inv

end Soulgem.R
