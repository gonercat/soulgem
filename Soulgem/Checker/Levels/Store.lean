module

public import Soulgem.Checker.Levels.Level
public import Soulgem.Checker.Levels.Prog

@[expose] public section

namespace Soulgem.R.Levels

def kd (w : Nat) : Nat := w / 2 ^ 62
def fa (w : Nat) : Nat := w / 2 ^ 31 % 2 ^ 31
def fb (w : Nat) : Nat := w % 2 ^ 31

def mkNode (k a : Nat) (l r : Lv) : Lv :=
  if k = 0 then .succ l else if k = 1 then .param a else if k = 2 then .max l r else .imax l r

def tr (w : Nat → Nat) (c : Nat) : Lv :=
  if c = 0 then .zero else
    mkNode (kd (w c)) (fa (w c)) (if fa (w c) < c then tr w (fa (w c)) else .zero)
      (if fb (w c) < c then tr w (fb (w c)) else .zero)
termination_by c

theorem tr_zero (w : Nat → Nat) : tr w 0 = .zero := by rw [tr]; rfl

theorem tr_eq (w : Nat → Nat) {c : Nat} (h : c ≠ 0) : tr w c =
    mkNode (kd (w c)) (fa (w c)) (if fa (w c) < c then tr w (fa (w c)) else .zero)
      (if fb (w c) < c then tr w (fb (w c)) else .zero) := by rw [tr, ite_eq_right h]

theorem tr_congr {w w' : Nat → Nat} {c : Nat} (h : ∀ i ≤ c, w i = w' i) : tr w c = tr w' c := by
  induction c using Nat.strongRecOn with
  | _ c ih =>
    by_cases h0 : c = 0
    · rw [h0, tr_zero, tr_zero]
    rw [tr_eq w h0, tr_eq w' h0, h c (Nat.le_refl _)]
    by_cases h1 : fa (w' c) < c <;> by_cases h2 : fb (w' c) < c <;> simp only [h1, h2, ite_true, ite_false]
    · rw [ih _ h1 fun i hi => h i (by omega), ih _ h2 fun i hi => h i (by omega)]
    · rw [ih _ h1 fun i hi => h i (by omega)]
    · rw [ih _ h2 fun i hi => h i (by omega)]

theorem tr_depth (w : Nat → Nat) (c : Nat) : (tr w c).depth ≤ c := by
  induction c using Nat.strongRecOn with
  | _ c ih =>
    rw [tr]
    split
    · exact Nat.zero_le _
    · have h1 : (if fa (w c) < c then tr w (fa (w c)) else .zero).depth ≤ c - 1 := by
        split
        · next h => exact Nat.le_trans (ih _ h) (by omega)
        · exact Nat.zero_le _
      have h2 : (if fb (w c) < c then tr w (fb (w c)) else .zero).depth ≤ c - 1 := by
        split
        · next h => exact Nat.le_trans (ih _ h) (by omega)
        · exact Nat.zero_le _
      revert h1 h2
      generalize (if fa (w c) < c then tr w (fa (w c)) else .zero) = x
      generalize (if fb (w c) < c then tr w (fb (w c)) else .zero) = y
      intro h1 h2
      unfold mkNode
      repeat' split
      all_goals simp only [Lv.depth, Nat.max_def]
      all_goals first | omega | (split <;> omega)

theorem val_le {ν : Nat → Nat} {N : Nat} (h : ∀ i, ν i ≤ N) : ∀ l : Lv, l.val ν ≤ N + l.depth
  | .zero => Nat.zero_le _
  | .param i => Nat.le_trans (h i) (Nat.le_add_right _ _)
  | .succ a => Nat.succ_le_succ (val_le h a)
  | .max a b | .imax a b => by
    have := val_le h a; have := val_le h b
    simp only [Lv.val, Lv.depth, Nat.max_def]; grind

section
variable (m : Mem)

abbrev lw : Nat → Nat := rd m .ln
abbrev lev (c : Nat) : Lv := tr (rd m .ln) c

structure Good (c : Nat) : Prop where
  kids : c ≠ 0 → (kd (lw m c) ≠ 1 → fa (lw m c) < c) ∧ (2 ≤ kd (lw m c) → fb (lw m c) < c) ∧
    (kd (lw m c) = 1 → fa (lw m c) + 1 < maxParam)
  all : ∀ i, (lev m c).Occ i → (rd m .la c).testBit (i % 64) = true
  none : c = 0 → rd m .la c = 0
  floor : rd m .lh c = (lev m c).val fun _ => 0

abbrev count : Nat := rd m .gl 32

def Memo (w r : Nat) : Prop := r < count m ∧ (kd w ≠ 1 → fa w < count m) ∧ (2 ≤ kd w → fb w < count m) ∧
  ∀ ν, (lev m r).val ν = (mkNode (kd w) (fa w) (lev m (fa w)) (lev m (fb w))).val ν

structure LInv : Prop where
  pos : 0 < count m ∧ count m ≤ 2 ^ 15
  good : ∀ c < count m, Good m c
  slot : ∀ i, rd m .lo i < count m
  memo : ∀ i, rd m .lm i ≠ 0 → Memo m (rd m .lm i) (rd m .ov i)

def _root_.Soulgem.R.Col.isLev : Col → Bool
  | .ln | .la | .lh | .lp | .lq | .lc | .lo | .lm | .ov | .lz => true
  | _ => false

structure LStep (m m' : Mem) : Prop where
  inv : LInv m'
  count : count m ≤ count m'
  lev : ∀ c < Levels.count m, lev m' c = lev m c
  other : ∀ c i, c.isLev = false → (c = .gl → i % 2 ^ 32 ≠ 32) → rd m' c i = rd m c i

end

theorem LStep.refl {m : Mem} (h : LInv m) : LStep m m := ⟨h, Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem LStep.trans {m₁ m₂ m₃ : Mem} (h : LStep m₁ m₂) (h' : LStep m₂ m₃) : LStep m₁ m₃ :=
  ⟨h'.inv, Nat.le_trans h.count h'.count,
    fun c hc => (h'.lev c (Nat.lt_of_lt_of_le hc h.count)).trans (h.lev c hc),
    fun c i h1 h2 => (h'.other c i h1 h2).trans (h.other c i h1 h2)⟩

theorem lev_node {m : Mem} {c : Nat} (h : Good m c) (h0 : c ≠ 0) :
    lev m c = mkNode (kd (lw m c)) (fa (lw m c)) (lev m (fa (lw m c))) (lev m (fb (lw m c))) := by
  obtain ⟨h1, h2, -⟩ := h.kids h0
  rw [lev, tr_eq _ h0]
  unfold mkNode
  by_cases k1 : kd (lw m c) = 1
  · simp [k1]
  · rw [ite_eq_left (h1 k1)]
    by_cases k2 : 2 ≤ kd (lw m c)
    · rw [ite_eq_left (h2 k2)]
    · have : kd (lw m c) = 0 := by omega
      simp [this]

theorem Memo.of_step {m m' : Mem} {w r : Nat} (h : Memo m w r) (hc : count m ≤ count m')
    (hl : ∀ c < count m, lev m' c = lev m c) : Memo m' w r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, fun k => Nat.lt_of_lt_of_le (h2 k) hc, fun k => Nat.lt_of_lt_of_le (h3 k) hc, fun ν => ?_⟩
  rw [hl r h1, h4 ν]
  unfold mkNode
  by_cases k1 : kd w = 1
  · simp [k1]
  · rw [hl _ (h2 k1)]
    by_cases k2 : 2 ≤ kd w
    · rw [hl _ (h3 k2)]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]

def Runs (n : Nat) (f : Fn) (as : List Nat) (m : Mem) (Q : Mem → Nat → Prop) : Prop :=
  wp prog (fun _ => True) n (prog f) (fun m l => Q m (l 0)) m (args as)

variable {n : Nat} {m : Mem} {l : Loc} {Q : Mem → Loc → Prop}

theorem call_of {x : Nat} {f : Fn} {as : List Exp} {S : Mem → Nat → Prop}
    (h : ∀ k < n, Runs k f (as.map (·.eval m l)) m S) (hQ : ∀ m' r, S m' r → Q m' (set l x r)) :
    wp prog (fun _ => True) n (.call x f as) Q m l :=
  wp_call fun k hk => wp_mono (h k hk) fun m' _ h' => hQ m' _ h'

theorem wp_stow {c : Col} {k x : Nat} {e : Exp} (h : ∀ i, Q (wr (wr m .lz i 1) c (l x) (e.eval (wr m .lz i 1) l)) l) :
    wp prog (fun _ => True) n (stow c k x e) Q m l :=
  wp_seq (wp_need fun _ => wp_seq (wp_store (wp_store (h _))))

macro "locals" : tactic => `(tactic| evloc [Nat.one_ne_zero, Nat.zero_ne_one, fnE, argE, kindE, orE, withE, L, C] at *)

end Soulgem.R.Levels
