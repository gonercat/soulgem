module

public import Soulgem.Checker.Read.Nodes

/-! Locals 43 and 44 hold the masks of the parts, and 43 then that of the term. -/

@[expose] public section

namespace Soulgem.Reader

open R

def narrow (e : Exp) : Cnd := .eq (.low 1 (.shr 30 e)) (c 0)
def wordE (b r q : Exp) : Exp := .add (.shl 31 b) (.add (c (2 ^ 30)) (.add (.shl 16 r) q))
def downE (e : Exp) : Exp := .or (.shr 1 (.low 30 e)) (.shl 30 (.shr 30 e))

def rangeOf (d s : Nat) : Stmt :=
  .ite (narrow (x s)) (.set d (c 0) ;; .loop (.lt (c 0) (.shrv (.low 30 (x s)) (x d))) (.set d (.add (x d) (c 1))))
    (.set d (.low 14 (.shr 16 (x s))))

def join : Stmt :=
  .set 45 (.or (x 43) (x 44)) ;;
  .ite (narrow (x 45)) (.set 43 (x 45)) (.ite (.eq (x 43) (x 44)) .skip
    (rangeOf 46 43 ;; rangeOf 47 44 ;; .ite (.lt (x 46) (x 47)) (.set 46 (x 47)) .skip ;;
      .set 43 (wordE (.shr 31 (x 45)) (x 46) (.low 16 (x 45)))))

def shift : Stmt :=
  .ite (narrow (x 44)) (.set 44 (downE (x 44)))
    (.set 45 (.low 14 (.shr 16 (x 44))) ;; .ite (.lt (x 45) (c 2)) (.set 44 (.shl 31 (.shr 31 (x 44))))
      (.set 45 (.sub (x 45) (c 1)) ;; .set 46 (.or (.shr 1 (.low 16 (x 44))) (c (2 ^ 15))) ;;
        .ite (.lt (x 45) (c 16)) (.set 46 (.and (x 46) (.sub (.shlv (c 1) (x 45)) (c 1)))) .skip ;;
        .set 44 (wordE (.shr 31 (x 44)) (x 45) (x 46))))

def under : Stmt :=
  .ite (narrow (.or (x 43) (x 44))) (.set 43 (.or (x 43) (downE (x 44)))) (shift ;; join)

variable {Pr : Fn → Stmt} {k : Nat} {m : Mem} {l : Loc} {P P' : Nat → Prop} {A A' : Prop} {Q : Mem → Loc → Prop}

abbrev MaskOnly (l l' : Loc) : Prop := ∀ y, y < 43 ∨ 47 < y → l' y = l y

theorem narrow_iff {e : Exp} : (narrow e).holds m l ↔ (e.eval m l).testBit 30 = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; simp only [narrow, c, Cnd.holds, Exp.eval]; omega

theorem wordE_eval {b r q : Exp} (hb : b.eval m l < 2) (hr : r.eval m l < 2 ^ 14) (hq : q.eval m l < 2 ^ 16) :
    (wordE b r q).eval m l = wideMask (b.eval m l) (r.eval m l) (q.eval m l) := by
  simp only [wordE, c, Exp.eval, wideMask]; omega

theorem downE_eval {e : Exp} (h : e.eval m l < 2 ^ 32) : (downE e).eval m l = down (e.eval m l) := by
  simp only [downE, Exp.eval, down]; rw [Nat.mod_eq_of_lt (a := _ / 2 ^ 30 * 2 ^ 30) (by omega)]

theorem rangeOf_ok {d s : Nat} (hd : d ≠ s) (h : Q m (set l d (range (l s)))) : Ends Pr k (rangeOf d s) Q m l := by
  refine wp_ite (fun g => wp_seq (wp_set (wp_loop (fun m' l' => m' = m ∧ ∃ v ≤ (l s % 2 ^ 30).size, l' = set l d v)
    ⟨rfl, 0, Nat.zero_le _, rfl⟩ ?_ ?_))) fun g => wp_set ?_ <;> rw [narrow_iff] at g
  · rintro k _ m' l' ⟨rfl, v, hv, rfl⟩ hc
    have z : (l s % 2 ^ 30).size ≤ 30 := Nat.size_le.mpr (by omega)
    have hc : 0 < set l d v s % 2 ^ 30 / 2 ^ (set l d v d % 64) := hc
    rw [set_same, set_ne (Ne.symm hd), Nat.mod_eq_of_lt (a := v) (by omega)] at hc
    refine wp_set ⟨rfl, v + 1, Nat.lt_size.mpr ?_, ?_⟩
    · exact (Nat.div_pos_iff.mp hc).2
    · simp only [Exp.eval, x, c, set_same]; rw [Nat.mod_eq_of_lt (by omega)]
      funext y; simp only [R.set]; split <;> rfl
  · rintro m' l' ⟨rfl, v, hv, rfl⟩ hc
    have z : (l s % 2 ^ 30).size ≤ 30 := Nat.size_le.mpr (by omega)
    have hc : ¬ 0 < set l d v s % 2 ^ 30 / 2 ^ (set l d v d % 64) := hc
    rw [set_same, set_ne (Ne.symm hd), Nat.mod_eq_of_lt (a := v) (by omega)] at hc
    have : (l s % 2 ^ 30).size ≤ v := Nat.size_le.mpr ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos v)).mp (Nat.eq_zero_of_not_pos hc))
    rw [range, show (l s).testBit 30 = false from g] at h
    rw [Nat.le_antisymm hv this]; exact h
  · rw [range, show (l s).testBit 30 = true from ((Bool.eq_false_or_eq_true _).resolve_right g)] at h; exact h

theorem join_ok (hx : Vars (l 43) P A) (hy : Vars (l 44) P' A')
    (h : ∀ l', Vars (l' 43) (fun i => P i ∨ P' i) (A ∧ A') → MaskOnly l l' → Q m l') : Ends Pr k join Q m l := by
  refine wp_seq (wp_set (wp_ite (fun g => wp_set (h _ ?_ fun y hy => ?_)) fun g =>
    wp_ite (fun e => wp_skip (h _ ?_ fun y hy => ?_)) fun _ => wp_seq (rangeOf_ok (by decide) (wp_seq (rangeOf_ok (by decide) (wp_seq ?_))))))
  · rw [narrow_iff] at g; exact hx.or hy g
  · rw [set_ne (by omega), set_ne (by omega)]
  · have e : l 43 = l 44 := e
    exact hx.same (e ▸ hy)
  · rw [set_ne (by omega)]
  have lt := Nat.or_lt_two_pow hx.lt hy.lt
  have fin : ∀ r l1, range (l 43) ≤ r → range (l 44) ≤ r → r < 2 ^ 14 → l1 45 = (l 43 ||| l 44) → l1 46 = r → MaskOnly l l1 →
      Ends Pr k (.set 43 (wordE (.shr 31 (x 45)) (x 46) (.low 16 (x 45)))) Q m l1 := by
    intro r l1 h1 h2 h3 h4 h5 o
    refine wp_set (h _ ?_ fun y hy => (set_ne (by omega)).trans (o y hy))
    rw [set_same, wordE_eval (by simp only [Exp.eval, x, h4]; omega) (by simp only [Exp.eval, x, h5]; omega)
      (by simp only [Exp.eval, x, h4]; omega)]
    simp only [Exp.eval, x, h4, h5]
    exact hx.wideOr hy h1 h2 h3
  have r1 : range (l 43) < 2 ^ 14 := range_lt
  have r2 : range (l 44) < 2 ^ 14 := range_lt
  refine wp_ite (fun g => wp_set (fin (range (l 44)) _ ?_ (Nat.le_refl _) r2 ?_ ?_ fun y hy => ?_))
    fun g => wp_skip (fin (range (l 43)) _ (Nat.le_refl _) ?_ r1 ?_ ?_ fun y hy => ?_)
  all_goals first
    | (simp only [Cnd.holds, Exp.eval, x, R.set, Nat.reduceEqDiff, ite_true, ite_false] at g; omega)
    | (simp only [Exp.eval, x, R.set, Nat.reduceEqDiff, ite_true, ite_false]; done)
    | (simp only [R.set]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
    | (simp only [R.set]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])

theorem shift_ok (hy : Vars (l 44) P A) (h : ∀ l', Vars (l' 44) (fun i => P (i + 1)) A → (∀ y, y < 44 ∨ 47 < y → l' y = l y) → Q m l') :
    Ends Pr k shift Q m l := by
  have lt := hy.lt
  refine wp_ite (fun g => wp_set (h _ ?_ fun y hy => set_ne (by omega))) fun g => wp_seq (wp_set (wp_ite (fun g1 => wp_set (h _ ?_ fun y hy => ?_))
    fun g1 => wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))
  · rw [narrow_iff] at g; rw [set_same, downE_eval (e := x 44) lt]; exact hy.down g
  all_goals
    rw [narrow_iff] at g
    have g : (l 44).testBit 30 = true := by simpa [x, Exp.eval] using g
    simp only [Cnd.holds, Exp.eval, x, c, R.set, Nat.reduceEqDiff, ite_true, ite_false] at g1
  · rw [set_same]; simp only [Exp.eval, x, R.set, Nat.reduceEqDiff, ite_false]
    rw [Nat.mod_eq_of_lt (by omega)]; exact hy.none g g1
  · rw [set_ne (by omega), set_ne (by omega)]
  obtain ⟨r, hr⟩ : ∃ r, l 44 / 2 ^ 16 % 2 ^ 14 = r + 1 := ⟨l 44 / 2 ^ 16 % 2 ^ 14 - 1, by omega⟩
  have qb : (l 44 % 2 ^ 16 / 2 ^ 1 ||| 2 ^ 15) < 2 ^ 16 := Nat.or_lt_two_pow (by omega) (by decide)
  have fin : ∀ q l1, q < 2 ^ 16 → (∀ i < 16, i < r → (l 44 % 2 ^ 16 / 2 ^ 1 ||| 2 ^ 15).testBit i → q.testBit i) →
      l1 44 = l 44 → l1 45 = r → l1 46 = q → (∀ y, y < 44 ∨ 47 < y → l1 y = l y) →
      Ends Pr k (.set 44 (wordE (.shr 31 (x 44)) (x 45) (x 46))) Q m l1 := by
    intro q l1 h1 h2 h3 h4 h5 o
    refine wp_set (h _ ?_ fun y hy => (set_ne (by omega)).trans (o y hy))
    rw [set_same, wordE_eval (by simp only [Exp.eval, x, h3]; omega) (by simp only [Exp.eval, x, h4]; omega)
      (by simp only [Exp.eval, x, h5]; omega)]
    simp only [Exp.eval, x, h3, h4, h5]
    exact hy.wideDown g hr h1 h2
  generalize hl1 : R.set _ 46 _ = l1
  have a45 : l1 45 = r := by subst hl1; simp only [Exp.eval, x, c, R.set, Nat.reduceEqDiff, ite_true, ite_false]; omega
  have a46 : l1 46 = (l 44 % 2 ^ 16 / 2 ^ 1 ||| 2 ^ 15) := by
    subst hl1; rw [set_same]; simp only [Exp.eval, x, c, set_ne (show 44 ≠ 45 by decide)]
  have o : ∀ y, y < 45 ∨ 47 < y → l1 y = l y := fun y hy => by
    subst hl1; rw [set_ne (by omega), set_ne (by omega), set_ne (by omega)]
  refine wp_ite (fun g2 => wp_set ?_) fun g2 => wp_skip ?_
  · have g2 : l1 45 < 16 := g2
    have e : (Exp.and (x 46) (.sub (.shlv (c 1) (x 45)) (c 1))).eval m l1 = ((l 44 % 2 ^ 16 / 2 ^ 1 ||| 2 ^ 15) &&& (2 ^ r - 1)) := by
      have p := Nat.pow_lt_pow_right (a := 2) (by decide) (show r < 16 by omega)
      have p' := Nat.two_pow_pos r
      simp only [Exp.eval, x, c, a45, a46]
      rw [Nat.mod_eq_of_lt (a := r) (by omega), Nat.one_mul, Nat.mod_eq_of_lt (a := 2 ^ r) (by omega)]
      rw [show (2 ^ r + 2 ^ 64 - 1) % 2 ^ 64 = 2 ^ r - 1 by omega]
    rw [e]
    refine fin _ _ (Nat.lt_of_le_of_lt Nat.and_le_left qb) (fun i h16 hi hb => ?_) ((set_ne (by decide)).trans (o 44 (by decide)))
      ((set_ne (by decide)).trans a45) set_same fun y hy => (set_ne (by omega)).trans (o y (by omega))
    rw [Nat.testBit_and, hb, Nat.testBit_two_pow_sub_one, decide_eq_true hi]; rfl
  · exact fin _ _ qb (fun _ _ _ h => h) (o 44 (by decide)) a45 a46 fun y hy => o y (by omega)

theorem under_ok (hx : Vars (l 43) P A) (hy : Vars (l 44) P' A')
    (h : ∀ l', Vars (l' 43) (fun i => P i ∨ P' (i + 1)) (A ∧ A') → MaskOnly l l' → Q m l') : Ends Pr k under Q m l := by
  refine wp_ite (fun g => wp_set (h _ ?_ fun y hy => set_ne (by omega))) fun _ => wp_seq (shift_ok hy fun l1 h1 o1 => ?_)
  · rw [narrow_iff] at g
    have g : (l 43 ||| l 44).testBit 30 = false := g
    have g' := g
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at g'
    rw [set_same]
    show Vars (l 43 ||| (downE (x 44)).eval m l) _ _
    rw [downE_eval (e := x 44) hy.lt]
    exact hx.or (hy.down g'.2) (by rw [Nat.testBit_or, down_high (Nat.le_refl 30)]; exact Bool.or_eq_false_iff.mpr g')
  · exact join_ok (by rw [o1 43 (by decide)]; exact hx) h1 fun l2 h2 o2 => h l2 h2 fun y hy => (o2 y hy).trans (o1 y (by omega))

def mk (r : Nat) : Exp := .load .mk (x r)

def pairMask (kind : Nat) : Stmt := .set 43 (mk 37) ;; .set 44 (mk 38) ;; if kind = 0 then join else under
def letMask : Stmt := .set 43 (mk 36) ;; .set 44 (mk 37) ;; join ;; .set 44 (mk 38) ;; under

def pairTree (kind : Nat) (X Y : Tree) : Tree := if kind = 0 then .app X Y else if kind = 1 then .lam X Y else .pi X Y

theorem pairMask_ok {kind : Nat} {X Y : Tree} (hx : Noted (rd m .mk (l 37)) X) (hy : Noted (rd m .mk (l 38)) Y)
    (h : ∀ l', Noted (l' 43) (pairTree kind X Y) → MaskOnly l l' → Q m l') : Ends Pr k (pairMask kind) Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  generalize hl1 : R.set _ 44 _ = l1
  have a43 : l1 43 = rd m .mk (l 37) := by subst hl1; rw [set_ne (by decide), set_same]; rfl
  have a44 : l1 44 = rd m .mk (l 38) := by subst hl1; rw [set_same]; simp only [mk, x, Exp.eval, set_ne (show 38 ≠ 43 by decide)]
  have o : MaskOnly l l1 := fun y hy => by subst hl1; rw [set_ne (by omega), set_ne (by omega)]
  rw [← a43] at hx; rw [← a44] at hy
  split
  · exact join_ok hx hy fun l2 h2 o2 => h l2 (by rw [pairTree, ite_eq_left ‹_›]; exact .app h2) fun y hy => (o2 y hy).trans (o y hy)
  · refine under_ok hx hy fun l2 h2 o2 => h l2 ?_ fun y hy => (o2 y hy).trans (o y hy)
    rw [pairTree, ite_eq_right ‹_›]; split
    · exact .lam h2
    · exact .pi h2

theorem letMask_ok {X Y Z : Tree} (hx : Noted (rd m .mk (l 36)) X) (hy : Noted (rd m .mk (l 37)) Y) (hz : Noted (rd m .mk (l 38)) Z)
    (h : ∀ l', Noted (l' 43) (.letE X Y Z) → MaskOnly l l' → Q m l') : Ends Pr k letMask Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  generalize hl1 : R.set _ 44 _ = l1
  have a43 : l1 43 = rd m .mk (l 36) := by subst hl1; rw [set_ne (by decide), set_same]; rfl
  have a44 : l1 44 = rd m .mk (l 37) := by subst hl1; rw [set_same]; simp only [mk, x, Exp.eval, set_ne (show 37 ≠ 43 by decide)]
  have o : MaskOnly l l1 := fun y hy => by subst hl1; rw [set_ne (by omega), set_ne (by omega)]
  rw [← a43] at hx; rw [← a44] at hy
  refine join_ok hx hy fun l2 h2 o2 => wp_seq (wp_set (under_ok ?_ ?_ fun l3 h3 o3 => h l3 (.letE h3) fun y hy => ?_))
  · rw [set_ne (by decide)]; exact h2
  · rw [set_same]; simp only [mk, x, Exp.eval, o2 38 (by decide), o 38 (by decide)]; exact hz
  · rw [o3 y hy, set_ne (by omega), o2 y hy, o y hy]

end Soulgem.Reader
