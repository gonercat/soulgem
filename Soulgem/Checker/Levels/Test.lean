module

public import Soulgem.Checker.Levels.Store

@[expose] public section

namespace Soulgem.R.Levels

def big : Nat := 2 ^ 32

def mark (u i : Nat) : Nat := if u = 0 then 0 else if u % 2 ^ 10 = i + 1 then 1 else mark (u / 2 ^ 10) i
termination_by u
decreasing_by omega

def env (u p i : Nat) : Nat := if i + 1 = p then big else mark u i

variable {n : Nat} {m : Mem} {k : Nat}

theorem mark_le (u i : Nat) : mark u i ≤ 1 := by
  induction u using Nat.strongRecOn with
  | _ u ih => rw [mark]; split; · decide
              split; · exact Nat.le_refl _
              exact ih _ (by omega)

theorem env_le (u p i : Nat) : env u p i ≤ big := by
  unfold env; split
  · exact Nat.le_refl _
  · exact Nat.le_trans (mark_le u i) (by decide)

theorem env_zero (u : Nat) : env u 0 = mark u := funext fun i => by simp [env]

theorem env_put (u p : Nat) : env u (p + 1) = Lv.put (mark u) p big := funext fun i => by simp [env, Lv.put]

theorem mark_put {u p : Nat} (hp : p + 1 < maxParam) : mark (u * 2 ^ 10 + (p + 1)) = Lv.put (mark u) p 1 := funext fun i => by
  simp only [maxParam] at hp
  rw [mark, ite_eq_right (by omega), show (u * 2 ^ 10 + (p + 1)) % 2 ^ 10 = p + 1 by omega,
    show (u * 2 ^ 10 + (p + 1)) / 2 ^ 10 = u by omega]
  by_cases h : i = p
  · simp [Lv.put, h]
  · rw [Lv.put, ite_eq_right h, ite_eq_right (by omega)]

def Seen (s : Nat) (v : Nat → Nat) : Prop := ∀ i, v i ≠ 0 → s.testBit (i % 64) = true

theorem testBit_one (a i : Nat) : (1 * 2 ^ (a % 64) % 2 ^ 64).testBit i = true ↔ a % 64 = i := by
  have : 2 ^ (a % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
  rw [Nat.one_mul, Nat.mod_eq_of_lt this, Nat.testBit_two_pow]
  simp

theorem Seen.put {s p x : Nat} {v : Nat → Nat} (h : Seen s v) : Seen (s ||| 1 * 2 ^ (p % 64) % 2 ^ 64) (Lv.put v p x) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases e : i = p
  · exact .inr ((testBit_one _ _).mpr (by rw [e]))
  · exact .inl (h i (by simpa [Lv.put, e] using hi))

theorem lval_ok (hG : ∀ c < k, Good m c) (hk : k ≤ 2 ^ 31) {s p u : Nat} (hs : Seen s (env u p)) : ∀ {c : Nat}, c < k →
    Runs n .lval [c, s, p, u] m fun m' r => m' = m ∧ r = (lev m c).val (env u p) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro c hc
  have bnd : ∀ {c}, c < k → (lev m c).val (env u p) < 2 ^ 33 := fun {c} h => by
    have := val_le (env_le u p) (lev m c)
    have := tr_depth (rd m .ln) c
    simp only [lev, big] at *; omega
  refine wp_ite (fun h1 => wp_set ⟨rfl, ?_⟩) fun h1 => wp_seq (wp_set ?_)
  · locals
    rw [(hG c hc).floor]
    refine Lv.val_congr fun i hi => ?_
    have hi := (hG c hc).all i hi
    false_or_by_contra
    have := congrArg (·.testBit (i % 64)) h1
    rw [Nat.testBit_and, hi, hs i (Ne.symm ‹_›)] at this
    simp at this
  · have h0 : c ≠ 0 := by
      rintro rfl
      exact h1 (show s &&& rd m .la 0 = 0 by rw [(hG 0 hc).none rfl, Nat.and_zero])
    clear h1
    locals
    obtain ⟨a1, a2, a3⟩ := (hG c hc).kids h0
    have e := lev_node (hG c hc) h0
    simp only [lw, kd, fa, fb] at a1 a2 a3 e
    refine wp_ite (fun h1 => ?_) fun h1 => wp_ite (fun h2 => ?_) fun h2 => ?_
    · locals
      have ha := Nat.lt_trans (a1 (by omega)) hc
      refine wp_seq (call_of (fun j hj => ih j hj ha) ?_)
      rintro m _ ⟨rfl, rfl⟩
      refine wp_set ⟨rfl, ?_⟩
      locals
      have := bnd ha
      rw [e, h1]
      simp only [mkNode, ite_true, Lv.val]
      omega
    · locals
      have a3 := a3 h2
      simp only [maxParam] at a3
      rw [e, h2]
      simp only [mkNode, Nat.one_ne_zero, ite_false, ite_true, Lv.val, env]
      refine wp_ite (fun h3 => wp_set ⟨rfl, ?_⟩) fun h3 => ?_ <;> locals <;>
        rw [show (rd m .ln c / 2 ^ 31 % 2 ^ 31 + 1) % 2 ^ 64 = rd m .ln c / 2 ^ 31 % 2 ^ 31 + 1 by omega] at h3
      · rw [ite_eq_left h3, big]
      rw [ite_eq_right h3]
      refine wp_seq (wp_loop (fun m' l => m' = m ∧ l 4 = rd m .ln c ∧
        mark (l 3) (rd m .ln c / 2 ^ 31 % 2 ^ 31) = mark u (rd m .ln c / 2 ^ 31 % 2 ^ 31)) ?_ ?_ ?_)
      · exact ⟨rfl, rfl, rfl⟩
      · rintro j - m l ⟨rfl, h4, h5⟩ ⟨h6, h7⟩
        refine wp_set ⟨rfl, ?_⟩
        locals
        rw [h4] at h7
        rw [mark, ite_eq_right h6, ite_eq_right (by omega)] at h5
        exact ⟨h4, h5⟩
      · rintro m l ⟨rfl, h4, h5⟩ h6
        rw [← h5]
        refine wp_ite (fun h7 => wp_set ⟨rfl, ?_⟩) fun h7 => wp_set ⟨rfl, ?_⟩ <;> locals
        · rw [h7, mark]; rfl
        · rw [h4] at h6
          rw [mark, ite_eq_right h7, ite_eq_left (by grind)]
    · locals
      have hb := Nat.lt_trans (a2 (by omega)) hc
      have ha := Nat.lt_trans (a1 h2) hc
      refine wp_seq (call_of (fun j hj => ih j hj hb) ?_)
      rintro m _ ⟨rfl, rfl⟩
      have hk4 : rd m .ln c / 2 ^ 62 < 4 := by
        have := rd_lt m .ln c; simp only [Col.size] at this; omega
      refine wp_ite (fun h3 => wp_set ⟨rfl, ?_⟩) fun h3 => wp_seq (call_of (fun j hj => ih j hj ha) ?_)
      · locals
        rw [e, h3.1]; simp only [mkNode, Lv.val, Nat.reduceEqDiff, ite_true, ite_false, h3.2]
      · rintro m _ ⟨rfl, rfl⟩
        refine wp_when (fun h4 => wp_set ⟨rfl, ?_⟩) fun h4 => ⟨rfl, ?_⟩ <;> locals <;> rw [e] <;>
          simp only [mkNode, h1, h2, ite_false] <;> split <;> simp only [Lv.val, Nat.max_def] <;>
          (repeat' split) <;> omega

section
variable (hG : ∀ c < k, Good m c) (hk : k ≤ 2 ^ 31) {b : Nat} (hb : b < k)
include hG hk hb

omit hb in
theorem least_ok {s u : Nat} (hs : Seen s (mark u)) {c : Nat} (hc : c < k) :
    Runs n .lval [c, s, 0, u] m fun m' r => m' = m ∧ r = (lev m c).val (mark u) := by
  have := lval_ok (n := n) (p := 0) hG hk (s := s) (u := u) (env_zero u ▸ hs) hc
  rwa [env_zero] at this

theorem below_ok : (∀ {a x s u w : Nat}, a < k → x + (lev m a).depth < 2 ^ 32 → w < 2 ^ 64 → Seen s (mark u) →
      Runs n .lbelow [a, x, s, u, b, w] m fun m' r => m' = m ∧ r < 2 ^ 64 ∧ (r ≠ 0 ↔ Lv.Below (mark u) (lev m a) x (lev m b))) ∧
    ∀ {a x s u w y : Nat}, a < k → y < k → x + (lev m a).depth < 2 ^ 32 → w < 2 ^ 64 → w ≠ 0 → Seen s (mark u) →
      (lev m y).val (mark u) = 0 → Runs n .lunless [a, x, s, u, b, w, y] m fun m' r => m' = m ∧ r < 2 ^ 64 ∧
        (r ≠ 0 ↔ Lv.Unless (mark u) (lev m y) (lev m a) x (lev m b)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  have hlb : (lev m b).depth < big := by
    have := tr_depth (rd m .ln) b; simp only [lev, big]; omega
  constructor
  · intro a x s u w ha hx hw hs
    refine wp_seq (wp_set (wp_seq (wp_need fun h1 => wp_seq (wp_set (wp_ite (fun h0 => ?_) fun h0 => wp_seq (wp_set ?_))))))
    all_goals
      locals
      generalize hw' : (w + 2 ^ 64 - (rd m .lc b + 1) % 2 ^ 64) % 2 ^ 64 = w'
      have w0 : w' ≠ 0 ∧ w' < 2 ^ 64 := by omega
      clear hw' h1 hw
    · subst h0
      refine wp_seq (call_of (fun j _ => least_ok hG hk hs hb) ?_)
      rintro m _ ⟨rfl, rfl⟩
      rw [lev, tr_zero, Lv.below_zero]
      refine wp_ite (fun h2 => wp_set ⟨rfl, ?_⟩) fun h2 => wp_set ⟨rfl, ?_⟩ <;> locals <;> refine ⟨by omega, ?_⟩
      · simpa using h2
      · simpa [w0] using h2
    obtain ⟨a1, a2, a3⟩ := (hG a ha).kids h0
    have e := lev_node (hG a ha) h0
    simp only [lw, kd, fa, fb] at a1 a2 a3 e
    rw [e] at hx ⊢
    refine wp_ite (fun h1 => ?_) fun h1 => wp_ite (fun h2 => ?_) fun h2 => ?_
    · locals
      simp only [h1, mkNode, ite_true, Lv.depth, Lv.below_succ] at hx ⊢
      refine call_of (fun j hj => ?_) fun _ _ h => h
      locals
      rw [Nat.mod_eq_of_lt (show x + 1 < 2 ^ 64 by omega)]
      exact (ih j hj).1 (Nat.lt_trans (a1 (by omega)) ha) (by omega) w0.2 hs
    · locals
      have a3 := a3 h2
      simp only [h2, mkNode, Nat.one_ne_zero, ite_true, ite_false, Lv.depth] at e hx ⊢
      generalize he : rd m .ln a / 2 ^ 31 % 2 ^ 31 = p at *
      have hp : (p + 1) % 2 ^ 64 = p + 1 := by simp only [maxParam] at a3; omega
      rw [Lv.below_param hlb (mark_le u)]
      refine wp_seq (call_of (S := fun m' r => m' = m ∧ r = mark u p) (fun j _ => ?_) ?_)
      · have := least_ok (n := j) hG hk hs ha
        rwa [e] at this
      rintro m _ ⟨rfl, rfl⟩
      refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l => m' = m ∧ (l 1 = x ∧ l 2 = s ∧ l 3 = u ∧ l 4 = b ∧ l 5 = w' ∧
        l 6 = rd m .ln a) ∧ (x ≤ l 8 ↔ (mark u p = 0 → x ≤ (lev m b).val (mark u)))) ?_ ?_)))
      · refine wp_when (fun h3 => call_of (fun j _ => least_ok hG hk hs hb) ?_) fun h3 => ?_ <;> locals
        · rintro m _ ⟨rfl, rfl⟩
          simp [h3]
        · simp [h3]
      · rintro m l ⟨rfl, ⟨l1, l2, l3, l4, l5, l6⟩, h3⟩
        refine wp_ite (fun h4 => wp_set ⟨rfl, by locals; omega, ?_⟩) fun h4 => wp_seq (call_of (S := fun m' r => m' = m ∧
          r = (lev m b).val (Lv.put (mark u) p big)) (fun j _ => ?_) ?_)
        · locals
          rw [l1] at h4
          simp only [ne_eq, not_true_eq_false, false_iff, ← h3]; omega
        · locals
          rw [l2, l3, l4, l6, he, hp, ← env_put]
          exact lval_ok hG hk (env_put u p ▸ hs.put) hb
        · rintro m _ ⟨rfl, rfl⟩
          have h5 := h3.mp (by locals; omega)
          refine wp_ite (fun h6 => wp_set ⟨rfl, ?_⟩) fun h6 => wp_set ⟨rfl, ?_⟩ <;> locals <;>
            rw [l1, show (2 ^ 32 + x) % 2 ^ 64 = big + x by simp only [big]; omega] at h6
          · refine ⟨by omega, ?_⟩
            simp only [ne_eq, not_true_eq_false, false_iff]; omega
          · rw [l5]; exact ⟨w0.2, iff_of_true w0.1 ⟨h5, Nat.le_of_not_lt h6⟩⟩
    · locals
      have ha' := Nat.lt_trans (a1 h2) ha
      have hb' := Nat.lt_trans (a2 (by omega)) ha
      have hk4 : rd m .ln a / 2 ^ 62 < 4 := by
        have := rd_lt m .ln a; simp only [Col.size] at this; omega
      generalize hwd : rd m .ln a = wd at *
      generalize hp : wd / 2 ^ 31 % 2 ^ 31 = p at *
      generalize hq : wd % 2 ^ 31 = q at *
      have hd : x + (lev m p).depth < 2 ^ 32 ∧ x + (lev m q).depth < 2 ^ 32 := by
        simp only [mkNode, h1, h2, ite_false] at hx
        split at hx <;> simp only [Lv.depth, Nat.max_def] at hx <;> grind
      have hB : Lv.Below (mark u) (mkNode (wd / 2 ^ 62) p (lev m p) (lev m q)) x (lev m b) ↔
          Lv.Below (mark u) (lev m q) x (lev m b) ∧ if wd / 2 ^ 62 = 3 ∧ (lev m q).val (mark u) = 0 then
            Lv.Unless (mark u) (lev m q) (lev m p) x (lev m b) else Lv.Below (mark u) (lev m p) x (lev m b) := by
        by_cases h3 : wd / 2 ^ 62 = 3
        · simp only [mkNode, h3, Nat.reduceEqDiff, ite_false, Lv.below_imax, true_and]
          split
          · rfl
          · next h4 => rw [Lv.unless_of_ne h4]
        · rw [show wd / 2 ^ 62 = 2 by omega]
          simp only [mkNode, Nat.reduceEqDiff, ite_false, ite_true, false_and, Lv.below_max]
      rw [hB]
      refine wp_seq (call_of (S := fun m' r => m' = m ∧ r < 2 ^ 64 ∧ (r ≠ 0 ↔ Lv.Below (mark u) (lev m q) x (lev m b)))
        (fun j hj => ?_) ?_)
      · locals
        rw [hq]
        exact (ih j hj).1 hb' hd.2 w0.2 hs
      rintro m r ⟨rfl, r1, r2⟩
      refine wp_ite (fun h3 => wp_set ⟨rfl, ?_⟩) fun h3 => ?_ <;> locals
      · refine ⟨by omega, iff_of_false (by simp) fun h => ?_⟩
        exact r2.mpr h.1 h3
      refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l => m' = m ∧ (l 1 = x ∧ l 2 = s ∧ l 3 = u ∧ l 4 = b ∧ l 5 = r ∧
        l 6 = wd) ∧ (l 7 = 0 ↔ wd / 2 ^ 62 = 3 ∧ (lev m q).val (mark u) = 0)) ?_ ?_)))
      · refine wp_when (fun h4 => call_of (S := fun m' r => m' = m ∧ r = (lev m q).val (mark u)) (fun j _ => ?_) ?_) fun h4 => ?_
        · locals; rw [hq]; exact least_ok hG hk hs hb'
        · rintro m _ ⟨rfl, rfl⟩
          locals; simp [h4]
        · locals; simp [h4]
      · rintro m l ⟨rfl, ⟨l1, l2, l3, l4, l5, l6⟩, h4⟩
        refine wp_ite (fun h5 => call_of (S := fun m' r => m' = m ∧ r < 2 ^ 64 ∧ (r ≠ 0 ↔ Lv.Unless (mark u) (lev m q) (lev m p) x (lev m b)))
          (fun j hj => ?_) fun _ _ h => ?_) fun h5 => call_of (S := fun m' r => m' = m ∧ r < 2 ^ 64 ∧ (r ≠ 0 ↔ Lv.Below (mark u) (lev m p) x (lev m b)))
          (fun j hj => ?_) fun _ _ h => ?_
        · locals
          rw [l1, l2, l3, l4, l5, l6, hp, hq]
          exact (ih j hj).2 ha' hb' hd.1 r1 h3 hs (h4.mp h5).2
        · rw [ite_eq_left (h4.mp h5)]
          exact ⟨h.1, h.2.1, h.2.2.trans ⟨fun h => ⟨r2.mp h3, h⟩, fun h => h.2⟩⟩
        · locals
          rw [l1, l2, l3, l4, l5, l6, hp]
          exact (ih j hj).1 ha' hd.1 r1 hs
        · rw [ite_eq_right fun h => h5 (h4.mpr h)]
          exact ⟨h.1, h.2.1, h.2.2.trans ⟨fun h => ⟨r2.mp h3, h⟩, fun h => h.2⟩⟩
  · intro a x s u w y ha hy hx hw w0 hs h0
    by_cases hy0 : y = 0
    · subst hy0
      refine wp_seq (wp_set (wp_ite (fun _ => wp_set ⟨rfl, hw, iff_of_true w0 ?_⟩) fun h1 => absurd (.inl rfl) h1))
      rw [lev, tr_zero]; exact Lv.unless_zero
    obtain ⟨a1, a2, a3⟩ := (hG y hy).kids hy0
    have e := lev_node (hG y hy) hy0
    simp only [lw, kd, fa, fb] at a1 a2 a3 e
    rw [e] at h0 ⊢
    have hk4 : rd m .ln y / 2 ^ 62 < 4 := by
      have := rd_lt m .ln y; simp only [Col.size] at this; omega
    have hk0 : rd m .ln y / 2 ^ 62 ≠ 0 := fun h => by simp [h, mkNode, Lv.val] at h0
    refine wp_seq (wp_set (wp_ite (fun h1 => absurd h1 fun h => h.elim hy0 hk0) fun _ => wp_ite (fun h1 => ?_) fun h1 => ?_))
    · locals
      have a3 := a3 h1
      simp only [h1, mkNode, Nat.one_ne_zero, ite_true, ite_false, Lv.val] at h0 ⊢
      generalize he : rd m .ln y / 2 ^ 31 % 2 ^ 31 = p at *
      rw [Lv.unless_param h0, ← mark_put a3]
      refine wp_seq (wp_need fun h2 => call_of (fun j hj => ?_) fun _ _ h => h)
      locals
      simp only [maxParam] at a3
      rw [he, show ((u * 2 ^ 10 % 2 ^ 64 + p) % 2 ^ 64 + 1) % 2 ^ 64 = u * 2 ^ 10 + (p + 1) by omega]
      exact (ih j hj).1 ha hx hw (mark_put a3 ▸ hs.put)
    · locals
      have ha' := Nat.lt_trans (a1 h1) hy
      have hb' := Nat.lt_trans (a2 (by omega)) hy
      generalize hwd : rd m .ln y = wd at *
      generalize hp : wd / 2 ^ 31 % 2 ^ 31 = p at *
      generalize hq : wd % 2 ^ 31 = q at *
      have hU : Lv.Unless (mark u) (mkNode (wd / 2 ^ 62) p (lev m p) (lev m q)) (lev m a) x (lev m b) ↔
          (wd / 2 ^ 62 = 2 → Lv.Unless (mark u) (lev m p) (lev m a) x (lev m b)) ∧
            Lv.Unless (mark u) (lev m q) (lev m a) x (lev m b) := by
        rcases (by omega : wd / 2 ^ 62 = 2 ∨ wd / 2 ^ 62 = 3) with h | h <;>
          simp only [h, mkNode, Nat.reduceEqDiff, ite_true, ite_false, Lv.unless_max, Lv.unless_imax, true_implies,
            false_implies, true_and]
      have h0' : (wd / 2 ^ 62 = 2 → (lev m p).val (mark u) = 0) ∧ (lev m q).val (mark u) = 0 := by
        rcases (by omega : wd / 2 ^ 62 = 2 ∨ wd / 2 ^ 62 = 3) with h | h <;>
          simp only [h, mkNode, Nat.reduceEqDiff, ite_true, ite_false, Lv.val, Nat.max_def] at h0 ⊢ <;> grind
      rw [hU]
      refine wp_seq (wp_mono (Q' := fun m' l => m' = m ∧ (l 0 = a ∧ l 1 = x ∧ l 2 = s ∧ l 3 = u ∧ l 4 = b ∧ l 7 = wd) ∧
        l 5 < 2 ^ 64 ∧ (l 5 ≠ 0 ↔ (wd / 2 ^ 62 = 2 → Lv.Unless (mark u) (lev m p) (lev m a) x (lev m b)))) ?_ ?_)
      · refine wp_when (fun h2 => call_of (S := fun m' r => m' = m ∧ r < 2 ^ 64 ∧ (r ≠ 0 ↔ Lv.Unless (mark u) (lev m p) (lev m a) x (lev m b)))
          (fun j hj => ?_) ?_) fun h2 => ?_
        · locals
          rw [hp]
          exact (ih j hj).2 ha ha' hx hw w0 hs (h0'.1 h2)
        · rintro m r ⟨rfl, h3, h4⟩
          locals; simp [h2, h3, h4]
        · locals; simp [h2, hw, w0]
      · rintro m l ⟨rfl, ⟨l0, l1, l2, l3, l4, l7⟩, h2, h3⟩
        refine wp_ite (fun h4 => wp_set ⟨rfl, ?_⟩) fun h4 => call_of (S := fun m' r => m' = m ∧ r < 2 ^ 64 ∧ (r ≠ 0 ↔ Lv.Unless (mark u) (lev m q) (lev m a) x (lev m b)))
          (fun j hj => ?_) ?_
        · locals
          exact ⟨by omega, iff_of_false (by simp) fun h => h3.mpr h.1 h4⟩
        · locals
          rw [l0, l1, l2, l3, l4, l7, hq]
          exact (ih j hj).2 ha hb' hx h2 h4 hs h0'.2
        · rintro m r ⟨rfl, h5, h6⟩
          exact ⟨rfl, h5, h6.trans ⟨fun h => ⟨h3.mp h4, h⟩, fun h => h.2⟩⟩

end

end Soulgem.R.Levels
