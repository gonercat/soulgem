module

public import Soulgem.Checker.Levels.Test

@[expose] public section

namespace Soulgem.R.Levels

variable {n : Nat} {m m' : Mem}

theorem testBit_or (a b i : Nat) :
    (a ||| b).testBit i = true ↔ a.testBit i = true ∨ b.testBit i = true := by
  rw [Nat.testBit_or, Bool.or_eq_true]

theorem Good.of_eq {c : Nat} (h : Good m c) (hl : ∀ i ≤ c, rd m' .ln i = rd m .ln i)
    (ha : rd m' .la c = rd m .la c) (hh : rd m' .lh c = rd m .lh c) :
    Good m' c := by
  have e : lev m' c = lev m c := tr_congr hl
  exact ⟨by simpa only [lw, hl c (Nat.le_refl _)] using h.kids, by simpa only [e, ha] using h.all,
    fun h0 => ha.trans (h.none h0), by rw [hh, e, h.floor]⟩

theorem lev_eq (h : ∀ i, i ≤ n → rd m' .ln i = rd m .ln i) : lev m' n = lev m n := tr_congr h

theorem word {k a b : Nat} (hk : k ≤ 3) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    ((k * 2 ^ 62 % 2 ^ 64 + a * 2 ^ 31 % 2 ^ 64) % 2 ^ 64 + b) % 2 ^ 64 = k * 2 ^ 62 + a * 2 ^ 31 + b ∧
    k * 2 ^ 62 + a * 2 ^ 31 + b < 2 ^ 64 ∧ kd (k * 2 ^ 62 + a * 2 ^ 31 + b) = k ∧
    fa (k * 2 ^ 62 + a * 2 ^ 31 + b) = a ∧ fb (k * 2 ^ 62 + a * 2 ^ 31 + b) = b := by
  unfold kd fa fb
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

def Masks (L : Lv) (x v : Nat) : Prop := v = L.val (fun _ => 0) ∧ x < 2 ^ 64 ∧ ∀ i, L.Occ i → x.testBit (i % 64) = true

theorem lle_ok {k : Nat} (hG : ∀ c < k, Good m c) (hk : k ≤ 2 ^ 31) {a b : Nat} (ha : a < k) (hb : b < k) :
    Runs n .lle [a, b] m fun m' r => m' = m ∧ (r = 1 ∨ r = 0) ∧ (r = 1 ↔ ∀ ν, (lev m a).val ν ≤ (lev m b).val ν) := by
  refine wp_ite (fun h => wp_set ?_) fun _ => wp_seq (call_of (S := fun m' r => m' = m ∧
      r < 2 ^ 64 ∧ (r ≠ 0 ↔ Lv.Below (mark 0) (lev m a) 0 (lev m b))) (fun j _ => ?_) ?_)
  · locals; subst h; exact ⟨trivial, .inl trivial, by simp⟩
  · locals
    exact (below_ok hG hk hb).1 ha (by have := tr_depth (rd m .ln) a; simp only [lev]; omega) (by decide)
      fun i hi => absurd (by rw [mark]; rfl) hi
  · rintro m r ⟨rfl, -, h1⟩
    have h2 : Lv.Below (mark 0) (lev m a) 0 (lev m b) ↔ ∀ ν, (lev m a).val ν ≤ (lev m b).val ν :=
      ⟨fun h ν => h ν fun i => by rw [mark]; exact Nat.zero_le _, fun h ν _ => h ν⟩
    rw [h2] at h1
    refine wp_ite (fun h => wp_set ⟨rfl, .inr rfl, ?_⟩) fun h => wp_set ⟨rfl, .inl rfl, ?_⟩ <;> locals
    · simpa [h] using h1
    · simpa [h] using h1

theorem leqv_ok {k : Nat} (hG : ∀ c < k, Good m c) (hk : k ≤ 2 ^ 31) {a b : Nat} (ha : a < k) (hb : b < k) :
    Runs n .leqv [a, b] m fun m' r => m' = m ∧ (r = 1 ∨ r = 0) ∧ (r = 1 ↔ ∀ ν, (lev m a).val ν = (lev m b).val ν) := by
  refine wp_seq (call_of (fun j _ => lle_ok (n := j) hG hk ha hb) ?_)
  rintro m r ⟨rfl, h1, h2⟩
  refine wp_ite (fun h => call_of (fun j _ => lle_ok (n := j) hG hk hb ha) ?_) fun h => wp_set ?_ <;> locals
  · rintro m r' ⟨rfl, h3, h4⟩
    exact ⟨rfl, h3, h4.trans ⟨fun h' ν => Nat.le_antisymm (h2.mp h ν) (h' ν), fun h' ν => Nat.le_of_eq (h' ν).symm⟩⟩
  · exact ⟨trivial, .inr trivial, by simp, fun h' => absurd (h2.mpr fun ν => Nat.le_of_eq (h' ν)) h⟩

theorem probe_ok (hI : LInv m) (hc : count m < 2 ^ 15) {m₂ : Mem} {l : Loc} (hg : Good m₂ (count m))
    (hk : count m ≠ 0) (hcol : ∀ c i, c.isLev = false → rd m₂ c i = rd m c i)
    (hold : ∀ c < count m, ∀ d ∈ [Col.ln, .la, .lh], rd m₂ d c = rd m d c)
    (hlo : ∀ i, rd m₂ .lo i = rd m .lo i)
    (hmemo : ∀ {i}, rd m₂ .lm i = rd m .lm i ∧ rd m₂ .ov i = rd m .ov i) (h3 : l 3 = rd m₂ .ln (count m))
    (h9 : l 9 = count m) (h11 : l 11 = 0) :
    wp prog (fun _ => True) n (probe ;; 0 ≔ &11)
      (fun m' l' => LStep m m' ∧ l' 0 < count m' ∧ ∀ ν, (lev m' (l' 0)).val ν = (lev m₂ (count m)).val ν) m₂ l := by
  have hcnt : count m₂ = count m := hcol .gl 32 rfl
  have g₂ : ∀ c < count m + 1, Good m₂ c := fun c h => by
    by_cases e : c = count m
    · exact e ▸ hg
    · have hlt : c < count m := by omega
      exact (hI.good c hlt).of_eq (fun i hi => hold i (by omega) _ (by simp)) (hold c hlt _ (by simp))
        (hold c hlt _ (by simp))
  have hlev : ∀ c < count m, lev m₂ c = lev m c := fun c h =>
    tr_congr fun i hi => hold i (by omega) _ (by simp)
  have S₂ : LStep m m₂ := by
    refine ⟨⟨hcnt ▸ hI.pos, fun c h => g₂ c (by omega), fun i => ?_, fun i hi => ?_⟩, Nat.le_of_eq hcnt.symm, hlev, fun c i h _ => hcol c i h⟩
    · rw [hlo, hcnt]; exact hI.slot i
    · rw [hmemo.1] at hi ⊢; rw [hmemo.2]
      exact (hI.memo i hi).of_step (Nat.le_of_eq hcnt.symm) hlev
  refine wp_seq (wp_loop (fun m' l => l 11 = 0 ∧ m' = m₂ ∧ l 3 = rd m₂ .ln (count m) ∧ l 9 = count m ∨
    l 11 ≠ 0 ∧ LStep m m' ∧ l 11 < count m' ∧
      ∀ ν, (lev m' (l 11)).val ν = (lev m₂ (count m)).val ν) ?_ ?_ ?_)
  · exact .inl ⟨h11, rfl, h3, h9⟩
  · rintro j - m' l hJ hc'
    locals
    obtain ⟨-, rfl, h3, h9⟩ := hJ.resolve_right fun h => h.1 hc'
    refine wp_seq (wp_set (wp_ite (fun h0 => ?_) fun h0 => ?_))
    · refine wp_seq (wp_stow fun z => (wp_seq (wp_store (wp_set ?_))))
      locals
      rw [h9]
      generalize hm : wr _ Col.gl 32 _ = m₃
      have e1 : ∀ c i, c ≠ .gl → c ≠ .lo → c ≠ .lz → rd m₃ c i = rd m' c i := by
        subst hm; intro c i h1 h2 h3; simp [rd_wr, h1, h2, h3]
      have e2 : count m₃ = count m + 1 := by
        subst hm; simp only [count, rd_wr, Col.size] at *; simp; omega
      have e3 : ∀ c ≤ count m, lev m₃ c = lev m' c := fun c _ => tr_congr fun i _ => e1 _ _ (by decide) (by decide) (by decide)
      refine .inr ⟨hk, ⟨⟨by omega, fun c h => ?_, fun i => ?_, fun i hi => ?_⟩, by omega, fun c h => ?_, fun c i h h' => ?_⟩,
        by omega, fun ν => by rw [e3 _ (Nat.le_refl _)]⟩
      · exact (g₂ c (by omega)).of_eq (fun i _ => e1 _ _ (by decide) (by decide) (by decide)) (e1 _ _ (by decide) (by decide) (by decide))
          (e1 _ _ (by decide) (by decide) (by decide))
      · have := hI.slot i
        have : rd m₃ .lo i = if i % 2 ^ 32 = l 10 % 2 ^ 32 then count m % 2 ^ 32 else rd m' .lo i := by
          subst hm; simp [rd_wr, Col.size]
        rw [this]; split
        · omega
        · rw [hlo]; omega
      · rw [e1 _ _ (by decide) (by decide) (by decide)] at hi ⊢; rw [e1 _ _ (by decide) (by decide) (by decide)]
        exact (S₂.inv.memo i hi).of_step (by omega) fun c h => e3 c (by omega)
      · rw [e3 c (by omega)]; exact S₂.lev c h
      · by_cases hgl : c = .gl
        · subst hgl; have := h' rfl; rw [← hcol _ _ h]; subst hm; exact (rd_wr_ne _ _ _ this).trans ((rd_wr_col (by decide) _ _ _ _).trans (rd_wr_col (by decide) _ _ _ _))
        · rw [e1 c i hgl (by rintro rfl; cases h) (by rintro rfl; cases h), hcol _ _ h]
    · locals
      have hx : rd m' .lo (l 10) < count m := hlo (l 10) ▸ hI.slot _
      have gx := g₂ _ (Nat.lt_succ_of_lt hx)
      refine wp_seq (wp_when (fun ⟨_, h2⟩ => wp_ite (fun h => wp_set (wp_set ?_)) fun h => ?_)
        fun _ => wp_set ?_)
      · locals
        rw [h3] at h
        refine .inr ⟨h0, S₂, hcnt.symm ▸ hx, fun ν => ?_⟩
        have e1 := lev_node gx h0
        have e2 := lev_node hg hk
        simp only [lw, h] at e1
        rw [e1, e2]
      · refine wp_seq (call_of (fun j _ => by
          locals; rw [h9]
          exact leqv_ok (n := j) (k := count m + 1) g₂ (by omega) (Nat.lt_succ_of_lt hx) (by omega)) ?_)
        rintro m₃ v ⟨rfl, -, hv⟩
        refine wp_when (fun h1 => wp_set (wp_set ?_)) fun _ => wp_set ?_ <;> locals
        · exact .inr ⟨h0, S₂, hcnt.symm ▸ hx, hv.mp h1⟩
        · exact .inl ⟨hc', trivial, h3, h9⟩
      · locals
        exact .inl ⟨hc', trivial, h3, h9⟩
  · rintro m' l hJ hc'
    refine wp_set ?_
    locals
    exact (hJ.resolve_left fun h => hc' h.1).2

theorem cell_wr (m : Mem) (i v₁ v₂ v₃ v₄ v₅ v₆ : Nat) (c : Col) (j : Nat) :
    rd (wr (wr (wr (wr (wr (wr m .ln i v₁) .la i v₂) .lc i v₃) .lh i v₄) .lp i v₅) .lq i v₆) c j =
      if j % 2 ^ 32 = i % 2 ^ 32 then
        (if c = .ln then v₁ % 2 ^ 64 else if c = .la then v₂ % 2 ^ 64 else if c = .lc then v₃ % 2 ^ 32 else
          if c = .lh then v₄ % 2 ^ 32 else if c = .lp then v₅ % 2 ^ 64 else if c = .lq then v₆ % 2 ^ 64 else rd m c j)
      else rd m c j := by
  by_cases h : j % 2 ^ 32 = i % 2 ^ 32
  · simp only [rd_wr, h, and_true, ite_true]
    cases c <;> simp only [reduceCtorEq, ite_false, ite_true, Col.size]
  · simp only [rd_wr, h, and_false, ite_false]

theorem cell_other (m : Mem) (i v₁ v₂ v₃ v₄ v₅ v₆ : Nat) (c : Col) (j : Nat) (h : c ∉ [Col.ln, .la, .lc, .lh, .lp, .lq]) :
    rd (wr (wr (wr (wr (wr (wr m .ln i v₁) .la i v₂) .lc i v₃) .lh i v₄) .lp i v₅) .lq i v₆) c j = rd m c j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [rd_wr, h, false_and, ite_false]

theorem fields_lt (hI : LInv m) {k a b : Nat} (h1 : k = 1 → a + 1 < maxParam) (ha : k ≠ 1 → a < count m)
    (hb : 2 ≤ k → b < count m) (hb' : k < 2 → b = 0) : a < 2 ^ 31 ∧ b < 2 ^ 31 := by
  have hpos := hI.pos
  simp only [maxParam] at h1
  constructor
  · by_cases h : k = 1
    · have := h1 h; omega
    · have := ha h; omega
  · by_cases h : k < 2
    · have := hb' h; omega
    · have := hb (by omega); omega

theorem keep_ok (hI : LInv m) {k a b : Nat} (hk : k ≤ 3) (h1 : k = 1 → a + 1 < maxParam)
    (ha : k ≠ 1 → a < count m) (hb : 2 ≤ k → b < count m) (hb' : k < 2 → b = 0) {L : Lv}
    (hL : mkNode k a (lev m a) (lev m b) = L) {l : Loc} (e3 : l 3 = k * 2 ^ 62 + a * 2 ^ 31 + b)
    (hM : Masks L (l 4) (l 8)) : wp prog (fun _ => True) n keep
      (fun m' l' => LStep m m' ∧ l' 0 < count m' ∧ ∀ ν, (lev m' (l' 0)).val ν = L.val ν) m l := by
  have hpos := hI.pos
  obtain ⟨m0, m1, m4⟩ := hM
  obtain ⟨ha31, hb31⟩ := fields_lt hI h1 ha hb hb'
  obtain ⟨w1, w2, w3, w4, w5⟩ := word hk ha31 hb31
  refine wp_seq (wp_set (wp_seq (wp_need fun hn => ?_)))
  refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store
    (wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_set ?_)))))))))))))))
  locals
  simp only [maxLevels, maxWork] at hn
  generalize hm : wr _ Col.lq _ _ = m₂
  have e : ∀ c i, rd m₂ c i = if i % 2 ^ 32 = count m % 2 ^ 32 then
      (if c = .ln then l 3 % 2 ^ 64 else if c = .la then l 4 % 2 ^ 64 else if c = .lc then l 7 % 2 ^ 32 else if c = .lh then l 8 % 2 ^ 32 else
        if c = .lp then l 13 % 2 ^ 64 else if c = .lq then l 14 % 2 ^ 64 else rd m c i) else rd m c i := fun c i => hm ▸ cell_wr ..
  have o : ∀ c i, c ∉ [Col.ln, .la, .lc, .lh, .lp, .lq] → rd m₂ c i = rd m c i := fun c i h =>
    hm ▸ cell_other _ _ _ _ _ _ _ _ _ _ h
  have n1 : rd m₂ .ln (count m) = k * 2 ^ 62 + a * 2 ^ 31 + b := by rw [e, e3]; simp; omega
  have n2 : rd m₂ .la (count m) = l 4 := by rw [e]; simp; omega
  have old : ∀ c < count m, ∀ d, rd m₂ d c = rd m d c := fun c h d => by
    rw [e, ite_eq_right (by omega)]
  have ol : ∀ c < count m, lev m₂ c = lev m c := fun c h => tr_congr fun i _ => old i (by omega) _
  have kids : (k ≠ 1 → a < count m) ∧ (2 ≤ k → b < count m) ∧ (k = 1 → a + 1 < maxParam) := ⟨ha, hb, h1⟩
  have hL₂ : lev m₂ (count m) = L := by
    rw [lev, tr_eq _ (by omega), n1, w3, w4, w5, ← hL]
    unfold mkNode
    by_cases k1 : k = 1
    · simp [k1]
    · rw [ite_eq_left (ha k1), ← ol a (ha k1)]
      by_cases k2 : 2 ≤ k
      · rw [ite_eq_left (hb k2), ← ol b (hb k2)]
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have hd : l 8 ≤ count m := by
    have h1 := val_le (ν := fun _ => 0) (N := 0) (fun _ => Nat.le_refl _) L
    have h2 := tr_depth (rd m₂ .ln) (count m)
    rw [show tr (rd m₂ .ln) (count m) = L from hL₂] at h2
    omega
  have n5 : rd m₂ .lh (count m) = l 8 := by rw [e]; simp; omega
  have P := probe_ok (n := n) hI hn.1 (m₂ := m₂) (l := set (set (set l 9 (count m)) 10
      ((slotE &8 &4 &14).eval m₂ (set l 9 (count m)))) 11 0)
    ⟨fun _ => by simpa only [lw, n1, w3, w4, w5] using kids, by simpa only [n2, hL₂] using m4, fun h => by omega,
      by rw [n5, hL₂, m0]⟩ (by omega)
    (fun c i h => o c i (by rintro h'; simp at h'; rcases h' with rfl | rfl | rfl | rfl | rfl | rfl <;> cases h)) (fun c h d _ => old c h d)
    (o _ · (by decide)) ⟨o _ _ (by decide), o _ _ (by decide)⟩ (e3.trans n1.symm) rfl rfl
  rw [hL₂] at P
  exact P

theorem lmake_ok (hI : LInv m) {k a b : Nat} (hk : k ≤ 3) (h1 : k = 1 → a + 1 < maxParam)
    (ha : k ≠ 1 → a < count m) (hb : 2 ≤ k → b < count m) (hb' : k < 2 → b = 0) :
    Runs n .lmake [k, a, b] m fun m' r => LStep m m' ∧ r < count m' ∧
      ∀ ν, (lev m' r).val ν = (mkNode k a (lev m a) (lev m b)).val ν := by
  have hpos := hI.pos
  have hk31 : count m ≤ 2 ^ 31 := by omega
  refine wp_ite (fun h => wp_set ?_) fun h2 => wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l => m' = m ∧
      (l 0 = k ∧ l 1 = a ∧ l 2 = b) ∧ (l 11 = 1 → 2 ≤ k ∧ ∀ ν, (lev m a).val ν ≤ (lev m b).val ν)) ?_ ?_)))
  · locals
    refine ⟨.refl hI, hpos.1, fun ν => ?_⟩
    rw [h.1, h.2, lev, tr_zero]; rfl
  · refine wp_when (fun h => ?_) fun _ => ⟨rfl, ⟨rfl, rfl, rfl⟩, by simp [set, Exp.eval]⟩
    have hk2 : 2 ≤ k := h.1
    refine call_of (fun j _ => lle_ok (n := j) hI.good hk31 (ha (by omega)) (hb hk2)) ?_
    rintro m r ⟨rfl, -, h4⟩
    exact ⟨rfl, ⟨rfl, rfl, rfl⟩, fun h => ⟨hk2, h4.mp h⟩⟩
  rintro m l ⟨rfl, ⟨i0, i1, i2⟩, i3⟩
  refine wp_ite (fun h => wp_set ?_) fun h3 => wp_seq (wp_mono (Q' := fun m' l => m' = m ∧
      (l 0 = k ∧ l 1 = a ∧ l 2 = b) ∧ (l 11 = 1 → k = 2 ∧ ∀ ν, (lev m b).val ν ≤ (lev m a).val ν)) ?_ ?_)
  · obtain ⟨hk2, h⟩ := i3 h
    locals
    rw [i2]
    refine ⟨.refl hI, hb hk2, fun ν => ?_⟩
    have := h ν
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;>
      simp only [mkNode, Lv.val, Nat.max_def, Nat.reduceEqDiff, ite_true, ite_false] <;> grind
  · refine wp_when (fun h => ?_) fun _ => ⟨rfl, ⟨i0, i1, i2⟩, fun h => absurd h h3⟩
    have hk2 : k = 2 := i0 ▸ h.1
    refine call_of (S := fun m' r => m' = m ∧ (r = 1 ∨ r = 0) ∧ (r = 1 ↔ ∀ ν, (lev m b).val ν ≤ (lev m a).val ν))
      (fun j _ => ?_) ?_
    · locals; rw [i1, i2]
      exact lle_ok (n := j) hI.good hk31 (hb (by omega)) (ha (by omega))
    · rintro m r ⟨rfl, -, h4⟩
      exact ⟨rfl, ⟨i0, i1, i2⟩, fun h => ⟨hk2, h4.mp h⟩⟩
  rintro m q ⟨rfl, ⟨i0, i1, i2⟩, i3⟩
  refine wp_ite (fun h => wp_set ?_) fun _ => ?_
  · obtain ⟨hk2, h⟩ := i3 h
    locals
    rw [i1]
    refine ⟨.refl hI, ha (by omega), fun ν => ?_⟩
    have := h ν
    subst hk2
    simp only [mkNode, Lv.val, Nat.max_def, Nat.reduceEqDiff, ite_true, ite_false]; grind
  · subst i0 i1 i2
    generalize hL : mkNode (q 0) (q 1) (lev m (q 1)) (lev m (q 2)) = L
    have hlt : ∀ c i, c.size = 2 ^ 64 → rd m c i < 2 ^ 64 := fun c i h => h ▸ rd_lt m c i
    have ga := fun h => hI.good (q 1) (ha h)
    have gb := fun h => hI.good (q 2) (hb h)
    obtain ⟨ha31, hb31⟩ := fields_lt hI h1 ha hb hb'
    obtain ⟨w1, w2, w3, w4, w5⟩ := word hk ha31 hb31
    refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l => m' = m ∧
      l 3 = (q 0) * 2 ^ 62 + (q 1) * 2 ^ 31 + (q 2) ∧ Masks L (l 4) (l 8)) ?_ ?_)))
    · refine wp_ite (fun h => ?_) fun h4 => wp_ite (fun h => ?_) fun h5 => ?_
      · refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_set ?_))))))))
        locals
        subst hL
        refine ⟨trivial, w1, by simp [h, mkNode, Lv.val], Nat.mod_lt _ (by decide), fun i hi => (testBit_one _ _).mpr ?_⟩
        simp only [h, mkNode, Nat.one_ne_zero, ite_false, ite_true, Lv.Occ] at hi
        rw [hi]
      · refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_set ?_))))))))
        locals
        subst hL
        have ga := ga (by omega)
        have hf : rd m .lh (q 1) < 2 ^ 32 := rd_lt m .lh (q 1)
        exact ⟨trivial, w1, by rw [Nat.mod_eq_of_lt (by omega), ga.floor, h]; rfl, hlt _ _ rfl,
          by simpa [h, mkNode, Lv.Occ] using ga.all⟩
      · have h4 : ¬ q 0 = 1 := h4
        have h5 : ¬ q 0 = 0 := h5
        have M : ∀ v, v = L.val (fun _ => 0) → Masks L (rd m .la (q 1) ||| rd m .la (q 2)) v := fun v hv =>
          ⟨hv, Nat.or_lt_two_pow (hlt _ _ rfl) (hlt _ _ rfl), fun i hi => (testBit_or _ _ _).mpr <| by
            have hk23 : q 0 = 2 ∨ q 0 = 3 := by omega
            subst hL
            rcases hk23 with h | h <;> simp only [h, mkNode, Nat.reduceEqDiff, ite_false, ite_true, Lv.Occ] at hi <;>
              exact hi.imp ((ga (by omega)).all i) ((gb (by omega)).all i)⟩
        refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l => m' = m ∧
          l 3 = (q 0) * 2 ^ 62 + (q 1) * 2 ^ 31 + (q 2) ∧ (l 0 = (q 0) ∧ l 1 = (q 1) ∧ l 2 = (q 2)) ∧
          ∀ v, v = L.val (fun _ => 0) → Masks L (l 4) v) (wp_set ?_) ?_)))
        · locals
          exact ⟨trivial, w1, by simp, M⟩
        · rintro m l ⟨rfl, e1, ⟨i0, i1, i2⟩, e2⟩
          refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_when
            (fun h => wp_set ⟨rfl, e1, e2 _ ?_⟩) fun h => ⟨rfl, e1, e2 _ ?_⟩))))))
          all_goals
            locals
            have hk23 : (q 0) = 2 ∨ (q 0) = 3 := by omega
            have fa := (ga (by omega)).floor
            have fb := (gb (by omega)).floor
            simp only [i0, i1, i2, fa, fb, ← hL] at h ⊢
            rcases hk23 with h23 | h23 <;> simp only [h23, mkNode, Lv.val, Nat.max_def, Nat.reduceEqDiff, ite_true, ite_false] <;> grind
    · rintro m l ⟨rfl, e3, hM⟩
      exact keep_ok hI hk h1 ha hb hb' hL e3 hM

theorem lnode_ok (hI : LInv m) {k a b : Nat} (hk : k ≤ 3) (h1 : k = 1 → a + 1 < maxParam)
    (ha : k ≠ 1 → a < count m) (hb : 2 ≤ k → b < count m) (hb' : k < 2 → b = 0) :
    Runs n .lnode [k, a, b] m fun m' r => LStep m m' ∧ r < count m' ∧
      ∀ ν, (lev m' r).val ν = (mkNode k a (lev m a) (lev m b)).val ν := by
  have hpos := hI.pos
  obtain ⟨ha31, hb31⟩ := fields_lt hI h1 ha hb hb'
  obtain ⟨w1, w2, w3, w4, w5⟩ := word hk ha31 hb31
  refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun ⟨h2, h3⟩ => wp_set ?_) fun _ => ?_))))
  · simp only [wordE] at h2 h3 ⊢
    locals
    rw [w1] at *
    obtain ⟨g1, -, -, g4⟩ := hI.memo _ (h3 ▸ h2)
    rw [h3, w3, w4, w5] at g4
    exact ⟨.refl hI, g1, g4⟩
  · refine wp_seq (call_of (S := fun m' r => LStep m m' ∧ r < count m' ∧
      ∀ ν, (lev m' r).val ν = (mkNode k a (lev m a) (lev m b)).val ν)
      (fun j _ => lmake_ok (n := j) hI hk h1 ha hb hb') ?_)
    rintro m₁ r ⟨S, h2, h3⟩
    refine wp_seq (wp_stow fun z => wp_store ?_)
    simp only [wordE]
    locals
    rw [w1]
    generalize Nat.mod _ _ / 2 ^ 50 = i
    generalize hm : wr _ Col.ov i r = m₂
    have e : ∀ c j, c ≠ .lm → c ≠ .ov → c ≠ .lz → rd m₂ c j = rd m₁ c j := by
      subst hm; intro c j h1 h2 h3; simp [rd_wr, h1, h2, h3]
    have e' : ∀ j, j % 2 ^ 32 ≠ i % 2 ^ 32 → rd m₂ .lm j = rd m₁ .lm j ∧ rd m₂ .ov j = rd m₁ .ov j := by
      subst hm; intro j h; simp [rd_wr, h]
    have e₀ : ∀ j, j % 2 ^ 32 = i % 2 ^ 32 →
        rd m₂ .lm j = k * 2 ^ 62 + a * 2 ^ 31 + b ∧ rd m₂ .ov j = r := by
      have := S.inv.pos
      subst hm; intro j h
      simp only [rd_wr, h, and_true, reduceCtorEq, ite_true, ite_false, Col.size]; omega
    have hc : count m₂ = count m₁ := e _ _ (by decide) (by decide) (by decide)
    have hl : ∀ c, lev m₂ c = lev m₁ c := fun c => tr_congr fun i _ => e _ _ (by decide) (by decide) (by decide)
    have hc₁ := S.count
    refine ⟨⟨⟨hc ▸ S.inv.pos, fun c h => ?_, fun j => ?_, fun j hj => ?_⟩, by omega, fun c h => (hl c).trans (S.lev c h),
      fun c j h h' => (e c j (by rintro rfl; cases h) (by rintro rfl; cases h) (by rintro rfl; cases h)).trans (S.other c j h h')⟩,
      by omega, fun ν => by rw [hl, h3]⟩
    · exact (S.inv.good c (by omega)).of_eq (fun _ _ => e _ _ (by decide) (by decide) (by decide)) (e _ _ (by decide) (by decide) (by decide))
        (e _ _ (by decide) (by decide) (by decide))
    · rw [e _ _ (by decide) (by decide) (by decide), hc]; exact S.inv.slot j
    · by_cases hj' : j % 2 ^ 32 = i % 2 ^ 32
      · obtain ⟨e1, e2⟩ := e₀ j hj'
        rw [e1, e2]
        have : Memo m₁ (k * 2 ^ 62 + a * 2 ^ 31 + b) r := by
          refine ⟨h2, fun h => ?_, fun h => ?_, fun ν => ?_⟩ <;> rw [w3] at * <;> simp only [w4, w5]
          · exact Nat.lt_of_lt_of_le (ha h) hc₁
          · exact Nat.lt_of_lt_of_le (hb h) hc₁
          · rw [h3 ν]
            unfold mkNode
            by_cases k1 : k = 1
            · simp [k1]
            · rw [S.lev _ (ha k1)]
              by_cases k2 : 2 ≤ k
              · rw [S.lev _ (hb k2)]
              · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        exact this.of_step (Nat.le_of_eq hc.symm) fun c _ => hl c
      · rw [(e' j hj').1] at hj ⊢; rw [(e' j hj').2]
        exact (S.inv.memo j hj).of_step (Nat.le_of_eq hc.symm) fun c _ => hl c

end Soulgem.R.Levels
