module

public import Soulgem.Checker.Levels.List

@[expose] public section

namespace Soulgem.R.Levels

variable {n : Nat} {m m' : Mem} {I l r o : Nat}

theorem dw_cut (l j : Nat) : rd m .dw (l % 2 ^ 32 + j) = rd m .dw (l + j) := by unfold rd; congr 2; omega

theorem levmiss_ok (h : Lists m) {s w : Nat} (hw : w = (l * 2 ^ 32 % 2 ^ 64 + I) % 2 ^ 64) :
    Runs n .levmiss [l, I, w, s] m fun m' r => Ext m m' ∧ Lists m' ∧ Made m' r ∧
    (l < 2 ^ 32 → I < 2 ^ 32 → Reads m' I l r) := by
  unfold Runs
  generalize ha : args [l, I, w, s] = a at *
  obtain ⟨a0, a1, a2, a3⟩ : a 0 = l ∧ a 1 = I ∧ a 2 = w ∧ a 3 = s := by subst ha; exact ⟨rfl, rfl, rfl, rfl⟩
  clear ha
  subst a0; subst a1; subst a2
  refine wp_seq (wp_need fun h1 => wp_seq (wp_set (wp_seq ?_)))
  have hd : rd m .dw (a 0) < 2 ^ 32 := rd_lt m .dw _
  locals
  generalize hv : set _ 4 _ = v
  have v0 : v 0 = a 0 := by subst hv; rfl
  have v1 : v 1 = a 1 := by subst hv; rfl
  have v4 : v 4 = rd m .dw (a 0) := by subst hv; rfl
  have v2 : v 2 = (a 0 * 2 ^ 32 % 2 ^ 64 + a 1) % 2 ^ 64 := by
    subst hv; simp only [set, Nat.reduceEqDiff, ite_true, ite_false]; exact hw
  clear hv
  refine wp_mono (put_ok h v4 hd (Q := fun j L => (∀ i, (flev m (rd m .dw (a 0 + (j + 1)))).Occ i → Has m (a 1) i) ∧
    ∀ ν μ, Env m (a 1) ν μ → L.val ν = (flev m (rd m .dw (a 0 + (j + 1)))).val μ) ?_) ?_
  · intro k _ m₁ w e h₁ w4 w6 w6'
    refine wp_seq (wp_set (wp_seq (wp_need fun h2 => ?_)))
    have ac : rd m .dw ((a 0 + w 6) % 2 ^ 64) = rd m .dw (a 0 + w 6) := by unfold rd; congr 2; omega
    locals
    rw [w4 0 (by decide), v0, e.dw, ac] at h2 ⊢
    have hI₁ : a 1 < ninst m₁ := Nat.lt_of_lt_of_le h1 e.few
    refine call_of (S := fun m' r => LStep m₁ m' ∧ r < count m' ∧
      (∀ i, (flev m₁ (rd m .dw (a 0 + w 6))).Occ i → Has m₁ (a 1) i) ∧
      ∀ ν μ, Env m₁ (a 1) ν μ → (lev m' r).val ν = (flev m₁ (rd m .dw (a 0 + w 6))).val μ) (fun j _ => ?_) ?_
    · locals
      rw [w4 1 (by decide), v1]; exact linst_ok h₁.lev h₁.file (h₁.instOk hI₁) h2
    rintro m₂ r ⟨S, hr₂, ho, hv⟩
    simp only [set, ite_true, show w 6 - 1 + 1 = w 6 by omega]
    refine ⟨S, hr₂, ⟨by simpa only [e.flev, e.has h1] using ho, fun ν μ hE => ?_⟩, fun i hi => ?_⟩
    · rw [hv ν μ ((e.env h h1).mpr hE), e.flev]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rintro m₂ x ⟨x4, e, h₂, x1, x2⟩
  have hI32 : a 1 < 2 ^ 32 := Nat.lt_of_lt_of_le h1 h.few.2
  have e₁ : a 1 < ninst m₂ := Nat.lt_of_lt_of_le h1 e.few
  refine wp_seq (wp_stow fun z => wp_seq (wp_store (wp_set ?_)))
  have y2 : x 2 = a 0 % 2 ^ 32 * 2 ^ 32 + a 1 := by rw [x4 2 (by decide), v2]; omega
  locals
  rw [y2]
  have R₂ : Reads m₂ (a 1) (a 0) (x 10) := by
    refine ⟨by rw [x2.count, e.dw], fun j hj => ?_, fun ν μ hE j hj => ?_⟩ <;> rw [e.dw] at hj ⊢ <;>
      obtain ⟨h5, h6, h7⟩ := x2.lev j hj
    · simpa only [e.flev, e.has h1] using h6
    · rw [e.flev]; exact h7 ν μ ((e.env h h1).mp hE)
  have x32 : x 10 < 2 ^ 32 := by have := (h₂.made _ x1).1; have := h₂.room.2; simp only [maxRoom] at this; omega
  obtain ⟨e₀, h₀⟩ := h₂.marked z 1
  obtain ⟨e₃, h₃⟩ := h₀.remember (s := x 3) (w := a 0 % 2 ^ 32 * 2 ^ 32 + a 1) (r := x 10) (by omega) x32
    ⟨e₀.made _ x1, by rw [show (a 0 % 2 ^ 32 * 2 ^ 32 + a 1) % 2 ^ 32 = a 1 by omega]; exact Nat.lt_of_lt_of_le e₁ e₀.few, by
      rw [show (a 0 % 2 ^ 32 * 2 ^ 32 + a 1) % 2 ^ 32 = a 1 by omega,
        show (a 0 % 2 ^ 32 * 2 ^ 32 + a 1) / 2 ^ 32 = a 0 % 2 ^ 32 by omega]
      exact (e₀.reads h₂ e₁ (h₂.made _ x1) R₂).cut⟩
  exact ⟨e.trans (e₀.trans e₃), h₃, (e₀.trans e₃).made _ x1, fun _ _ => (e₀.trans e₃).reads h₂ e₁ (h₂.made _ x1) R₂⟩

theorem levels_ok (h : Lists m) (as : List Nat) (a0 : args as 0 = l) (a1 : args as 1 = I) :
    Runs n .levels as m fun m' r => Ext m m' ∧ Lists m' ∧ Made m' r ∧
    (l < 2 ^ 32 → I < 2 ^ 32 → Reads m' I l r) := by
  unfold Runs
  generalize args as = a at *
  subst a0; subst a1
  refine wp_ite (fun h2 => wp_set ?_) fun _ => wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun ⟨h1, h2⟩ => wp_set ?_) fun h0 => ?_))))
  · locals
    exact ⟨.refl _, h, .inl rfl, fun _ _ => ⟨h.nil.trans h2.symm, fun j hj => by omega, fun _ _ _ j hj => by omega⟩⟩
  · locals
    generalize Nat.mod _ _ / 2 ^ 52 = s at *
    rw [← h2] at h1
    obtain ⟨a1, a2, a3⟩ := h.memo _ h1
    refine ⟨.refl _, h, a1, fun hl hI => ?_⟩
    rw [h2] at a2 a3
    rw [show (a 0 * 2 ^ 32 % 2 ^ 64 + a 1) % 2 ^ 64 = a 0 * 2 ^ 32 + a 1 by omega] at a2 a3
    rw [show (a 0 * 2 ^ 32 + a 1) % 2 ^ 32 = a 1 by omega] at a2 a3
    rw [show (a 0 * 2 ^ 32 + a 1) / 2 ^ 32 = a 0 by omega] at a3
    exact a3
  · clear h0
    refine call_of (fun j _ => ?_) fun _ _ h => h
    locals
    exact levmiss_ok h rfl

structure Of (m : Mem) (o r I : Nat) : Prop where
  lt : I < ninst m
  count : icount m I = rd m .dw o
  row : ∀ j, 0 < j → j ≤ rd m .dw o → iname m I j = rd m .dw (o + j) ∧ ilev m I j = rd m .li (r + j)

theorem Lists.add (h : Lists m) {s : Nat} (hf : ninst m < maxInst) (hr : Made m r) (hc : rd m .li r = rd m .dw o) :
    let m' := wr (wr (wr (wr m .lj s (ninst m)) .ip (ninst m) o) .il (ninst m) r) .gl 34 (ninst m + 1)
    Ext m m' ∧ Lists m' ∧ Of m' o r (ninst m) := by
  intro m'
  simp only [maxInst] at hf
  have r32 : r < 2 ^ 32 := by have := (h.made _ hr).1; have := h.room.2; simp only [maxRoom] at this; omega
  have q : ∀ c j, c ∉ [Col.ip, .il, .lj, .gl] → rd m' c j = rd m c j := fun c j h1 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1; simp [m', rd_wr, h1]
  have g : ∀ j, j % 2 ^ 32 ≠ 34 → rd m' .gl j = rd m .gl j := fun j h1 => by
    simp only [m', rd_wr, true_and, reduceCtorEq, false_and, ite_false]; rw [ite_eq_right (by omega)]
  have gn : ninst m' = ninst m + 1 :=
    (rd_wr_same _ _ _ _).trans (Nat.mod_eq_of_lt (show ninst m + 1 < 2 ^ 64 by omega))
  have p : ∀ j, rd m' .ip j = if j % 2 ^ 32 = ninst m % 2 ^ 32 then o % 2 ^ 32 else rd m .ip j := fun j => by
    simp only [m', rd_wr, reduceCtorEq, false_and, ite_false, true_and, Col.size]
  have p' : ∀ j, rd m' .il j = if j % 2 ^ 32 = ninst m % 2 ^ 32 then r else rd m .il j := fun j => by
    simp only [m', rd_wr, reduceCtorEq, false_and, ite_false, true_and, Col.size, Nat.mod_eq_of_lt r32]
  have x : ∀ j, rd m' .lj j = if j % 2 ^ 32 = s % 2 ^ 32 then ninst m else rd m .lj j := fun j => by
    simp only [m', rd_wr, reduceCtorEq, false_and, ite_false, true_and, Col.size]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rfl
  obtain ⟨hl, l⟩ := h.lev.of_eq (m' := m') (fun c j hc => q c j (by revert hc; cases c <;> decide)) (g _ (by decide))
  have e : Ext m m' := {
    count := Nat.le_of_eq (g 32 (by decide)).symm
    lev := fun c _ => l c
    next := Nat.le_of_eq (g 33 (by decide)).symm
    made := fun r hr => hr.imp id fun ⟨j, h'⟩ => ⟨j, (q _ _ (by decide)).trans h'⟩
    cell := fun j _ => q _ _ (by decide)
    few := by omega
    row := fun I hI => by rw [p, p', ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
    other := fun c j hc hg => by
      by_cases h : c = .gl
      · subst h; exact g j (by have := hg rfl; omega)
      · exact q c j (by revert hc h; cases c <;> decide) }
  have O : Of m' o r (ninst m) := by
    refine ⟨by omega, ?_, fun j h1 h2 => ⟨?_, ?_⟩⟩
    · rw [icount, p, ite_eq_left rfl]; exact dw_cut o 0
    · rw [iname, p, ite_eq_left rfl]; exact dw_cut o j
    · rw [ilev, p', ite_eq_left rfl]
  refine ⟨e, e.lists h hl ?_ (by omega) (fun i => ?_) (fun I hI => ?_) (fun i => .inl (q _ _ (by decide)))
    fun i => .inl ⟨q _ _ (by decide), q _ _ (by decide)⟩, O⟩
  · rw [show next m' = next m from g 33 (by decide)]; exact h.room.2
  · rw [x, gn]; have := h.slot i; split <;> omega
  · by_cases hI' : I = ninst m
    · subst hI'
      refine .inr ⟨by rw [p', ite_eq_left rfl]; exact e.made _ hr, ?_⟩
      rw [O.count, p', ite_eq_left rfl, q _ _ (by decide), e.dw, hc]
    · exact .inl (by omega)

theorem inst_ok (h : Lists m) (as : List Nat) (a0 : args as 0 = o) (a1 : args as 1 = r) (hr : Made m r) :
    Runs n .inst as m fun m' I => Ext m m' ∧ Lists m' ∧ rd m .li r = rd m .dw o ∧ Of m' o r I := by
  unfold Runs
  generalize args as = a at *
  refine wp_seq (wp_must fun h1 => ?_)
  evloc [a0, a1] at h1
  refine wp_ite (fun h2 => wp_set ?_) fun h2 => ?_ <;> evloc [a1] at h2
  · evloc
    exact ⟨.refl _, h, h1.symm, h.few.1, by rw [h.one, h1, h2], fun j h3 h4 => by omega⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' v => v 0 = o ∧ v 1 = r ∧ (v 3 = 0 ∧ m' = m ∨
    v 3 ≠ 0 ∧ Ext m m' ∧ Lists m' ∧ Of m' o r (v 3))) ?_ ?_ ?_)))))
  · evloc
    exact ⟨a0, a1, .inl ⟨trivial, trivial⟩⟩
  · rintro k - m₁ v ⟨v0, v1, h3⟩ hc
    evloc at hc
    obtain ⟨-, rfl⟩ := h3.resolve_right fun h => h.1 hc
    have hf := h.few
    refine wp_seq (wp_set (wp_ite (fun h4 => ?_) fun h4 => wp_ite (fun h5 => wp_set ?_) fun h5 => wp_set ?_))
    · refine wp_seq (wp_set (wp_seq (wp_need fun h5 => ?_)))
      refine wp_seq (wp_stow fun z => wp_seq (wp_store (wp_seq (wp_store (wp_store ?_)))))
      locals
      rw [v0, v1, Nat.mod_eq_of_lt (show ninst m₁ + 1 < 2 ^ 64 by omega)]
      obtain ⟨e₀, h₀⟩ := h.marked z 1
      have p : ∀ c i, c ≠ .lz → rd (wr m₁ .lz z 1) c i = rd m₁ c i := fun c i hc => rd_wr_col hc _ _ _ _
      obtain ⟨b1, b2, b3⟩ := h₀.add (s := v 2) (o := o) (by rw [ninst, p _ _ (by decide)]; exact h5) (e₀.made _ hr) (by rw [p _ _ (by decide), p _ _ (by decide)]; exact h1.symm)
      rw [ninst, p _ _ (by decide)] at b1 b2 b3
      exact ⟨rfl, rfl, .inr ⟨Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hf.1), e₀.trans b1, b2, b3⟩⟩
    · locals
      rw [v0, v1] at h5
      refine ⟨v0, v1, .inr ⟨h4, .refl _, h, h.slot _, by rw [icount, h5.1], fun j _ _ => ?_⟩⟩
      rw [iname, ilev, h5.1, h5.2]; exact ⟨rfl, rfl⟩
    · locals
      exact ⟨v0, v1, .inl ⟨hc, trivial⟩⟩
  · rintro m₁ v ⟨v0, v1, h3⟩ hc
    evloc at hc
    obtain ⟨-, b1, b2, b3⟩ := h3.resolve_left fun h => hc h.1
    refine wp_set ?_
    evloc
    exact ⟨b1, b2, h1.symm, b3⟩

theorem self_ok (h : Lists m) (as : List Nat) (a0 : args as 0 = o) :
    Runs n .self as m fun m' I => Ext m m' ∧ Lists m' ∧ rd m .dw o < maxParam ∧
      (∀ i j, 0 < i → i < j → j ≤ rd m .dw o → rd m .dw (o + i) ≠ rd m .dw (o + j)) ∧ ∃ r, Of m' o r I ∧
        ∀ j < rd m .dw o, rd m' .li (r + (j + 1)) < count m' ∧ ∀ ν, (lev m' (rd m' .li (r + (j + 1)))).val ν = ν j := by
  unfold Runs
  generalize args as = a at *
  have hd : rd m .dw o < 2 ^ 32 := rd_lt m .dw _
  have ac : ∀ j, rd m .dw ((o + j) % 2 ^ 64) = rd m .dw (o + j) := fun j => by unfold rd; congr 2; omega
  refine wp_seq (wp_set (wp_seq (wp_need fun h1 => wp_seq (wp_set (wp_seq (wp_loop (fun m' v => m' = m ∧ v 0 = o ∧
    v 4 = rd m .dw o ∧ v 1 ≤ rd m .dw o ∧ ∀ i j, 0 < i → i ≤ v 1 → i < j → j ≤ rd m .dw o →
      rd m .dw (o + i) ≠ rd m .dw (o + j)) ?_ ?_ ?_))))))
  · locals
    exact ⟨trivial, a0, by rw [a0], Nat.zero_le _, fun i j h1 h2 => by omega⟩
  · rintro k - m₁ v ⟨rfl, v0, v4, v1, hv⟩ hc
    evloc [v4] at hc
    refine wp_seq (wp_set (wp_seq (wp_set (wp_loop (fun m' w => m' = m₁ ∧ w 0 = o ∧ w 4 = rd m₁ .dw o ∧
      w 1 = v 1 + 1 ∧ w 2 ≤ rd m₁ .dw o ∧ ∀ j, w 1 < j → j ≤ w 2 → rd m₁ .dw (o + (v 1 + 1)) ≠ rd m₁ .dw (o + j)) ?_ ?_ ?_))))
    · locals
      rw [Nat.mod_eq_of_lt (show v 1 + 1 < 2 ^ 64 by omega)]
      exact ⟨trivial, v0, v4, rfl, by omega, fun j h1 h2 => by omega⟩
    · rintro k' - m₂ w ⟨rfl, w0, w4, w1, w2, hw⟩ hc'
      evloc [w4] at hc'
      refine wp_seq (wp_set (wp_must fun h2 => ?_))
      locals
      rw [Nat.mod_eq_of_lt (show w 2 + 1 < 2 ^ 64 by omega)] at h2 ⊢
      rw [w0, w1, ac, ac] at h2
      refine ⟨trivial, w0, w4, w1, by omega, fun j h3 h4 => ?_⟩
      by_cases hj : j = w 2 + 1
      · rw [hj]; exact h2
      · exact hw j h3 (by omega)
    · rintro m₂ w ⟨rfl, w0, w4, w1, w2, hw⟩ hc'
      evloc [w4] at hc'
      refine ⟨rfl, w0, w4, by omega, fun i j h1 h2 h3 h4 => ?_⟩
      by_cases hi : i = v 1 + 1
      · rw [hi]; exact hw j (by omega) (by omega)
      · exact hv i j h1 (by omega) h3 h4
  · rintro m₁ v ⟨rfl, v0, v4, v1, hv⟩ hc
    evloc [v4] at hc
    locals
    rw [a0] at h1
    have hv : ∀ i j, 0 < i → i < j → j ≤ rd m₁ .dw o → rd m₁ .dw (o + i) ≠ rd m₁ .dw (o + j) :=
      fun i j h2 h3 h4 => hv i j h2 (by omega) h3 h4
    refine wp_ite (fun h2 => wp_set ?_) fun h2 => wp_seq ?_ <;> evloc [v4] at h2
    · evloc
      exact ⟨.refl _, h, by omega, hv, 0, ⟨h.few.1, by rw [h.one, h2], fun j h3 h4 => by omega⟩, fun j hj => by omega⟩
    refine wp_mono (put_ok h v4 hd (Q := fun j L => ∀ ν, L.val ν = ν j) ?_) ?_
    · intro k _ m₂ w e h₂ w4 w6 w6'
      refine call_of (S := fun m' r => LStep m₂ m' ∧ r < count m' ∧
        ∀ ν, (lev m' r).val ν = (mkNode 1 (w 6 - 1) (lev m₂ (w 6 - 1)) (lev m₂ 0)).val ν) (fun j _ => ?_) ?_
      · evloc
        rw [show (w 6 + 2 ^ 64 - 1) % 2 ^ 64 = w 6 - 1 by omega]
        exact lnode_ok h₂.lev (by decide) (fun _ => by omega) (by simp) (by simp) (fun _ => rfl)
      · rintro m₃ r ⟨S, hr₃, hv⟩
        simp only [set, ite_true]
        exact ⟨S, hr₃, hv, fun i hi => ite_eq_right (by omega)⟩
    rintro m₂ x ⟨x4, e, h₂, x1, x2⟩
    refine call_of (fun j _ => inst_ok (o := o) (r := x 10) h₂ _ ((x4 0 (by decide)).trans v0) rfl x1) ?_
    rintro m₃ I ⟨e₃, h₃, -, O⟩
    simp only [set, ite_true]
    refine ⟨e.trans e₃, h₃, by omega, hv, x 10, O, fun j hj => ?_⟩
    obtain ⟨-, e4, h4, h5⟩ := e₃.entry (h₂.made _ x1)
    have hj' : j < rd m₂ .li (x 10) := by rw [x2.count]; exact hj
    obtain ⟨e5, e6⟩ := e4 j hj'
    rw [e5, e6]
    exact ⟨Nat.lt_of_lt_of_le (x2.lev j hj).1 e₃.count, (x2.lev j hj).2⟩

theorem start_lists (h : count m = 1) (h1 : next m = 1) (h2 : ninst m = 2) (hd : rd m .dw 0 = 0)
    (h0 : ∀ c ∈ [Col.ln, .la, .lh, .lo, .lm, .li, .lx, .lk, .ip, .il, .lj], ∀ i, rd m c i = 0)
    (hf : FileOk m (nfile m)) : Lists m where
  lev := start_ok h fun c hc => h0 c (by revert c; decide)
  file := hf
  room := by rw [h1]; decide
  few := by rw [h2]; decide
  one := by rw [icount, h0 .ip (by decide)]; exact hd
  slot i := by rw [h0 _ (by decide), h2]; decide
  nil := h0 _ (by decide) _
  made r hr := by
    have : r = 0 := hr.elim id fun ⟨i, h⟩ => h.symm.trans (h0 _ (by decide) i)
    subst this
    refine ⟨?_, fun j hj => ?_⟩
    · rw [h0 _ (by decide), h1]; decide
    · rw [h0 _ (by decide)] at hj; omega
  inst I hI := ⟨.inl (h0 _ (by decide) _), by rw [icount, h0 .li (by decide), h0 .ip (by decide)]; exact hd.symm⟩
  memo i hi := absurd (h0 _ (by decide) i) hi

end Soulgem.R.Levels
