module

public import Soulgem.Checker.Equality.Spec

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] [Host B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G : Ghost}
  {l : Loc} {a b : Nat} {Q : Mem → Loc → Prop}

theorem st_wr (h : Inv m G B) {i x F : Nat} (h1 : vsp m ≤ i) (h2 : i < 2 ^ 32) :
    Step m G B (wr m .st i x) G F ∧ ∀ j < 2 ^ 32, rd (wr m .st i x) .st j = if j = i then x % 2 ^ 32 else rd m .st j := by
  have q : ∀ c, c ≠ .st → ∀ j, rd (wr m .st i x) c j = rd m c j := fun c hc j => rd_wr_col hc _ _ _ _
  obtain ⟨a1, a2⟩ := h.quiet (m' := wr m .st i x) (fun c _ h2 _ => q c h2) (fun i _ _ => q _ (by decide) _)
    (by rw [show vsp (wr m .st i x) = vsp m from q _ (by decide) _]; exact h.vsp)
  refine ⟨⟨a1, a2, fun j _ => q _ (by decide) _, fun j hj => rd_wr_ne _ _ _ ?_, q _ (by decide) _, q _ (by decide) _⟩, fun j hj => ?_⟩
  · have := h.vsp; omega
  · rw [rd_wr]; split
    · rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right]; rintro rfl; simp_all

theorem eqpush_ok (hP : Mine P) : Moves B P .eqpush := by
  intro m G as n hI
  refine hP.run ?_
  generalize args as = l
  refine (wp_ite (fun ⟨ia, ib⟩ => ?_) fun _ => wp_set ⟨G, .refl hI _⟩)
  refine wp_seq (wp_store (wp_seq (wp_store ?_)))
  ev
  generalize ea : l 0 = a at *
  generalize eb : l 1 = b at *
  have hv := hI.vsp
  rw [rd_wr_col (by decide)]
  obtain ⟨s1, e1⟩ := st_wr (F := border) hI (i := vsp m) (x := a) (Nat.le_refl _) (by omega)
  rw [show (rd m .gl 3 + 1) % 2 ^ 64 = vsp m + 1 by simp only [vsp] at *; omega, show rd m .gl 3 = vsp m from rfl]
  obtain ⟨s2, e2⟩ := st_wr (F := border) s1.inv (i := vsp m + 1) (x := b) (by rw [s1.vsp]; omega) (by omega)
  have S := s1.trans s2 (Nat.le_refl _)
  generalize wr (wr m _ _ _) _ _ _ = m₁ at *
  have := hI.is_lt ia; have := hI.is_lt ib
  have f1 : rd m₁ .st (vsp m) = a := by
    rw [e2 _ (by omega), ite_eq_right (by omega), e1 _ (by omega), ite_eq_left rfl]; exact Nat.mod_eq_of_lt (by omega)
  have f2 : rd m₁ .st (vsp m + 1) = b := by
    rw [e2 _ (by omega), ite_eq_left rfl]; exact Nat.mod_eq_of_lt (by omega)
  refine call_to (vs := [a, b, vsp m, 1]) (by evloc [ea, eb, ← S.vsp])
    (fun _ _ => eqgoal_ok (c := 1) (p := vsp m) hP S.inv (S.grow.is ia) (S.grow.is ib) (by omega)
      (fun i hi => ?_) fun h => ?_) fun m' _ h => ⟨G, S.trans (h.step _) (Nat.le_refl _)⟩
  · obtain rfl : i = 0 := by omega
    rw [Nat.mul_zero, Nat.add_zero, f1, f2]; exact ⟨S.grow.is ia, S.grow.is ib⟩
  · have := h 0 (by decide)
    rwa [Nat.mul_zero, Nat.add_zero, f1, f2] at this

theorem goalAt (hI : Inv m G B) (h : isGoal.holds m l) :
    Live m G B ∧ rd m .gl 64 = epoch m ∧ 0 < l 0 ∧ l 0 ≤ rd m .gl 67 ∧ (l 0 + 2 ^ 64 - 1) % 2 ^ 64 = l 0 - 1 ∧
      GoalOk m G B (l 0 - 1) ∧ l 0 - 1 + 1 = l 0 := by
  ev
  obtain ⟨h1, h2, h3⟩ := h
  have L := (Host.rows hI.tabs).live h1
  have := L.goals.1
  exact ⟨L, h1, h2, by omega, by omega, L.goals.2 _ (by omega), by omega⟩

theorem eqclose_ok (hP : Mine P) : Moves B P .eqclose := by
  intro m G as n hI
  refine hP.run ?_
  generalize args as = l
  refine (wp_ite (fun h => ?_) fun _ => wp_set ⟨G, .refl hI _⟩)
  obtain ⟨L, hc, k0, kg, ek, hg, e1⟩ := goalAt hI h
  clear h
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))))))
  ev
  generalize l 0 = k at *
  rw [ek]
  have g30 := L.goals.1
  generalize hm : wr m .gl 67 _ = m₁
  have w : Wrote m m₁ := by
    subst hm; exact (Wrote.refl m).wr (.inr ⟨rfl, (by decide : 64 ≤ 67), (by decide : 67 < 70)⟩)
  have g7 : rd m₁ .gl 67 = k - 1 := by
    subst hm; rw [rd_wr_same]; exact Nat.mod_eq_of_lt (show k - 1 < 2 ^ 64 by omega)
  have gg : ∀ i < 2 ^ 32, i ≠ 67 → rd m₁ .gl i = rd m .gl i := fun i h1 h2 => by
    subst hm; exact rd_wr_ne _ _ _ (by omega)
  have q : ∀ c, c ≠ .gl → ∀ i, rd m₁ c i = rd m c i := fun c hc i => by subst hm; exact rd_wr_col hc _ _ _ _
  have K := w.grow (G := G)
  have hI₁ : Inv m₁ G B := by
    refine hI.wrote w ⟨by rw [gg 64 (by decide) (by decide), w.ser]; exact (Host.rows hI.tabs).old, fun _ => ?_⟩
    have g5 := gg 65 (by decide) (by decide)
    refine ⟨g5 ▸ L.size, fun i hi => ?_, by omega, fun j hj => (L.goals.2 j (by omega)).fwd K hI.vals
      (fun _ _ _ => q _ (by decide) _) fun _ _ _ => q _ (by decide) _⟩
    rw [g5] at hi ⊢; rw [q _ (by decide)]; exact (L.rows i hi).fwd K hI.vals
  have S₁ : Step m G B m₁ G border := Kepts.step ⟨w, hI₁⟩ _
  have hg := hg.fwd K hI.vals (fun _ _ _ => q _ (by decide) _) fun _ _ _ => q _ (by decide) _
  have lt := hg.lt
  have pr := hg.pairs
  have ro := hg.row
  rw [e1] at lt pr ro
  have t32 : rd m₁ .ga k < 2 ^ 32 := rd_lt m₁ .ga k
  rw [← q .ga (by decide), ← q .ga (by decide), ← q .gp (by decide)]
  generalize rd m₁ .ga (k - 1) = t at *
  generalize rd m₁ .ga k = t' at *
  rw [show (t + 1) % 2 ^ 64 = t + 1 by omega]
  refine wp_loop (fun m' l => m' = m₁ ∧ l 2 = t' ∧ l 3 = rd m₁ .gp t ∧ t < l 4 ∧ l 4 ≤ t' ∧ (l 5 ≠ 0 →
    ∀ j, t < j → j < l 4 → EqV m₁ G B (rd m₁ .gp j / 2 ^ 32) (rd m₁ .gp j % 2 ^ 32))) ?_ ?_ ?_
  · exact ⟨rfl, rfl, rfl, Nat.lt_succ_self t, lt, fun _ j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  · rintro x - _ l₁ ⟨rfl, k2, k3, k4, k5, k6⟩ ⟨h7, h8⟩
    refine wp_seq (wp_set (wp_seq (call_of (fun _ _ => eqsame_ok hP hI₁ _ _) ?_)))
    rintro _ r ⟨rfl, hr⟩
    refine wp_set ?_
    ev
    rw [show (l₁ 4 + 1) % 2 ^ 64 = l₁ 4 + 1 by omega]
    refine ⟨k2, k3, by omega, by omega, fun h0 j h1 h2 => ?_⟩
    by_cases e : j = l₁ 4
    · rw [e]; exact (hr h0).2.2
    · exact k6 h8 j h1 (by omega)
  · rintro _ l₁ ⟨rfl, k2, k3, k4, k5, k6⟩ hx
    refine wp_ite (fun _ => wp_set ⟨G, S₁⟩) fun h5 => ?_
    ev
    have : l₁ 4 = t' := by omega
    refine call_of (fun _ _ => eqrow_ok hP hI₁ (.inr ?_)) fun m' _ h => ⟨G, S₁.trans (h.step _) (Nat.le_refl _)⟩
    ev
    rw [k3]
    exact ⟨(pr t (Nat.le_refl _) lt).1, (pr t (Nat.le_refl _) lt).2, ro fun j h1 h2 => k6 h5 j h1 (by omega)⟩

theorem eqgo_ok (hP : Mine P) (hB : Beyond B P) : Moves B P .eqgo := by
  intro m G as n hI
  refine hP.run ?_
  generalize args as = l
  refine (wp_ite (fun ⟨h, hs⟩ => ?_) fun _ => wp_set ⟨G, .refl hI _⟩)
  obtain ⟨L, hc, k0, kg, ek, hg, e1⟩ := goalAt hI h
  clear h
  refine wp_seq (wp_set (wp_ite (fun h3 => ?_) fun _ => wp_set ⟨G, .refl hI _⟩))
  refine wp_seq (wp_set (wp_seq ?_))
  ev
  generalize e0 : l 0 = k at *
  generalize es : l 1 = s at *
  generalize eh : l 2 = how at *
  rw [ek] at h3 ⊢
  have t32 : rd m .ga k < 2 ^ 32 := rd_lt m .ga k
  have t33 : rd m .ga (k - 1) < 2 ^ 32 := rd_lt m .ga (k - 1)
  have lt := hg.lt; rw [e1] at lt
  rw [show (rd m .ga (k - 1) + 1) % 2 ^ 64 = rd m .ga (k - 1) + 1 by omega] at *
  have pr := hg.pairs (rd m .ga (k - 1) + 1) (Nat.le_succ _) (e1 ▸ h3)
  have w64 : rd m .gp (rd m .ga (k - 1) + 1) < 2 ^ 64 := rd_lt m .gp _
  generalize ew : rd m .gp (rd m .ga (k - 1) + 1) = w at *
  generalize et : rd m .ga (k - 1) = t at *
  refine wp_mono (Q' := fun m' l => m = m' ∧ l 0 = k ∧ l 1 = s ∧ l 2 = how ∧ l 3 = t + 1 ∧ l 4 = w ∧
    l 5 = if s = 0 then w / 2 ^ 32 else w % 2 ^ 32) ?_ ?_
  · refine wp_ite (fun h => wp_set ?_) fun h => wp_set ?_ <;> ev <;> rw [es] at h <;> simp only [h, e0, es, eh, and_self, true_and, ite_true, ite_false]
  rintro _ l₁ ⟨rfl, k0', k1, k2, k3, k4, k5⟩
  have iv : Is m (l₁ 5) := by rw [k5]; split; exacts [pr.1, pr.2]
  refine wp_seq (call_of (fun j _ => by
    simpa only [Exp.eval, List.map_cons, List.map_nil] using hB.reduct j m G (l₁ 5) (l₁ 2) hI iv) ?_)
  rintro m₁ r ⟨G₁, S, T, hr⟩
  refine wp_seq (wp_mono (Q' := fun m' _ => Step m₁ G₁ B m' G₁ border) ?_ fun m' l h => wp_set ⟨G₁, S.trans h (Nat.le_refl _)⟩)
  refine wp_when (fun h0 => ?_) fun _ => .refl S.inv _
  ev
  have K := S.grow
  obtain ⟨ir, hr⟩ := hr.red h0 (K.kind iv)
  have rlt := S.inv.is_lt ir
  have iv₁ := K.is iv
  have e5 := T.1
  have hc₁ : rd m₁ .gl 64 = epoch m₁ := (T.2 64 (by decide) (by decide)).trans (hc.trans S.epoch.symm)
  have L₁ := (Host.rows S.inv.tabs).live hc₁
  have hg₁ := hg.fwd K hI.vals (fun _ _ _ => e5 _ (by decide) _) fun _ _ _ => e5 _ (by decide) _
  have ea : ∀ i, rd m₁ .ga i = rd m .ga i := e5 _ (by decide)
  have ep : ∀ i, rd m₁ .gp i = rd m .gp i := e5 _ (by decide)
  have eg := T.2 67 (by decide) (by decide)
  refine wp_seq (wp_mono (Q' := fun m' l => m₁ = m' ∧ l 3 = t + 1 ∧ l 4 < 2 ^ 64 ∧ Pair m₁ (l 4) ∧
    (EqV m₁ G₁ B (l 4 / 2 ^ 32) (l 4 % 2 ^ 32) → EqV m₁ G₁ B (w / 2 ^ 32) (w % 2 ^ 32))) ?_ ?_)
  · refine wp_ite (fun h => wp_set ?_) fun h => wp_set ?_ <;> ev <;> rw [k1] at h <;> rw [k4]
    · have ce := cell_eval (s := r) (v := w % 2 ^ 32) (by omega) (Nat.mod_lt _ (by decide))
      rw [k5, ite_eq_left h] at hr
      rw [ce.1, ce.2.1, ce.2.2.1, Pair, ce.2.1, ce.2.2.1]
      exact ⟨k3, ce.2.2.2, ⟨ir, K.is pr.2⟩, fun e => e.red hr⟩
    · have ce := cell_eval (s := w / 2 ^ 32) (v := r) (by omega) (by omega)
      rw [k5, ite_eq_right h] at hr
      rw [ce.1, ce.2.1, ce.2.2.1, Pair, ce.2.1, ce.2.2.1]
      exact ⟨k3, ce.2.2.2, ⟨K.is pr.1, ir⟩, fun e => (e.symm.red hr).symm⟩
  rintro _ l₂ ⟨rfl, j3, j4, j5, j6⟩
  refine wp_store ?_
  ev
  rw [j3]
  generalize hm : wr m₁ .gp _ _ = m₂
  have wt : Wrote m₁ m₂ := by subst hm; exact (Wrote.refl _).wr (.inl (by decide))
  have K₂ := wt.grow (G := G₁)
  have q : ∀ c, c ≠ .gp → ∀ i, rd m₂ c i = rd m₁ c i := fun c hc i => by subst hm; exact rd_wr_col hc _ _ _ _
  have p1 : rd m₂ .gp (t + 1) = l₂ 4 := by subst hm; rw [rd_wr_same]; exact Nat.mod_eq_of_lt j4
  have p2 : ∀ i < 2 ^ 32, i ≠ t + 1 → rd m₂ .gp i = rd m₁ .gp i := fun i h1 h2 => by
    subst hm; exact rd_wr_ne _ _ _ (by omega)
  have eg' := q .gl (by decide)
  have V := S.inv.vals
  refine Kepts.step ⟨wt, S.inv.wrote wt ⟨by rw [eg', wt.ser]; exact (Host.rows S.inv.tabs).old, fun _ => ⟨by rw [eg']; exact L₁.size,
    fun i hi => ?_, by rw [eg']; exact L₁.goals.1, fun j hj => ?_⟩⟩⟩ _
  · rw [eg'] at hi ⊢; rw [q _ (by decide)]; exact (L₁.rows i hi).fwd K₂ V
  rw [eg', eg] at hj
  have a2 : ∀ i, rd m₂ .ga i = rd m .ga i := fun i => (q _ (by decide) i).trans (ea i)
  by_cases e : j = k - 1
  · subst e
    have lt₁ := hg₁.lt; have pr₁ := hg₁.pairs; have ro₁ := hg₁.row
    rw [e1, ea, ea, et] at lt₁ pr₁ ro₁
    refine ⟨by rw [a2, a2, e1, et]; omega, fun j h1 h2 => ?_, fun h9 => ?_⟩
    · rw [a2, et] at h1; rw [a2, e1] at h2
      by_cases e : j = t + 1
      · unfold Pair; rw [e, p1]; exact ⟨K₂.is j5.1, K₂.is j5.2⟩
      · unfold Pair; rw [p2 j (by omega) e]
        have := pr₁ j h1 h2; exact ⟨K₂.is this.1, K₂.is this.2⟩
    · rw [a2, et, p2 t (by omega) (by omega)]
      have p0 := pr₁ t (Nat.le_refl _) (by omega)
      refine (ro₁ fun j h1 h2 => ?_).fwd K₂ V p0.1 p0.2
      have := h9 j (by rw [a2, et]; exact h1) (by rw [a2, e1]; exact h2)
      by_cases e : j = t + 1
      · rw [e, p1] at this; rw [e, ep, ew]; exact j6 (this.back K₂ V j5.1 j5.2)
      · rw [p2 j (by omega) e] at this
        have p3 := pr₁ j (by omega) h2
        exact this.back K₂ V p3.1 p3.2
  · refine (L₁.goals.2 j (by omega)).fwd K₂ V (fun _ _ _ => q _ (by decide) _) fun i h0 hi => p2 i ?_ ?_
    · have : rd m₁ .ga (j + 1) < 2 ^ 32 := rd_lt m₁ .ga _
      omega
    · rintro rfl
      rcases Nat.lt_or_gt_of_ne e with e | e
      · have := L₁.mono (k := j + 1) (j := k - 1) (by omega) (by omega)
        rw [ea (k - 1), et] at this; omega
      · have := L₁.mono (k := k) (j := j) (by omega) (by omega)
        rw [ea k] at this; omega

end Soulgem.R
