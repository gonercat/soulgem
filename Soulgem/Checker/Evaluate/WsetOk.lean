module

public import Soulgem.Checker.Evaluate.SetsOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost}

theorem wset_ok : WsetSpec B (prog X) n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m G t tt hI ht
  have T := hI.terms t tt ht
  have t31 := T.id
  refine wp_ite (fun hw => wp_set ?_) fun hw => wp_seq (wp_set (wp_ite (fun ⟨h1, h2⟩ => wp_set ?_) fun _ => ?_))
  · evloc [wideE, Classical.not_not] at hw
    exact ⟨hI, .refl m, fun h => absurd hw (wide_iff.mpr h)⟩
  · have hi : t * k1 % 2 ^ 64 / 2 ^ 46 < setRows := by unfold setRows; omega
    evloc at h1 h2 ⊢
    refine ⟨hI, .refl m, fun _ => ?_⟩
    generalize t * k1 % 2 ^ 64 / 2 ^ 46 = i at *
    obtain ⟨h3, h4⟩ := hI.sets.2 i hi h2
    obtain ⟨h5, h6⟩ := h4 tt (by rw [h1]; exact ht)
    rw [h1] at h5 h6
    exact ⟨h6, by rw [setEnd, ite_eq_left h3]; exact h5⟩
  have hw : (rd m .mk t).testBit 30 := wide_iff.mp (by
    simpa only [wideE, Cnd.holds, Exp.eval, args, List.getD_cons_zero, Classical.not_not] using hw)
  generalize hrow : (Exp.shr 46 (.mul &0 #k1)).eval m (args [t]) = i
  have hi : i < setRows := by rw [← hrow]; evloc; unfold setRows; omega
  have hk := setLen_le (m := m) t
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₁ l₁ => Inv m₁ G B ∧ SetsOnly m m₁ ∧ l₁ 0 = t ∧
    l₁ 1 = i ∧ l₁ 2 = rd m .nd t ∧ l₁ 3 = setLen m t ∧ (rd m .nd t / 2 ^ 58 = 48 ∧ tt = .bvar (idxOf (rd m .nd t)) ∨
      rd m .nd t / 2 ^ 58 ≠ 48 ∧ PartSets m₁ G tt l₁)) ?_ ?_)))))
  · generalize hl : set (set _ 2 _) 3 _ = l
    obtain ⟨l0, l1, l2, l3⟩ : l 0 = t ∧ l 1 = i ∧ l 2 = rd m .nd t ∧ l 3 = setLen m t := by
      subst hl
      evloc [true_and]
      evloc at hrow
      exact lenE_eval (by evloc) hw
    refine wp_ite (fun h => wp_skip ?_) fun h => ?_ <;> evloc [wsetP.bvar, l2] at h
    · refine ⟨hI, .refl m, l0, l1, l2, l3, .inl ⟨h, ?_⟩⟩
      cases T.node with
      | bvar => rfl
      | _ => omega
    · refine wp_seq (parts_ok T l0 l2 h fun l' hp e => sets_ok ih hI hp fun m₁ l₁ I₁ S₁ e' hF => ?_)
      have g := fun y (hy : y < 4) => (e' y (by omega)).trans (e y hy)
      exact ⟨I₁, S₁, (g 0 (by decide)).trans l0, (g 1 (by decide)).trans l1, (g 2 (by decide)).trans l2,
        (g 3 (by decide)).trans l3, .inr ⟨h, hF⟩⟩
  rintro m₁ l₁ ⟨I₁, S₁, l0, l1, l2, l3, hF⟩
  have end' : ∀ l : Loc, l 11 = setEnd m₁ → (∀ y < 11, l y = l₁ y) → wp (prog X) (fun _ => True) n (
      need (&11 ⊞ &3 ≺ #(2 ^ 28)) ;;
      12 ≔ #0 ;; .loop (&12 ≺ &3) (wsetP.word ;; .store .xw (&11 ⊞ &12) &13 ;; 12 ≔ &12 ⊞ #1) ;;
      .store .xk #setRows (C 4) ;; .store .xs #setRows (&11 ⊞ &3) ;;
      .store .xt &1 &0 ;; .store .xk &1 (C 4) ;; .store .xs &1 &11 ;; 0 ≔ &11)
      (fun m' l => Inv m' G B ∧ SetsOnly m m' ∧ PartAt m' t tt (l 0)) m₁ l := by
    intro l hf hl
    have ff := setEnd_lt m₁
    have en : ∀ {x}, rd m₁ .nd x = rd m .nd x := S₁.same .nd (by decide) _
    refine wp_seq (wp_need fun hr => wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => (∀ c, c ≠ .xw → ∀ i, rd m' c i = rd m₁ c i) ∧
      (∀ i < setEnd m₁, rd m' .xw i = rd m₁ .xw i) ∧ l' 12 ≤ setLen m t ∧ l' 11 = setEnd m₁ ∧ (∀ y < 11, l' y = l₁ y) ∧
      ∀ j < l' 12, SetWord tt.reads j (rd m' .xw (setEnd m₁ + j))) ?_ ?_ ?_))))
    · evloc
      exact ⟨fun _ _ _ => trivial, fun _ _ => trivial, Nat.zero_le _, hf, fun y hy => by rw [ite_eq_right (by omega)]; exact hl y hy,
        fun j h => absurd h (Nat.not_lt_zero _)⟩
    all_goals
      evloc [hf, hl 3 (by decide), l3, show (setEnd m₁ + setLen m t) % 2 ^ 64 = setEnd m₁ + setLen m t by omega]
        at hr
    · rintro n' - m' l' ⟨q, w, a, e11, e, b⟩ h
      evloc [e 3 (by decide), l3] at h
      have fr : setEnd m' = setEnd m₁ := by
        unfold setEnd epoch; rw [q .xk (by decide), q .xs (by decide), q .gl (by decide)]
      have S' : SetsOnly m₁ m' := ⟨fun c hc => q c (by rintro rfl; simp at hc), Nat.le_of_eq fr.symm, w⟩
      have I' := (sets_inv I₁ S'.same (I₁.sets.above q w)).1
      refine wp_seq (word_ok (t := t) (tt := tt) I' (by rw [e 2 (by decide), l2, q .nd (by decide), en]) (by omega) ?_
        fun l'' e' b' => ?_)
      · rw [q .nd (by decide), en]
        exact hF.imp id (.imp id fun h => h.keep S' e)
      refine wp_seq (wp_store (wp_set ?_))
      have es : (setEnd m₁ + l' 12) % 2 ^ 64 = setEnd m₁ + l' 12 := by omega
      have e6 : (l' 12 + 1) % 2 ^ 64 = l' 12 + 1 := by omega
      evloc [e' 11 (by decide), e' 12 (by decide), e11, es, e6]
      refine ⟨fun c hc x => by rw [rd_wr, ite_eq_right (by simp [hc])]; exact q c hc x, fun x hx => ?_, h, trivial,
        fun y hy => ?_, fun j hj => ?_⟩
      · rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact w x hx
      · rw [ite_eq_right (by omega), e' y (by omega)]; exact e y hy
      · by_cases ej : j = l' 12
        · subst ej
          rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩, Nat.mod_eq_of_lt (show l'' 13 < Col.size .xw from b'.1)]; exact b'
        · rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact b j (by omega)
    · rintro m' l' ⟨q, w, a, e11, e, b⟩ h
      evloc [e 3 (by decide), l3] at h
      have fr : setEnd m' = setEnd m₁ := by
        unfold setEnd epoch; rw [q .xk (by decide), q .xs (by decide), q .gl (by decide)]
      have S' : SetsOnly m₁ m' := ⟨fun c hc => q c (by rintro rfl; simp at hc), Nat.le_of_eq fr.symm, w⟩
      have O' := I₁.sets.above q w
      have I' := (sets_inv I₁ S'.same O').1
      obtain ⟨E, he⟩ := I'.epoch
      have e1 := (I'.hist _ _ he).2.1
      repeat step
      generalize hm : wr _ .xs _ _ = mₑ
      have es : (setEnd m₁ + setLen m t) % 2 ^ 64 = setEnd m₁ + setLen m t := by omega
      have c4 : ∀ (m : Mem) c i v, c ≠ .gl → rd (wr m c i v) .gl 4 = rd m .gl 4 := fun m c i v h => rd_wr_col (Ne.symm h) ..
      evloc [e 0 (by decide), e 1 (by decide), e 3 (by decide), l0, l1, l3, e11, es,
        c4 _ _ _ _ (show Col.xk ≠ .gl by decide), c4 _ _ _ _ (show Col.xs ≠ .gl by decide),
        c4 _ _ _ _ (show Col.xt ≠ .gl by decide)] at hm
      obtain ⟨a1, a2, a3⟩ := row_ok (m' := mₑ) (tt := tt) O' e1 I'.ser fr.symm ht t31 (by omega) hi
        (by rw [S'.len, S₁.len]) (fun j hj => b j (by rw [S'.len, S₁.len] at hj; omega)) hm.symm
      evloc [e11]
      exact ⟨(sets_inv I' a1.same a3).1, (S₁.trans S').trans a1, a2⟩
  refine wp_seq (wp_set (wp_seq (wp_when (fun h => wp_set (end' _ ?_ fun y hy => ?_)) fun h => end' _ ?_ fun y hy => ?_))) <;>
    try simp only [set, show y ≠ 11 by omega, ite_false]
  all_goals
    evloc at h
    evloc [setEnd]
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

theorem wlow_ok {t : Nat} {tt : Tree} (hI : Inv m G B) (ht : G.term t = some tt) (hw : (rd m .mk t).testBit 30) :
    Runs (prog X) n .wlow [t] m fun m' r => Inv m' G B ∧ SetsOnly m m' ∧ r = lowest tt := by
  refine wp_seq (call_of (fun j _ => wset_ok m G t tt hI ht) fun m₁ a ⟨I₁, S₁, hp⟩ => ?_)
  rw [show rd m .mk t = rd m₁ .mk t from (S₁.same .mk (by decide) t).symm] at hw
  obtain ⟨hs, hf⟩ := hp hw
  have T := I₁.terms t tt ht
  have ff := setEnd_lt m₁
  have l0 : setLen m₁ t ≤ 1024 := setLen_le t
  have lp : 0 < setLen m₁ t := Nat.succ_pos _
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' l => m' = m₁ ∧ l 1 = a ∧ l 2 = setLen m₁ t ∧
    l 3 < setLen m₁ t ∧ l 4 = rd m₁ .xw (a + l 3) ∧ ∀ i < 64 * l 3, ¬ tt.reads i) ?_ ?_ ?_)))))))
  · refine ⟨rfl, rfl, ?_, lp, ?_, fun i h => absurd h (by simp [set, Exp.eval])⟩
    · simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
      exact lenE_eval (by evloc) hw
    · evloc [Nat.add_zero]
  · rintro n' - m' l ⟨rfl, l1, l2, h3, l4, hn⟩ ⟨c1, c2⟩
    evloc [l2] at c1 c2
    have e3 : (l 3 + 1) % 2 ^ 64 = l 3 + 1 := by omega
    rw [e3] at c2
    refine wp_seq (wp_set (wp_set ⟨rfl, l1, l2, ?_, ?_, fun i hi hr => ?_⟩))
    · evloc [e3]; exact c2
    · evloc [e3, l1, show (a + (l 3 + 1)) % 2 ^ 64 = a + (l 3 + 1) by omega]
    · evloc [e3] at hi
      by_cases h : i < 64 * l 3
      · exact hn i h hr
      · have := ((hs _ h3).2 (i - 64 * l 3) (by omega)).mpr (by rwa [Nat.add_sub_cancel' (by omega)])
        rw [← l4, c1] at this; simp at this
  · rintro m' l ⟨rfl, l1, l2, h3, l4, hn⟩ hc
    obtain ⟨b1, b2⟩ := hs _ h3
    refine wp_ite (fun h => wp_set ⟨I₁, S₁, ?_⟩) fun h => wp_set ⟨I₁, S₁, ?_⟩ <;>
      evloc at h hc <;> evloc
    · have none : ∀ i, ¬ tt.reads i := fun i hr => by
        have e3 : (l 3 + 1) % 2 ^ 64 = l 3 + 1 := by omega
        rw [e3, l2] at hc
        have h5 := (T.wide hw i hr).1
        by_cases h6 : i < 64 * l 3
        · exact hn i h6 hr
        · have : setLen m' t = rng m' t / 64 + 1 := rfl
          have := (b2 (i - 64 * l 3) (by omega)).mpr (by rwa [Nat.add_sub_cancel' (by omega)])
          rw [← l4, h] at this; simp at this
      rw [lowest, dite_eq_right (fun ⟨i, h, _⟩ => none i h)]
    · obtain ⟨c1, c2, c3⟩ := ctz_spec (a := l 4) (by rw [Nat.mod_eq_of_lt (l4 ▸ b1)]; exact h)
      rw [show (l 3 * 2 ^ 6 % 2 ^ 64 + ctz (l 4)) % 2 ^ 64 = 64 * l 3 + ctz (l 4) by omega]
      refine (lowest_eq ((b2 _ c2).mp (l4 ▸ c1)) fun i hi hr => ?_).symm
      by_cases h6 : i < 64 * l 3
      · exact hn i h6 hr
      · refine c3 (i - 64 * l 3) (by omega) (l4 ▸ (b2 _ (by omega)).mpr ?_)
        rwa [Nat.add_sub_cancel' (by omega)]

end Soulgem.R
