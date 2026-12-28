module

public import Soulgem.Checker.Equality.State

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] [Host B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G : Ghost}
  {l : Loc} {a b : Nat} {Q : Mem → Loc → Prop}

def Mine (P : Fn → Stmt) : Prop := ∀ f ∈ [Fn.eqstart, .eqsame, .eqgrow, .eqrow, .eqgoal, .eqpush, .eqclose, .eqgo, .eqcong,
  .dom, .cod, .isproof, .eqfun, .eqproof, .eqbind, .eqext, .eqstruct, .eqone], P f = eqProg P f

theorem Mine.run (h : Mine P) {f : Fn} {as : List Nat} {R : Mem → Nat → Prop}
    (hr : wp P (fun _ => True) n (eqProg P f) (fun m l => R m (l 0)) m (args as))
    (hf : f ∈ [Fn.eqstart, .eqsame, .eqgrow, .eqrow, .eqgoal, .eqpush, .eqclose, .eqgo, .eqcong,
      .dom, .cod, .isproof, .eqfun, .eqproof, .eqbind, .eqext, .eqstruct, .eqone] := by decide) : Runs P n f as m R := by
  unfold Runs; rw [h f hf]; exact hr

macro "ev" : tactic => `(tactic| evloc [inUse, kindE, bndE, current, isGoal, isBinder, cell, true_and, and_true, not_true,
  not_false_iff] at *)

theorem eqstart_ok (hP : Mine P) (hI : Inv m G B) (as : List Nat) :
    Runs P n .eqstart as m fun m' _ => Wrote m m' ∧ Inv m' G B ∧ rd m' .gl 64 = epoch m' := by
  refine hP.run (wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_loop (fun m' l => Wrote m m' ∧ l 0 ≤ 16384 ∧
    ∀ i < l 0, rd m' .eq (16384 + i) = 0) ?_ ?_ ?_))))))
  · exact ⟨(Wrote.refl m).wr (.inr ⟨rfl, Nat.le_refl 64, (by decide : 64 < 70)⟩), Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro k - m' l ⟨h1, h2, h3⟩ hc
    refine wp_seq (wp_store (wp_set ⟨h1.wr (.inl (by decide)), ?_, fun i hi => ?_⟩))
    all_goals ev
    · omega
    · by_cases h : i = l 0
      · rw [h, rd_wr, ite_eq_left ⟨rfl, by omega⟩]; exact Nat.zero_mod _
      · rw [rd_wr_ne _ _ _ (by omega)]; exact h3 i (by omega)
  · rintro m₁ l ⟨h1, h2, h3⟩ hc
    refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))))))
    ev
    generalize hm : wr _ .gl 64 _ = m'
    have w : Wrote m m' := by
      subst hm
      exact ((((h1.wr (.inr ⟨rfl, by decide, by decide⟩)).wr (.inr ⟨rfl, by decide, by decide⟩)).wr
        (.inr ⟨rfl, by decide, by decide⟩)).wr (.inl (by decide))).wr (.inr ⟨rfl, by decide, by decide⟩)
    have e : rd m' .gl 65 = 16384 ∧ rd m' .gl 67 = 0 ∧ (∀ i, rd m' .eq i = rd m₁ .eq i) ∧
        rd m' .gl 64 = rd m₁ .gl 4 := by
      have h4 := rd_lt m₁ .gl 4
      subst hm
      refine ⟨by simp [rd_wr, Col.size], by simp [rd_wr, Col.size], fun i => by simp [rd_wr], ?_⟩
      rw [rd_wr_same]; simp only [rd_wr]; simp; exact Nat.mod_eq_of_lt h4
    obtain ⟨e5, e7, ee, e4⟩ := e
    have e4 : rd m' .gl 64 = epoch m' := e4.trans ((h1.2 4 (by decide) (by decide)).trans w.epoch.symm)
    refine ⟨w, hI.wrote w ⟨?_, fun _ => ⟨by rw [e5]; decide, fun i hi => .inl ?_, by rw [e7]; simp⟩⟩, e4⟩
    · obtain ⟨E, h⟩ := hI.epoch
      rw [e4, w.epoch, w.ser]; exact (hI.hist _ _ h).2.1
    · rw [e5] at hi ⊢; rw [ee]; exact h3 i (by omega)

theorem wp_probe (h5 : l 5 < 2 ^ 30) (hQ : ∀ l', (∀ y, y ≠ 3 → y ≠ 4 → l' y = l y) → l' 3 ≤ l 5 →
    l' 4 = rd m .eq (l 5 + 1 + l' 3) → (l' 4 = 0 ∨ l' 4 = l 2) → Q m l') : wp P (fun _ => True) n probe Q m l := by
  have cellAt : ∀ x, (((l 5 + 1) % 2 ^ 64) + (x &&& l 5)) % 2 ^ 64 = l 5 + 1 + (x &&& l 5) := fun x => by
    have := @Nat.and_le_right x (l 5); omega
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => m' = m ∧ (∀ y, y ≠ 3 → y ≠ 4 → l' y = l y) ∧
    l' 4 = rd m .eq (l 5 + 1 + (l' 3 &&& l 5))) ?_ ?_ ?_)))))
  · refine ⟨rfl, fun y h3 h4 => by simp only [set, h3, h4, ite_false], ?_⟩
    ev; rw [cellAt]
  · rintro k - m₁ l₁ ⟨rfl, h1, h3⟩ -
    have e5 := h1 5 (by decide) (by decide)
    refine wp_seq (wp_seq (wp_need fun _ => wp_set (wp_set ⟨rfl, fun y h3 h4 => by simp only [set, h3, h4, ite_false]; exact h1 y h3 h4, ?_⟩)))
    ev; rw [e5, cellAt]
  · rintro m₁ l₁ ⟨rfl, h1, h3⟩ hc
    ev
    rw [h1 2 (by decide) (by decide)] at hc
    have e5 := h1 5 (by decide) (by decide)
    refine wp_set (hQ _ (fun y h3 h4 => by simp only [set, h3, ite_false]; exact h1 y h3 h4) ?_ ?_ ?_) <;> ev
    · rw [e5]; exact Nat.and_le_right
    · rw [e5]; exact h3
    · grind

def KeyOf (a b w : Nat) : Prop := w ≠ 0 ∧ w < 2 ^ 64 ∧ (w / 2 ^ 32 = a ∧ w % 2 ^ 32 = b ∨ w / 2 ^ 32 = b ∧ w % 2 ^ 32 = a)

theorem Row.symm {G : Ghost} (h : Row m G B a b) : Row m G B b a := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem KeyOf.row {w : Nat} (h : KeyOf a b w) : Row m G B (w / 2 ^ 32) (w % 2 ^ 32) ↔ Row m G B a b := by
  obtain ⟨-, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rfl
  · exact ⟨Row.symm, Row.symm⟩

theorem wp_pairKey (h0 : 0 < l 0 ∧ l 0 < 2 ^ 32) (h1 : 0 < l 1 ∧ l 1 < 2 ^ 32)
    (hQ : ∀ w, KeyOf (l 0) (l 1) w → Q m (set l 2 w)) : wp P (fun _ => True) n pairKey Q m l := by
  refine wp_ite (fun _ => wp_set (hQ _ ?_)) fun _ => wp_set (hQ _ ?_) <;> ev <;> unfold KeyOf <;> omega

theorem eqsame_ok (hP : Mine P) (hI : Inv m G B) (a b : Nat) :
    Runs P n .eqsame [a, b] m fun m' r => m' = m ∧ (r ≠ 0 → Row m G B a b) := by
  refine hP.run (wp_ite (fun h => ?_) fun h => wp_ite (fun h1 => ?_) fun _ => wp_set ⟨rfl, fun h => absurd rfl h⟩)
  · refine wp_ite (fun h1 => wp_set ⟨rfl, fun _ => ?_⟩) fun _ => wp_set ⟨rfl, fun h => absurd rfl h⟩
    ev
    subst h
    exact ⟨h1.1, h1.1, .refl h1.2⟩
  · ev
    obtain ⟨hc, ia, ib⟩ := h1
    have L := (Host.rows hI.tabs).live hc
    have := hI.is_lt ia; have := hI.is_lt ib
    refine wp_seq (wp_pairKey (l := args [a, b]) ⟨ia.1, by show a < _; omega⟩ ⟨ib.1, by show b < _; omega⟩ fun w hw =>
      wp_seq (wp_set (wp_seq (wp_probe ?_ fun l' q h3 h4 h5 => ?_))))
    · ev; have := L.size; omega
    · refine wp_ite (fun h6 => wp_set ⟨rfl, fun _ => ?_⟩) fun _ => wp_set ⟨rfl, fun h => absurd rfl h⟩
      have q2 := q 2 (by decide) (by decide)
      ev
      have hs := L.size
      rw [show (rd m .gl 65 + 2 ^ 64 - 1) % 2 ^ 64 = rd m .gl 65 - 1 by omega] at *
      have := L.rows (l' 3) (by omega)
      rw [show rd m .gl 65 - 1 + 1 + l' 3 = rd m .gl 65 + l' 3 by omega] at h4
      rw [← h4, h6, q2] at this
      exact hw.row.mp (this.resolve_left hw.1)

def Above (s : Nat) (m m' : Mem) : Prop := ∀ c i, c ≠ .eq ∨ i % 2 ^ 32 < s → rd m' c i = rd m c i

theorem Above.wr {s i x : Nat} (h : Above s m m') (h1 : s ≤ i) (h2 : i < 2 ^ 32) : Above s m (wr m' .eq i x) :=
  fun c j hc => (rd_wr_or hc).trans (h c j hc)
where
  rd_wr_or {c : Col} {j : Nat} (hc : c ≠ .eq ∨ j % 2 ^ 32 < s) : rd (R.wr m' .eq i x) c j = rd m' c j := by
    rw [rd_wr, ite_eq_right]; rintro ⟨rfl, h⟩; have := hc.resolve_left (· rfl); omega

theorem eqgrow_ok (hP : Mine P) (hI : Inv m G B) (hc : rd m .gl 64 = epoch m) (as : List Nat) :
    Runs P n .eqgrow as m fun m' _ => Wrote m m' ∧ Inv m' G B := by
  have L := (Host.rows hI.tabs).live hc
  have hs := L.size
  have hr := L.rows
  refine hP.run (wp_seq (wp_set (wp_seq (wp_need fun h29 => wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))
  ev
  generalize es : rd m .gl 65 = s at *
  rw [show (s * 2 ^ 1 % 2 ^ 64 + 2 ^ 64 - 1) % 2 ^ 64 = 2 * s - 1 by omega]
  refine wp_loop (fun m' l => Above (2 * s) m m' ∧ l 0 = s ∧ l 5 = 2 * s - 1 ∧ l 1 ≤ 2 * s ∧
    ∀ i < l 1, rd m' .eq (2 * s + i) = 0) ?_ ?_ ?_
  · exact ⟨fun _ _ _ => rfl, rfl, rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro k - m₁ l₁ ⟨h1, h2, h3, h4, h5⟩ h6
    refine wp_seq (wp_store (wp_set ?_))
    ev
    rw [h2, show s * 2 ^ 1 % 2 ^ 64 = 2 * s by omega] at *
    rw [show (2 * s + l₁ 1) % 2 ^ 64 = 2 * s + l₁ 1 by omega, show (l₁ 1 + 1) % 2 ^ 64 = l₁ 1 + 1 by omega]
    refine ⟨h1.wr (by omega) (by omega), rfl, h3, by omega, fun i hi => ?_⟩
    by_cases h : i = l₁ 1
    · rw [h, rd_wr_same]; exact Nat.zero_mod _
    · rw [rd_wr_ne _ _ _ (by omega)]; exact h5 i (by omega)
  · rintro m₁ l₁ ⟨h1, h2, h3, h4, h5⟩ h6
    refine wp_seq (wp_set (wp_seq (wp_loop (fun m' l => Above (2 * s) m m' ∧ l 0 = s ∧ l 5 = 2 * s - 1 ∧
      ∀ i < 2 * s, Cell m G B (rd m' .eq (2 * s + i))) ?_ ?_ ?_)))
    · ev
      rw [h2] at h6
      exact ⟨h1, h2, h3, fun i hi => .inl (h5 i (by omega))⟩
    · rintro k - m₂ l₂ ⟨h1, h2, h3, h5⟩ h6
      refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l => Above (2 * s) m m' ∧ l 0 = s ∧ l 5 = 2 * s - 1 ∧
        ∀ i < 2 * s, Cell m G B (rd m' .eq (2 * s + i))) ?_ fun m' l h => wp_set h)))
      ev
      rw [h2] at h6 ⊢
      have hw := hr (l₂ 1) h6
      rw [← h1 .eq (s + l₂ 1) (.inr (by omega))] at hw
      rw [show (s + l₂ 1) % 2 ^ 64 = s + l₂ 1 by omega]
      refine wp_when (fun _ => wp_seq (wp_probe (by ev; omega) fun l' q q3 _ _ => wp_store ?_)) fun _ => ⟨h1, h2, h3, h5⟩
      have q0 := q 0 (by decide) (by decide); have q2 := q 2 (by decide) (by decide)
      have q5 := q 5 (by decide) (by decide)
      ev
      rw [q0, q2, q5, h3] at *
      rw [show ((2 * s - 1 + 1) % 2 ^ 64 + l' 3) % 2 ^ 64 = 2 * s + l' 3 by omega]
      refine ⟨h1.wr (by omega) (by omega), h2, h3, fun i hi => ?_⟩
      rw [rd_wr]; split
      · rw [Nat.mod_eq_of_lt (rd_lt _ _ _)]; exact hw
      · exact h5 i hi
    · rintro m₂ l₂ ⟨h1, h2, h3, h5⟩ -
      refine wp_store ?_
      ev
      rw [h3, show (2 * s - 1 + 1) % 2 ^ 64 = 2 * s by omega]
      generalize hm : wr m₂ _ _ _ = m'
      have g : rd m' .gl 65 = 2 * s ∧ (∀ i < 2 ^ 32, i ≠ 65 → rd m' .gl i = rd m .gl i) ∧
          (∀ c, c ≠ .gl → ∀ i, rd m' c i = rd m₂ c i) := by
        subst hm
        refine ⟨?_, fun i h7 h8 => (rd_wr_ne _ _ _ (by omega)).trans (h1 _ _ (.inl (by decide))), fun c hc i => rd_wr_col hc _ _ _ _⟩
        rw [rd_wr_same]; exact Nat.mod_eq_of_lt (show 2 * s < 2 ^ 64 by omega)
      obtain ⟨g5, gg, gc⟩ := g
      have w : Wrote m m' := ⟨fun c hc i => (gc c (fun h => hc (h ▸ .head _)) i).trans (h1 c i (.inl fun h => hc (h ▸ by decide))),
        fun i h7 h8 => gg i h7 (by omega)⟩
      have K : Grow m G m' G := w.grow
      have o := Host.rows hI.tabs
      refine ⟨w, hI.wrote w ⟨by rw [gg 64 (by decide) (by decide), w.ser]; exact o.old, fun _ => ⟨by omega, fun i hi => ?_, ?_⟩⟩⟩
      · rw [g5] at hi ⊢; rw [gc _ (by decide)]; exact (h5 i hi).fwd K hI.vals
      · rw [gg 67 (by decide) (by decide)]
        refine ⟨L.goals.1, fun k hk => (L.goals.2 k hk).fwd K hI.vals (fun _ _ _ => ?_) fun _ _ _ => ?_⟩ <;>
          exact (gc _ (by decide) _).trans (h1 _ _ (.inl (by decide)))

theorem fresh_ok (hP : Mine P) (hI : Inv m G B) {t : Nat} (hQ : ∀ m' x, Wrote m m' → Inv m' G B → rd m' .gl 64 = epoch m' →
    Q m' (set l t x)) (h0 : ∀ m', rd m .gl 64 = epoch m → m' = m → Q m' l) :
    wp P (fun _ => True) n (eqfresh t) Q m l :=
  wp_ite (fun h => wp_skip (h0 m h rfl)) fun _ =>
    call_of (fun _ _ => eqstart_ok hP hI _) fun m' r ⟨w, h1, h2⟩ => hQ m' r w h1 h2

end Soulgem.R
