module

public import Soulgem.Checker.Evaluate.SetsOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost}

/-- Only words from the end of the sets on have changed. -/
def MoreWords (m m' : Mem) : Prop := (∀ c, c ≠ .xw → ∀ i, rd m' c i = rd m c i) ∧ ∀ i < setEnd m, rd m' .xw i = rd m .xw i

theorem MoreWords.fr (h : MoreWords m m') : setEnd m' = setEnd m := by
  unfold setEnd epoch; rw [h.1 .xk (by decide), h.1 .xs (by decide), h.1 .gl (by decide)]

theorem MoreWords.only (h : MoreWords m m') : SetsOnly m m' :=
  ⟨fun c hc => h.1 c (by rintro rfl; simp at hc), Nat.le_of_eq h.fr.symm, h.2⟩

theorem MoreWords.inv (h : MoreWords m m') (hI : Inv m G B) : Inv m' G B := (sets_inv hI h.only.same (hI.sets.above h.1 h.2)).1

theorem MoreWords.put (h : MoreWords m m') {i v : Nat} (hi : setEnd m ≤ i) (h32 : i < 2 ^ 32) : MoreWords m (wr m' .xw i v) :=
  ⟨fun c hc x => by rw [rd_wr, ite_eq_right (by simp [hc])]; exact h.1 c hc x, fun x hx => by
    rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact h.2 x hx⟩

def Parted (m : Mem) (G : Ghost) (t : Nat) (tt : Tree) (l : Loc) : Prop :=
  rd m .nd t / 2 ^ 58 = 48 ∧ tt = .bvar (idxOf (rd m .nd t)) ∨ rd m .nd t / 2 ^ 58 ≠ 48 ∧ PartSets m G tt l

theorem Parted.keep {t : Nat} {tt : Tree} {l l' : Loc} (h : Parted m G t tt l) (S : SetsOnly m m') (hl : ∀ y < 11, l' y = l y) :
    Parted m' G t tt l' := by
  unfold Parted; rw [S.same .nd (by decide)]
  exact h.imp id (.imp id fun h => h.keep S hl)

theorem ChunkAt.union {S p q : Nat → Prop} {c a b : Nat} (h : ChunkAt m S p c a) (h' : ChunkAt m S q c b)
    (e : a = 0 ∨ b = 0 ∨ a = b) : ChunkAt m S (fun i => p i ∨ q i) c (if a = 0 then b else a) := by
  split
  · next h0 => subst h0; exact h'.congr fun i hi => by simp [h.free i hi]
  · next h0 =>
    obtain rfl | rfl := e.resolve_left h0
    · exact h.congr fun i hi => by simp [h'.free i hi]
    · refine h.congr fun i hi => ?_
      have w := (h.resolve_left fun h => h0 h.1).2 (i / 64 % 8) (by omega)
      have w' := (h'.resolve_left fun h => h0 h.1).2 (i / 64 % 8) (by omega)
      have := (w.2.2 (i % 64) (by omega)).symm.trans (w'.2.2 (i % 64) (by omega))
      rw [show 64 * (8 * c + i / 64 % 8) + i % 64 = i by omega] at this
      simp [this]

theorem fresh_chunk {t c e : Nat} {tt : Tree} {l : Loc} {Q : Mem → Loc → Prop} (I : Inv m G B) (g : MoreWords m m')
    (h2 : l 2 = rd m .nd t) (h12 : l 12 = c) (hc : c < 128) (h13 : l 13 = e) (he : setEnd m ≤ e) (e0 : 0 < e) (e31 : e < 2 ^ 31)
    (hF : Parted m G t tt l)
    (hQ : ∀ m'' l', MoreWords m m'' → (∀ i < e, rd m'' .xw i = rd m' .xw i) → (∀ y < 13, l' y = l y) → e ≤ l' 13 → l' 13 ≤ e + 8 →
      ChunkAt m'' (fun i => e ≤ i ∧ i < l' 13) tt.reads c (l' 16) → Q m'' l') :
    wp (prog X) (fun _ => True) n wsetP.fill Q m' l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m₂ l' => MoreWords m m₂ ∧ (∀ i < e, rd m₂ .xw i = rd m' .xw i) ∧
    (∀ y < 14, l' y = l y) ∧ l' 14 ≤ 8 ∧ (∀ k < l' 14, SetWord tt.reads (8 * c + k) (rd m₂ .xw (e + k))) ∧
    (l' 15 = 0 → ∀ k < l' 14, rd m₂ .xw (e + k) = 0)) ?_ ?_ ?_)))))
  · refine ⟨g, fun _ _ => rfl, fun y hy => ?_, Nat.zero_le _, fun k h => absurd h (Nat.not_lt_zero _), fun _ k h => absurd h (Nat.not_lt_zero _)⟩
    simp only [set, show y ≠ 14 ∧ y ≠ 15 by omega, ite_false]
  · rintro n' - m₂ l' ⟨g₂, w, hl, h8, b, z⟩ h
    evloc at h
    have e23 : (c * 2 ^ 3 % 2 ^ 64 + l' 14) % 2 ^ 64 = 8 * c + l' 14 := by omega
    refine wp_seq (wp_set (wp_seq (word_ok (t := t) (tt := tt) (g₂.inv I) ?_ ?_ ?_ fun l'' e' b' => ?_)))
    · evloc; rw [hl 2 (by decide), h2, g₂.1 .nd (by decide)]
    · evloc [hl 12 (by decide), h12, e23]; omega
    · exact hF.keep g₂.only fun y hy => by simp only [set, show y ≠ 23 by omega, ite_false]; exact hl y (by omega)
    evloc [hl 12 (by decide), h12, e23] at b'
    have q := fun y (hy : y < 20) => (e' y hy).trans (show set l' 23 _ y = l' y by simp only [set, show y ≠ 23 by omega, ite_false])
    have es : (e + l' 14) % 2 ^ 64 = e + l' 14 := by omega
    have e6 : (l' 14 + 1) % 2 ^ 64 = l' 14 + 1 := by omega
    refine wp_seq (wp_store (wp_seq (wp_set (wp_set ?_))))
    evloc [q 13 (by decide), q 14 (by decide), q 15 (by decide), hl 13 (by decide), h13, es, e6]
    refine ⟨g₂.put (by omega) (by omega), fun i hi => ?_, fun y hy => ?_, h, fun k hk => ?_, fun h0 k hk => ?_⟩
    · rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact w i hi
    · simp only [show y ≠ 14 ∧ y ≠ 15 by omega, ite_false]; exact (q y (by omega)).trans (hl y hy)
    all_goals by_cases ek : k = l' 14
    · subst ek; rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩, Nat.mod_eq_of_lt (show l'' 20 < Col.size .xw from b'.1)]; exact b'
    · rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact b k (by omega)
    · subst ek; rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩, (Nat.or_eq_zero_iff.mp h0).2]; rfl
    · rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact z (Nat.or_eq_zero_iff.mp h0).1 k (by omega)
  · rintro m₂ l' ⟨g₂, w, hl, h8, b, z⟩ h
    evloc at h
    have h8 : l' 14 = 8 := by omega
    rw [h8] at b z
    have h13' := (hl 13 (by decide)).trans h13
    refine wp_seq (wp_set (wp_when (fun h => wp_seq (wp_set (wp_set (hQ _ _ g₂ w (fun y hy => ?_) ?_ ?_ ?_))))
      fun h => hQ _ _ g₂ w (fun y hy => ?_) ?_ ?_ ?_)) <;>
      evloc [h13', show (e + 8) % 2 ^ 64 = e + 8 by omega, Classical.not_not] at h ⊢
    · simp only [show y ≠ 13 ∧ y ≠ 16 by omega, ite_false]; exact hl y (by omega)
    · omega
    · omega
    · exact .inr ⟨by omega, fun k hk => ⟨by omega, b k hk⟩⟩
    · simp only [show y ≠ 16 by omega, ite_false]; exact hl y (by omega)
    · omega
    · omega
    · refine .none fun i hi => ?_
      have := b (i / 64 % 8) (by omega)
      rw [z h _ (by omega)] at this
      exact this.empty (by omega)

theorem chunk_ok {t c e : Nat} {tt : Tree} {l : Loc} {Q : Mem → Loc → Prop} (I : Inv m G B) (g : MoreWords m m')
    (h2 : l 2 = rd m .nd t) (h12 : l 12 = c) (hc : c < 128) (h13 : l 13 = e) (he : setEnd m ≤ e) (e0 : 0 < e) (e31 : e < 2 ^ 31)
    (hF : Parted m G t tt l)
    (hQ : ∀ m'' l', MoreWords m m'' → (∀ i < e, rd m'' .xw i = rd m' .xw i) → (∀ y < 13, l' y = l y) → e ≤ l' 13 → l' 13 ≤ e + 8 →
      ChunkAt m'' (fun i => i < setEnd m ∨ e ≤ i ∧ i < l' 13) tt.reads c (l' 16) → Q m'' l') :
    wp (prog X) (fun _ => True) n wsetP.chunk Q m' l := by
  have fill : ∀ l₂ : Loc, (∀ y < 14, l₂ y = l y) → wp (prog X) (fun _ => True) n wsetP.fill Q m' l₂ := fun l₂ h =>
    fresh_chunk I g ((h 2 (by decide)).trans h2) ((h 12 (by decide)).trans h12) hc ((h 13 (by decide)).trans h13) he e0 e31
      (hF.keep (.refl m) fun y hy => h y (by omega)) fun m'' l' a b d f g' k =>
        hQ m'' l' a b (fun y hy => (d y hy).trans (h y (by omega))) f g' (k.keep fun i hi => ⟨.inr hi, rfl⟩)
  refine wp_ite (fun h => fill l fun _ _ => rfl) fun h => ?_
  evloc [wsetP.bvar, h2] at h
  obtain ⟨-, t₁, t₂, h4, h5, p₁, p₂, h3⟩ := (hF.keep g.only fun _ _ => rfl).resolve_left fun h' => h (by rw [← h'.1, g.1 .nd (by decide)])
  have I' := g.inv I
  have fin : ∀ l₂ : Loc, (∀ y < 14, l₂ y = l y) → (wsetP.whole.holds m' l₂ → wsetP.one.holds m' l₂ →
      ChunkAt m' (· < setEnd m') tt.reads c (if l₂ 16 = 0 then l₂ 17 else l₂ 16)) →
      wp (prog X) (fun _ => True) n (.ite (wsetP.whole ⋏ wsetP.one) (when (&16 ≐ #0) (16 ≔ &17)) wsetP.fill) Q m' l₂ := by
    intro l₂ hl hk
    refine wp_ite (fun ⟨h6, h7⟩ => ?_) fun _ => fill l₂ hl
    have hk := (hk h6 h7).keep (m' := m') (S' := fun i => i < setEnd m ∨ e ≤ i ∧ i < l₂ 13) fun i (hi : i < _) => ⟨.inl (g.fr ▸ hi), rfl⟩
    refine wp_when (fun h => wp_set (hQ _ _ g (fun _ _ => rfl) (fun y hy => ?_) ?_ ?_ ?_)) fun h =>
        hQ _ _ g (fun _ _ => rfl) (fun y hy => hl y (by omega)) ?_ ?_ ?_ <;>
      evloc at h ⊢ <;> try rw [hl 13 (by decide), h13]
    · simp only [show y ≠ 16 by omega, ite_false]; exact hl y (by omega)
    · omega
    · rw [ite_eq_left h, hl 13 (by decide), h13] at hk; exact hk
    · omega
    · rw [ite_eq_right h, hl 13 (by decide), h13] at hk; exact hk
  have ec : (c + 1) % 2 ^ 64 = c + 1 := by omega
  refine wp_seq (wp_seq (placeIn_ok (I'.terms _ _ h4) p₁ rfl rfl h12 (by omega) fun q₁ a₁ =>
    wp_seq (placeIn_ok (I'.terms _ _ h5) p₂ rfl rfl h12 (by omega) fun q₂ a₂ => wp_seq (wp_set (wp_seq (wp_set
      (wp_when (fun h7 => ?_) fun h7 => fin _ (fun y hy => ?_) fun h8 h9 => ?_)))))))
  · evloc at h7
    obtain ⟨-, t₃, h6, p₃, h10⟩ := h3.resolve_left fun h' => h'.1 h7
    refine wp_seq (placeIn_ok (I'.terms _ _ h6) p₃ rfl rfl h12 (by omega) fun q₃ a₃ =>
      placeIn_ok (c := c + 1) (I'.terms _ _ h6) p₃ rfl rfl (by evloc [h12, ec]) (by omega) fun q₄ a₄ => fin _ (fun y hy => ?_) fun h8 h9 => ?_)
    · simp only [set, show y ≠ 16 ∧ y ≠ 17 ∧ y ≠ 18 ∧ y ≠ 19 by omega, ite_false]
    · simp only [wsetP.whole, wsetP.one, wideE, Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, h12, h7,
        not_true_eq_false, false_or] at h8 h9 ⊢
      obtain ⟨rfl, rfl, h9⟩ := h9
      have w : ∀ {x}, ¬ rd m' .mk x / 2 ^ 30 % 2 ^ 1 = 0 → (rd m' .mk x).testBit 30 := wide_iff.mp
      refine ((a₁ (h8.imp id fun h => w h.1)).union (a₂ (h8.imp id fun h => w h.2.1)) h9).congr fun i hi => ?_
      have n₁ := (a₃ (h8.imp id fun h => w h.2.2)).free (i + 1)
      have n₂ := (a₄ (.inl (by omega))).free (i + 1)
      rw [← h10 i]
      have : ¬ t₃.reads (i + 1) := fun hr => by
        by_cases h' : (i + 1) / 512 = c
        · exact n₁ h' hr
        · exact n₂ (by omega) hr
      simp [this]
  · simp only [set, show y ≠ 16 ∧ y ≠ 17 ∧ y ≠ 18 ∧ y ≠ 19 by omega, ite_false]
  · evloc at h7
    obtain ⟨-, h10⟩ := h3.resolve_right fun h' => h7 h'.1
    simp only [wsetP.whole, wsetP.one, wideE, Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, h12, h7,
      not_false_eq_true, true_or, and_true, true_and] at h8 h9 ⊢
    exact ((a₁ (h8.imp id fun h => wide_iff.mp h.1)).union (a₂ (h8.imp id fun h => wide_iff.mp h.2)) h9).congr fun i _ => h10 i

theorem wsetRow_ok {l : Loc} {Q : Mem → Loc → Prop} (h : ∀ l', l' 0 = l 0 → l' 1 < setRows → Q m l') :
    wp (prog X) (fun _ => True) n wsetP.row Q m l := by
  refine wp_seq (wp_set (wp_when (fun _ => wp_seq (wp_set (wp_when (fun _ => wp_set (h _ ?_ ?_)) fun _ => h _ ?_ ?_))) fun _ => h _ ?_ ?_)) <;>
    evloc [setRows] <;> omega

theorem wset_ok : WsetSpec B (prog X) n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m G t tt hI ht
  have T := hI.terms t tt ht
  have t31 := T.id
  refine wp_ite (fun hw => wp_set ?_) fun hw => wp_seq (wsetRow_ok fun l₀ e0 hi => wp_ite (fun ⟨h1, h2⟩ => wp_set ?_) fun _ => ?_)
  · evloc [wideE, Classical.not_not] at hw
    exact ⟨hI, .refl m, fun h => absurd hw (wide_iff.mpr h)⟩
  · evloc at h1 h2 e0 ⊢
    rw [e0] at h1
    refine ⟨hI, .refl m, fun _ => ?_⟩
    generalize l₀ 1 = i at *
    obtain ⟨h3, h4⟩ := hI.sets.2 i hi h2
    have := h4 tt (by rw [h1]; exact ht)
    rwa [h1, show rd m .xs setRows = setEnd m by rw [setEnd, ite_eq_left h3]] at this
  have hw : (rd m .mk t).testBit 30 := wide_iff.mp (by
    simpa only [wideE, Cnd.holds, Exp.eval, args, List.getD_cons_zero, Classical.not_not] using hw)
  replace e0 : l₀ 0 = t := e0
  generalize hrow : l₀ 1 = i at hi
  have hk := chunks_le (m := m) t
  have k0 : 0 < chunks m t := Nat.succ_pos _
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₁ l₁ => Inv m₁ G B ∧ SetsOnly m m₁ ∧ l₁ 0 = t ∧
    l₁ 1 = i ∧ l₁ 2 = rd m .nd t ∧ l₁ 3 = chunks m t ∧ Parted m₁ G t tt l₁) ?_ ?_)))))
  · generalize hl : set (set _ 2 _) 3 _ = l
    obtain ⟨l0, l1, l2, l3⟩ : l 0 = t ∧ l 1 = i ∧ l 2 = rd m .nd t ∧ l 3 = chunks m t := by
      subst hl
      evloc [e0, hrow, true_and]
      exact chunksE_eval (by evloc [e0]) hw
    refine wp_ite (fun h => wp_skip ?_) fun h => ?_ <;> evloc [wsetP.bvar, l2] at h
    · refine ⟨hI, .refl m, l0, l1, l2, l3, .inl ⟨h, ?_⟩⟩
      cases T.node with
      | bvar => rfl
      | _ => omega
    · refine wp_seq (parts_ok T l0 l2 h fun l' hp e => sets_ok ih hI hp fun m₁ l₁ I₁ S₁ e' hF => ?_)
      have g := fun y (hy : y < 4) => (e' y (by omega)).trans (e y hy)
      exact ⟨I₁, S₁, (g 0 (by decide)).trans l0, (g 1 (by decide)).trans l1, (g 2 (by decide)).trans l2,
        (g 3 (by decide)).trans l3, .inr ⟨by rwa [S₁.same .nd (by decide)], hF⟩⟩
  rintro m₁ l₁ ⟨I₁, S₁, l0, l1, l2, l3, hF⟩
  have end' : ∀ l : Loc, l 11 = setEnd m₁ → (∀ y < 11, l y = l₁ y) → wp (prog X) (fun _ => True) n (
      13 ≔ &11 ⊞ &3 ;; need (&13 ⊞ .shl 3 &3 ≺ #(2 ^ 28)) ;;
      12 ≔ #0 ;; .loop (&12 ≺ &3) (wsetP.chunk ;; .store .xw (&11 ⊞ &12) &16 ;; 12 ≔ &12 ⊞ #1) ;;
      .store .xk #setRows (C 4) ;; .store .xs #setRows &13 ;;
      .store .xt &1 &0 ;; .store .xk &1 (C 4) ;; .store .xs &1 &11 ;; 0 ≔ &11)
      (fun m' l => Inv m' G B ∧ SetsOnly m m' ∧ PartAt m' t tt (l 0)) m₁ l := by
    intro l hf hl
    have ff := setEnd_lt m₁
    generalize hE : setEnd m₁ = E at *
    generalize hN : chunks m t = N at *
    have en : (E + N) % 2 ^ 64 = E + N := by omega
    refine wp_seq (wp_set (wp_seq (wp_need fun hr => wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => MoreWords m₁ m' ∧
      l' 12 ≤ N ∧ l' 11 = E ∧ (∀ y < 11, l' y = l₁ y) ∧ E + N ≤ l' 13 ∧ l' 13 ≤ E + N + 8 * l' 12 ∧
      ∀ c < l' 12, ChunkAt m' (fun i => i < E ∨ E + N ≤ i ∧ i < l' 13) tt.reads c (rd m' .xw (E + c))) ?_ ?_ ?_))))))
    · evloc [hf, hl 3 (by decide), l3, en]
      exact ⟨⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, trivial, fun y hy => by
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hl y hy, Nat.le_refl _, Nat.le_refl _,
        fun j h => absurd h (Nat.not_lt_zero _)⟩
    all_goals
      evloc [hf, hl 3 (by decide), l3, en] at hr
      replace hr : E + 9 * N < 2 ^ 28 := by omega
    · rintro n' - m' l' ⟨g, a, e11, e, b1, b2, b⟩ h
      evloc [e 3 (by decide), l3] at h
      refine wp_seq (chunk_ok (t := t) (tt := tt) I₁ g (c := l' 12) (e := l' 13) (by rw [e 2 (by decide), l2, S₁.same .nd (by decide)])
        rfl (by omega) rfl (by omega) (by omega) (by omega) (hF.keep (.refl _) e) fun m₂ l₂ g₂ w₂ e₂ c1 c2 k => ?_)
      refine wp_seq (wp_store (wp_set ?_))
      have es : (E + l' 12) % 2 ^ 64 = E + l' 12 := by omega
      have e6 : (l' 12 + 1) % 2 ^ 64 = l' 12 + 1 := by omega
      evloc [e₂ 11 (by decide), e₂ 12 (by decide), e11, es, e6]
      have far : ∀ i, i < E ∨ E + N ≤ i ∧ i < l₂ 13 → rd (wr m₂ .xw (E + l' 12) (l₂ 16)) .xw i = rd m₂ .xw i := fun i hi => by
        have i1 : i % 2 ^ 32 = i := by omega
        have i2 : (E + l' 12) % 2 ^ 32 = E + l' 12 := by omega
        rw [rd_wr, ite_eq_right (by rw [i1, i2]; rintro ⟨-, h⟩; omega)]
      have q32 : l₂ 16 < 2 ^ 64 := by
        rcases k with ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · have := (h 0 (by decide)).1; omega
      refine ⟨g₂.put (by omega) (by omega), h, trivial, fun y hy => ?_, by omega, by omega, fun c hc => ?_⟩
      · rw [ite_eq_right (by omega), e₂ y (by omega)]; exact e y hy
      by_cases ec : c = l' 12
      · subst ec
        rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩, Nat.mod_eq_of_lt (show l₂ 16 < Col.size .xw from q32)]
        exact k.keep fun i hi => have hi : i < E ∨ E + N ≤ i ∧ i < l₂ 13 := by omega
          ⟨hi, far i hi⟩
      · rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega), w₂ _ (by omega)]
        exact (b c (by omega)).keep fun i hi => have hi' : i < E ∨ E + N ≤ i ∧ i < l₂ 13 := by omega
          ⟨hi', (far i hi').trans (w₂ i (by omega))⟩
    · rintro m' l' ⟨g, a, e11, e, b1, b2, b⟩ h
      evloc [e 3 (by decide), l3] at h
      have S' := g.only
      have I' := g.inv I₁
      obtain ⟨E₀, he⟩ := I'.epoch
      have e1 := (I'.hist _ _ he).2.1
      repeat step
      generalize hm : wr _ .xs _ _ = mₑ
      have c4 : ∀ (m : Mem) c i v, c ≠ .gl → rd (wr m c i v) .gl 4 = rd m .gl 4 := fun m c i v h => rd_wr_col (Ne.symm h) ..
      evloc [e 0 (by decide), e 1 (by decide), l0, l1, e11,
        c4 _ _ _ _ (show Col.xk ≠ .gl by decide), c4 _ _ _ _ (show Col.xs ≠ .gl by decide),
        c4 _ _ _ _ (show Col.xt ≠ .gl by decide)] at hm
      obtain ⟨a1, a2, a3⟩ := row_ok (m' := mₑ) (tt := tt) I'.sets e1 I'.ser (hE ▸ g.fr).symm ht t31 (k := l' 13) (by omega) hi (by omega)
        ⟨by rw [S'.chunks, S₁.chunks, hN]; exact b1, fun c hc => (b c (by rw [S'.chunks, S₁.chunks, hN] at hc; omega)).keep
          fun i hi => ⟨show i < _ by omega, rfl⟩⟩ hm.symm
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
  have hs := fun j (hj : j < setLen m₁ t) => (hp hw).word hj
  have hf := (hp hw).1
  have T := I₁.terms t tt ht
  have ff := setEnd_lt m₁
  have l0 : setLen m₁ t ≤ 1024 := setLen_le t
  have lp : 0 < setLen m₁ t := Nat.succ_pos _
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (readWord_ok (A := a) (j := 0) rfl rfl (fun _ => rfl) (by omega) (by decide)
    (wp_seq (wp_loop (fun m' l => m' = m₁ ∧ l 1 = a ∧ l 2 = setLen m₁ t ∧
    l 3 < setLen m₁ t ∧ l 4 = wordAt m₁ a (l 3) ∧ ∀ i < 64 * l 3, ¬ tt.reads i) ?_ ?_ ?_)))))))
  · refine ⟨rfl, rfl, ?_, lp, ?_, fun i h => absurd h (by simp [set, Exp.eval])⟩
    · simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
      exact lenE_eval (by evloc) hw
    · rfl
  · rintro n' - m' l ⟨rfl, l1, l2, h3, l4, hn⟩ ⟨c1, c2⟩
    evloc [l2] at c1 c2
    have e3 : (l 3 + 1) % 2 ^ 64 = l 3 + 1 := by omega
    rw [e3] at c2
    refine wp_seq (wp_set (readWord_ok (A := a) (j := l 3 + 1) l1 (by evloc [e3]) (fun _ => by evloc [e3]) (by omega) (by omega)
      ⟨rfl, l1, l2, ?_, ?_, fun i hi hr => ?_⟩))
    · evloc [e3]; exact c2
    · evloc [e3]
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
