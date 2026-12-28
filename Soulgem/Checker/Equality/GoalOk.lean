module

public import Soulgem.Checker.Equality.TableOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] [Host B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G : Ghost}
  {l : Loc} {a b : Nat} {Q : Mem → Loc → Prop}

def Kepts (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (m' : Mem) : Prop := Wrote m m' ∧ Inv m' G B

theorem Kepts.step (h : Kepts B m G m') (F : Nat) : Step m G B m' G F :=
  ⟨h.2, h.1.grow, fun i _ => h.1.1 .cx (by decide) i, fun i _ => h.1.1 .st (by decide) i, h.1.vsp, h.1.epoch⟩

theorem eqrow_ok (hP : Mine P) (hI : Inv m G B) (h : a = b ∨ Row m G B a b) :
    Runs P n .eqrow [a, b] m fun m' _ => Kepts B m G m' := by
  suffices ∀ m₁ l, Wrote m m₁ → Inv m₁ G B → rd m₁ .gl 64 = epoch m₁ → l 0 = a → l 1 = b → wp P (fun _ => True) n
      (.ite (&0 ≐ &1) .skip (pairKey ;; 5 ≔ C 65 ⊟ #1 ;; probe ;; when (.not (&4 ≐ &2)) (
        .store .eq (&5 ⊞ #1 ⊞ &3) &2 ;; 6 ≔ C 68 ⊞ #1 ;; .store .gl #68 &6 ;;
        when (&5 ⊟ .shr 2 &5 ≺ &6) (.call 7 .eqgrow []))) ;; 0 ≔ #1) (fun m' _ => Kepts B m G m') m₁ l from
    hP.run (wp_seq (fresh_ok hP hI (fun m' x w h1 h2 => this m' _ w h1 h2 rfl rfl)
      fun m' h1 e => e ▸ this m _ (.refl m) hI h1 rfl rfl))
  rintro m₁ l w hI hc rfl rfl
  refine wp_seq (wp_mono (Q' := fun m' _ => Kepts B m G m') (wp_ite (fun _ => wp_skip ⟨w, hI⟩) fun hne => ?_)
    fun _ _ h => wp_set h)
  have hr : Row m₁ G B (l 0) (l 1) := by
    have K := w.grow (G := G)
    rcases h with h | ⟨i1, i2, h⟩
    · exact absurd h hne
    · exact ⟨K.is i1, K.is i2, h.fwd K ‹Inv m G B›.vals i1 i2⟩
  have o := Host.rows hI.tabs
  have L := o.live hc
  have hs := L.size
  have := hI.is_lt hr.1; have := hI.is_lt hr.2.1
  refine wp_seq (wp_pairKey ⟨hr.1.1, by omega⟩ ⟨hr.2.1.1, by omega⟩ fun x hx => wp_seq (wp_set (wp_seq (wp_probe ?_
    fun l' q h3 _ _ => ?_))))
  · ev; omega
  refine wp_when (fun _ => wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_store ?_)))))) fun _ => ⟨w, hI⟩
  have q2 := q 2 (by decide) (by decide)
  have q5 := q 5 (by decide) (by decide)
  ev
  rw [q2, q5]
  generalize es : rd m₁ .gl 65 = s at *
  rw [show ((s + 2 ^ 64 - 1) % 2 ^ 64 + 1) % 2 ^ 64 = s by omega]
  rw [show (s + 2 ^ 64 - 1) % 2 ^ 64 = s - 1 by omega] at *
  rw [show (s + l' 3) % 2 ^ 64 = s + l' 3 by omega]
  generalize hm : wr _ .gl 68 _ = m₂
  have w₂ : Wrote m₁ m₂ := by
    subst hm
    exact ((Wrote.refl _).wr (.inl (by decide))).wr (.inr ⟨rfl, (by decide : 64 ≤ 68), (by decide : 68 < 70)⟩)
  have K := w₂.grow (G := G)
  have g : ∀ i < 2 ^ 32, i ≠ 68 → rd m₂ .gl i = rd m₁ .gl i := fun i h1 h2 => by
    subst hm; rw [rd_wr_ne _ _ _ (by omega)]; exact rd_wr_col (by decide) _ _ _ _
  have ga : ∀ c ∈ [Col.gp, .ga], ∀ i, rd m₂ c i = rd m₁ c i := fun c hc i => by
    subst hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact (rd_wr_col (by decide) _ _ _ _).trans (rd_wr_col (by decide) _ _ _ _)
  have Lr := L.rows
  rw [es] at Lr
  have e₂ : rd m₂ .gl 64 = epoch m₂ := (g 64 (by decide) (by decide)).trans (hc.trans w₂.epoch.symm)
  have hI₂ : Inv m₂ G B := by
    refine hI.wrote w₂ ⟨by rw [g 64 (by decide) (by decide), w₂.ser]; exact o.old, fun _ => ?_⟩
    have g5 := (g 65 (by decide) (by decide)).trans es
    have g7 := g 67 (by decide) (by decide)
    refine ⟨g5 ▸ hs, fun i hi => ?_, g7 ▸ L.goals.1, fun k hk => (L.goals.2 k (g7 ▸ hk)).fwd K hI.vals
      (fun _ _ _ => ga _ (by decide) _) fun _ _ _ => ga _ (by decide) _⟩
    rw [g5] at hi ⊢
    by_cases e : i = l' 3
    · have : rd m₂ .eq (s + i) = x := by
        subst hm; rw [rd_wr_col (by decide), e, rd_wr_same]; exact Nat.mod_eq_of_lt hx.2.1
      rw [this]; exact .inr ((hx.row.mpr hr).fwd K hI.vals)
    · have : rd m₂ .eq (s + i) = rd m₁ .eq (s + i) := by
        subst hm; rw [rd_wr_col (by decide), rd_wr_ne _ _ _ (by omega)]
      rw [this]; exact (Lr i hi).fwd K hI.vals
  exact wp_when (fun _ => call_of (fun _ _ => eqgrow_ok hP hI₂ e₂ _) fun m' _ h => ⟨(w.trans w₂).trans h.1, h.2⟩)
    fun _ => ⟨w.trans w₂, hI₂⟩

theorem Live.mono (L : Live m G B) {k j : Nat} (h : k ≤ j) (hj : j ≤ rd m .gl 67) : rd m .ga k ≤ rd m .ga j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · exact Nat.le_trans (ih h (by omega)) (Nat.le_of_lt (L.goals.2 j (by omega)).lt)
    · exact Nat.le_refl _

theorem eqgoal_ok (hP : Mine P) (hI : Inv m G B) (ia : Is m a) (ib : Is m b) {p c : Nat} (hp : p < 2 ^ 32)
    (hs : ∀ i < c, Is m (rd m .st (p + 2 * i)) ∧ Is m (rd m .st (p + 2 * i + 1)))
    (h : (∀ i < c, EqV m G B (rd m .st (p + 2 * i)) (rd m .st (p + 2 * i + 1))) → EqV m G B a b) :
    Runs P n .eqgoal [a, b, p, c] m fun m' _ => Kepts B m G m' := by
  suffices ∀ m₁ l, Wrote m m₁ → Inv m₁ G B → rd m₁ .gl 64 = epoch m₁ → l 0 = a → l 1 = b → l 2 = p → l 3 = c →
      wp P (fun _ => True) n (4 ≔ C 67 ;; 5 ≔ L .ga &4 ;;
        need (&4 ≺ #(2 ^ 30) ⋏ &3 ≺ #(2 ^ 30) ⋏ &5 ⊞ #1 ⊞ &3 ≺ #(2 ^ 32)) ;;
        .store .gp &5 (cell &0 &1) ;; 7 ≔ #0 ;;
        .loop (&7 ≺ &3) (.store .gp (&5 ⊞ #1 ⊞ &7)
          (cell (L .st (&2 ⊞ .shl 1 &7)) (L .st (&2 ⊞ .shl 1 &7 ⊞ #1))) ;; 7 ≔ &7 ⊞ #1) ;;
        .store .ga (&4 ⊞ #1) (&5 ⊞ #1 ⊞ &3) ;; .store .gl #67 (&4 ⊞ #1) ;; 0 ≔ &4 ⊞ #1)
        (fun m' _ => Kepts B m G m') m₁ l from
    hP.run (wp_seq (fresh_ok hP hI (fun m' x w h1 h2 => this m' _ w h1 h2 rfl rfl rfl rfl)
      fun m' h1 e => e ▸ this m _ (.refl m) hI h1 rfl rfl rfl rfl))
  intro m₁ l w hI₁ hc l0 l1 l2 l3
  have K := w.grow (G := G)
  have est : ∀ i, rd m₁ .st i = rd m .st i := w.1 .st (by decide)
  have o := Host.rows hI₁.tabs
  have L := o.live hc
  have := hI.is_lt ia; have := hI.is_lt ib
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun h1 => wp_seq (wp_store (wp_seq (wp_set (wp_seq ?_)))))))))
  ev
  rw [l0, l1]
  rw [l3] at h1
  generalize eg : rd m₁ .gl 67 = g at *
  have tlt : rd m₁ .ga g < 2 ^ 32 := rd_lt m₁ .ga g
  generalize et : rd m₁ .ga g = t at *
  obtain ⟨g30, c30, h1⟩ := h1
  rw [show ((t + 1) % 2 ^ 64 + c) % 2 ^ 64 = t + 1 + c by omega] at h1
  have cella := cell_eval (s := a) (v := b) (by omega) (by omega)
  rw [cella.1]
  refine wp_loop (fun m' l => (∀ c i, c ≠ .gp ∨ i % 2 ^ 32 < t → rd m' c i = rd m₁ c i) ∧
    rd m' .gp t = a * 2 ^ 32 + b ∧ l 2 = p ∧ l 3 = c ∧ l 4 = g ∧ l 5 = t ∧ l 7 ≤ c ∧
      ∀ i < l 7, rd m' .gp (t + 1 + i) = rd m .st (p + 2 * i) * 2 ^ 32 + rd m .st (p + 2 * i + 1)) ?_ ?_ ?_
  · refine ⟨fun c' i h => ?_, ?_, l2, l3, rfl, rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · rw [rd_wr, ite_eq_right]; rintro ⟨rfl, h2⟩; have := h.resolve_left (· rfl); omega
    · rw [rd_wr_same]; exact Nat.mod_eq_of_lt cella.2.2.2
  · rintro k - m₂ l₂ ⟨q, qt, k2, k3, k4, k5, k7, h7⟩ h8
    refine wp_seq (wp_store (wp_set ?_))
    ev
    rw [k3] at h8
    have ed : ∀ i, rd m₂ .st i = rd m .st i := fun i => (q _ i (.inl (by decide))).trans (est i)
    have x1 : rd m .st (p + 2 * l₂ 7) < 2 ^ 32 := rd_lt m .st _
    have x2 : rd m .st (p + 2 * l₂ 7 + 1) < 2 ^ 32 := rd_lt m .st _
    have ce := cell_eval x1 x2
    rw [k2, k5, ed, ed, show (p + l₂ 7 * 2 ^ 1 % 2 ^ 64) % 2 ^ 64 = p + 2 * l₂ 7 by omega,
      show (p + 2 * l₂ 7 + 1) % 2 ^ 64 = p + 2 * l₂ 7 + 1 by omega, ce.1,
      show ((t + 1) % 2 ^ 64 + l₂ 7) % 2 ^ 64 = t + 1 + l₂ 7 by omega, show (l₂ 7 + 1) % 2 ^ 64 = l₂ 7 + 1 by omega]
    refine ⟨fun c' i h => ?_, ?_, rfl, k3, k4, rfl, by omega, fun i hi => ?_⟩
    · rw [← q c' i h, rd_wr, ite_eq_right]; rintro ⟨rfl, h2⟩; have := h.resolve_left (· rfl); omega
    · rw [rd_wr_ne _ _ _ (by omega)]; exact qt
    · by_cases e : i = l₂ 7
      · rw [e, rd_wr_same]; exact Nat.mod_eq_of_lt ce.2.2.2
      · rw [rd_wr_ne _ _ _ (by omega)]; exact h7 i (by omega)
  · rintro m₂ l₂ ⟨q, qt, k2, k3, k4, k5, k7, h7⟩ h8
    refine wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))
    ev
    rw [k3] at h8
    rw [k3, k4, k5, show ((t + 1) % 2 ^ 64 + c) % 2 ^ 64 = t + 1 + c by omega, show (g + 1) % 2 ^ 64 = g + 1 by omega]
    generalize hm : wr _ .gl 67 _ = m'
    have g7 : rd m' .gl 67 = g + 1 := by
      subst hm; rw [rd_wr_same]; exact Nat.mod_eq_of_lt (show g + 1 < 2 ^ 64 by omega)
    have gg : ∀ i < 2 ^ 32, i ≠ 67 → rd m' .gl i = rd m₁ .gl i := fun i h1 h2 => by
      subst hm; rw [rd_wr_ne _ _ _ (by omega), rd_wr_col (by decide)]; exact q _ _ (.inl (by decide))
    have a1 : rd m' .ga (g + 1) = t + 1 + c := by
      subst hm; rw [rd_wr_col (by decide), rd_wr_same]; exact Nat.mod_eq_of_lt (show t + 1 + c < 2 ^ 32 by omega)
    have aa : ∀ i ≤ g, rd m' .ga i = rd m₁ .ga i := fun i hi => by
      subst hm; rw [rd_wr_col (by decide), rd_wr_ne _ _ _ (by omega)]; exact q _ _ (.inl (by decide))
    have pp : ∀ i, rd m' .gp i = rd m₂ .gp i := fun i => by
      subst hm; exact (rd_wr_col (by decide) _ _ _ _).trans (rd_wr_col (by decide) _ _ _ _)
    have w₂ : Wrote m₁ m' := by
      refine ⟨fun c' hc i => ?_, fun i h1 h2 => gg i h1 (by omega)⟩
      have : c' ≠ .gl ∧ c' ≠ .ga ∧ c' ≠ .gp := by
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hc (by decide)
      subst hm; exact ((rd_wr_col this.1 _ _ _ _).trans (rd_wr_col this.2.1 _ _ _ _)).trans (q _ _ (.inl this.2.2))
    have K₂ := w₂.grow (G := G)
    have K₃ := K.trans K₂
    refine ⟨w.trans w₂, hI₁.wrote w₂ ⟨by rw [gg 64 (by decide) (by decide), w₂.ser]; exact o.old, fun _ => ?_⟩⟩
    have g5 := gg 65 (by decide) (by decide)
    refine ⟨g5 ▸ L.size, fun i hi => ?_, by omega, fun k hk => ?_⟩
    · rw [g5] at hi ⊢
      have : rd m' .eq (rd m₁ .gl 65 + i) = rd m₁ .eq (rd m₁ .gl 65 + i) := by
        subst hm; exact ((rd_wr_col (by decide) _ _ _ _).trans (rd_wr_col (by decide) _ _ _ _)).trans (q _ _ (.inl (by decide)))
      rw [this]; exact (L.rows i hi).fwd K₂ hI₁.vals
    by_cases e : k < g
    · refine (L.goals.2 k (by omega)).fwd K₂ hI₁.vals (fun i h1 h2 => aa i (by omega)) fun j _ hj => (pp j).trans (q _ _ (.inr ?_))
      have := L.mono (k := k + 1) (j := g) (by omega) (by omega)
      omega
    obtain rfl : k = g := by omega
    have a0 : rd m' .ga k = t := (aa k (Nat.le_refl _)).trans et
    have at_ : ∀ i < c, rd m' .gp (t + 1 + i) / 2 ^ 32 = rd m .st (p + 2 * i) ∧
        rd m' .gp (t + 1 + i) % 2 ^ 32 = rd m .st (p + 2 * i + 1) := fun i hi => by
      have ce := cell_eval (rd_lt m .st (p + 2 * i)) (rd_lt m .st (p + 2 * i + 1))
      rw [pp, h7 i (by omega)]; exact ⟨ce.2.1, ce.2.2.1⟩
    refine ⟨by omega, fun j h1 h2 => ?_, fun h9 => ?_⟩
    · rw [a0] at h1; rw [a1] at h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · unfold Pair; rw [pp, qt, cella.2.1, cella.2.2.1]; exact ⟨K₃.is ia, K₃.is ib⟩
      · obtain ⟨i, rfl⟩ : ∃ i, j = t + 1 + i := ⟨j - t - 1, by omega⟩
        unfold Pair; rw [(at_ i (by omega)).1, (at_ i (by omega)).2]
        exact ⟨K₃.is (hs i (by omega)).1, K₃.is (hs i (by omega)).2⟩
    · rw [a0, pp, qt, cella.2.1, cella.2.2.1]
      refine (h fun i hi => ?_).fwd K₃ hI.vals ia ib
      have := h9 (t + 1 + i) (by omega) (by omega)
      rw [(at_ i hi).1, (at_ i hi).2] at this
      exact this.back K₃ hI.vals (hs i hi).1 (hs i hi).2

end Soulgem.R
