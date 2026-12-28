module

public import Soulgem.Checker.Evaluate.InternOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}

theorem wp_proofs (ho : ∀ j < n, Outside B (prog X) j) (hI : Inv m G B) {r t : Nat} {e : Exp} {a : Nat}
    {l : Loc} (he : ∀ m' v w, e.eval m' (set (set l r v) t w) = a ∧ e.eval m' (set l r v) = a)
    (he' : e.eval m l = a) (ha : (G.name a).isSome) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' G' l', (∀ F, Step m G B m' G' F) → rd m' .pr (rd m' .ci a) ≠ 0 →
      l' r = rd m' .pr (rd m' .ci a) → (∀ y, y ≠ r → y ≠ t → l' y = l y) →
      ((∀ i, rd m' .st i = rd m .st i) ∨ rd m .pr (rd m .ci a) = 0) → Q m' l') :
    wp (prog X) (fun _ => True) n (mkcappP.proofs r e t) Q m l := by
  refine wp_seq (wp_set (wp_when (fun h => wp_seq (call_of (R := fun m' _ => ∃ G', (∀ F, Step m G B m' G' F) ∧
    rd m' .pr (rd m' .ci a) ≠ 0) (fun j hj => ?_) fun m' x ⟨G', S, h2⟩ => wp_set ?_)) fun h => ?_))
  · simp only [List.map_cons, List.map_nil, (he _ _ 0).2]
    exact (ho j hj).marks m G a hI ha
  · evloc [he'] at h
    refine hQ m' G' _ S h2 ?_ (fun y h3 h4 => by simp only [set, h3, h4, ite_false]) (.inr h)
    evloc [he', (he _ _ _).1]
  · evloc [he'] at h
    refine hQ m G _ (fun F => .refl hI F) h ?_ (fun y h3 _ => by simp only [set, h3, ite_false])
      (.inl fun _ => rfl)
    evloc [he']

theorem vec_congr {p c : Nat} (h : ∀ j < c, rd m' .st (p + j) = rd m .st (p + j)) :
    vec m' p c = vec m p c :=
  List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

theorem wp_blanks {p c x : Nat} {l : Loc} (hp : p ≤ 2 ^ 31) (hc : c < 4096) (l2 : l 2 = p) (l3 : l 3 = c) (l5 : l 5 = x)
    (hx : x < 2 ^ 64) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', (∀ y, y ≠ 5 → y ≠ 6 → l' y = l y) → (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) →
      (∀ i < 2 ^ 32, i < p ∨ p + c ≤ i → rd m' .st i = rd m .st i) →
      (∀ j < c, rd m' .st (p + j) = if x.testBit j then 1 else rd m .st (p + j)) → Q m' l') :
    wp (prog X) (fun _ => True) n mkcappP.blanks Q m l := by
  refine wp_bits (V := fun i => x.testBit i) (b := 0) (W := x) (J := fun q m' l' => (∀ y, y ≠ 5 → y ≠ 6 → l' y = l y) ∧
    (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) ∧ (∀ i < 2 ^ 32, i < p ∨ p + c ≤ i → rd m' .st i = rd m .st i) ∧
    ∀ j < c, rd m' .st (p + j) = if j < q ∧ x.testBit j then 1 else rd m .st (p + j))
    ⟨hx, fun i _ => by rw [Nat.zero_add]⟩ ?_ ?_ ?_ ?_ l5 ?_
  · rintro a b m' l' h hn ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun j hj => (h4 j hj).trans ?_⟩
    by_cases hb : x.testBit j
    · have := hn j
      by_cases h5 : j < a
      · rw [ite_eq_left ⟨h5, hb⟩, ite_eq_left ⟨by omega, hb⟩]
      · by_cases h6 : j < b
        · exact absurd hb (this (by omega) h6)
        · rw [ite_eq_right (fun h => h5 h.1), ite_eq_right (fun h => h6 h.1)]
    · rw [ite_eq_right (fun h => hb h.2), ite_eq_right (fun h => hb h.2)]
  · rintro a m' l' v ⟨h1, h⟩
    exact ⟨fun y h5 h6 => by rw [set, ite_eq_right h5]; exact h1 y h5 h6, h⟩
  · rintro k - a m' l' - ha a64 hb ⟨h1, h2, h3, h4⟩
    rw [Nat.zero_add] at hb h4 ⊢
    have g3 : l' 3 = c := (h1 3 (by decide) (by decide)).trans l3
    have g2 : l' 2 = p := (h1 2 (by decide) (by decide)).trans l2
    refine wp_seq (wp_set (wp_when (fun hd => wp_store ⟨⟨fun y h5 h6 => ?_, fun c hc i => ?_, fun i hi h => ?_, fun j hj => ?_⟩, rfl⟩)
      fun hd => ⟨⟨fun y h5 h6 => ?_, h2, h3, fun j hj => ?_⟩, rfl⟩)) <;>
      evloc [ha, g2, g3] at hd ⊢
    · rw [ite_eq_right h6]; exact h1 y h5 h6
    · rw [rd_wr_col hc]; exact h2 c hc i
    · rw [rd_wr_ne _ _ _ (by omega)]; exact h3 i hi h
    · by_cases e : j = a
      · subst e
        rw [ite_eq_left ⟨by omega, hb⟩, show (p + j) % 2 ^ 64 = p + j by omega, rd_wr_same]; rfl
      · rw [rd_wr_ne _ _ _ (by omega), h4 j hj]
        by_cases h5 : j < a
        · by_cases h6 : x.testBit j
          · rw [ite_eq_left ⟨h5, h6⟩, ite_eq_left ⟨by omega, h6⟩]
          · rw [ite_eq_right (fun h => h6 h.2), ite_eq_right (fun h => h6 h.2)]
        · rw [ite_eq_right (fun h => h5 h.1), ite_eq_right (fun h => h5 (by omega))]
    · rw [ite_eq_right h6]; exact h1 y h5 h6
    · rw [h4 j hj]
      by_cases h6 : x.testBit j
      · by_cases h5 : j < a
        · rw [ite_eq_left ⟨h5, h6⟩, ite_eq_left ⟨by omega, h6⟩]
        · rw [ite_eq_right (fun h => h5 h.1), ite_eq_right (fun h => h5 (by omega))]
      · rw [ite_eq_right (fun h => h6 h.2), ite_eq_right (fun h => h6 h.2)]
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j _ => by rw [ite_eq_right (fun h => absurd h.1 (Nat.not_lt_zero j))]⟩
  · rintro m' l' ⟨h1, h2, h3, h4⟩
    refine hQ m' l' h1 h2 h3 fun j hj => (h4 j hj).trans ?_
    by_cases h6 : x.testBit j
    · have : j < 64 := Nat.lt_of_not_le fun h => by
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))] at h6; cases h6
      rw [ite_eq_left ⟨by omega, h6⟩, ite_eq_left h6]
    · rw [ite_eq_right (fun h => h6 h.2), ite_eq_right h6]

theorem mkcapp_ok (ho : ∀ j < n, Outside B (prog X) j) (hi : ∀ j < n, InternSpec B (prog X) j) :
    ConSpec B (prog X) n .mkcapp False := by
  intro m G a l p c nm us hI hc ha hl hp hpc hargs
  have nmS := hI.con _ _ _ _ hc
  refine wp_seq (wp_set (wp_seq ?_))
  have hv := hI.vsp
  have rest : ∀ m₁ G₁ l₁, (∀ F, StepBut B m G p c m₁ G₁ F) → (∀ i, rd m₁ .st i = rd m .st i) → l₁ 0 = a → l₁ 1 = l →
      l₁ 2 = p → l₁ 3 = c → l₁ 4 = 0 →
      wp (prog X) (fun _ => True) n (.ite (.not (&4 ≐ #0)) (0 ≔ &4) (
        need (&3 ≺ #4096) ;; mkcappP.proofs 5 &0 6 ;; 5 ≔ .low 48 &5 ;; mkcappP.blanks ;;
        .call 0 .intern [#(8 * 2 ^ 28) ⊞ .shl 16 &3, &0, &1, &2, &3]))
        (fun m' l => ∃ G', (∀ F, StepBut B m G p c m' G' F) ∧ (l 0 = 0 ∧ False ∧ (∀ i, rd m' .st i = rd m .st i) ∨
          l 0 ≠ 0 ∧ Ok (B := B) m' G' (Ap m' G' (fun _ f => f = .const nm us) (vec m p c)) (l 0))) m₁ l₁ := by
    intro m₁ G₁ l₁ S₁ st₁ e0 e1 e2 e3 e4
    have K₁ := (S₁ 0).grow
    refine wp_ite (fun h => absurd e4 h) fun _ => wp_seq (wp_need fun h3 => wp_seq ?_)
    evloc [e3] at h3
    refine wp_proofs (r := 5) (t := 6) (e := &0) (l := l₁) (a := a) ho (S₁ 0).inv (fun m' v w => ⟨?_, ?_⟩) e0
      (by rw [K₁.ghost.name nmS]; rfl) fun m₂ G₂ l₂ S₂ hpr e5 f st₂ => ?_
    · evloc [e0]
    · evloc [e0]
    have S : ∀ F, StepBut B m G p c m₂ G₂ F := fun F => (S₁ F).trans (S₂ F).but
    have K := (S 0).grow
    have hst : ∀ j < c, rd m₂ .st (p + j) = rd m .st (p + j) := fun j hj => by
      rcases st₂ with h | h
      · exact (h _).trans (st₁ _)
      · rcases hpc with h' | h'
        · rw [(S₂ 0).st _ (by rw [(S₁ 0).vsp]; omega), st₁]
        · rw [K₁.fixed .ci (by simp), K₁.marks h'] at h; exact absurd h h'
    have hd : (8 * 2 ^ 28 + c * 2 ^ 16 % 2 ^ 64) % 2 ^ 64 = 8 * 2 ^ 28 + c * 2 ^ 16 := by omega
    have bit : ∀ j, (rd m₂ .pr (rd m₂ .ci a) % 2 ^ 48).testBit j ↔ marked m₂ a j := fun j => by
      rw [Nat.testBit_mod_two_pow, marked]; simp
    refine wp_seq (wp_set (wp_seq (wp_blanks hp h3 ?_ ?_ rfl ?_ fun m₃ l₃ f₃ q₃ o₃ new => ?_)))
    · exact (f 2 (by decide) (by decide)).trans e2
    · exact (f 3 (by decide) (by decide)).trans e3
    · evloc; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    evloc [e5] at new
    obtain ⟨I₃, K₂₃⟩ := (S 0).inv.quiet (m' := m₃) (fun c _ h _ => q₃ c h) (fun i _ _ => q₃ _ (by decide) i)
      (by rw [show vsp m₃ = vsp m₂ from q₃ _ (by decide) 3]; exact (S 0).inv.vsp)
    have S₃ : ∀ F, StepBut B m G p c m₃ G₂ F := fun F => (S F).trans ⟨I₃, K₂₃, fun i _ => q₃ _ (by decide) i,
      fun i hi h => o₃ i (by rw [(S 0).vsp] at hi; omega) h, q₃ _ (by decide) 3, q₃ _ (by decide) 4⟩
    have hpr₃ : rd m₃ .pr (rd m₃ .ci a) ≠ 0 := by rw [q₃ _ (by decide), q₃ _ (by decide)]; exact hpr
    have e : ∀ y, y ≠ 5 → y ≠ 6 → l₃ y = l₁ y := fun y h5 h6 => by
      rw [f₃ y h5 h6, set, ite_eq_right h5]; exact f y h5 h6
    classical
    replace bit : ∀ j < c, rd m₃ .st (p + j) = if marked m₂ a j then 1 else rd m .st (p + j) := fun j hj => by
      rw [new j hj, hst j hj]
      by_cases h : marked m₂ a j
      · rw [ite_eq_left h, ite_eq_left ((bit j).mpr h)]
      · rw [ite_eq_right h, ite_eq_right (mt (bit j).mp h)]
    refine call_of (R := fun m' r => ∃ G', (∀ F, StepBut B m G p c m' G' F) ∧ r ≠ 0 ∧
      Ok (B := B) m' G' (Ap m' G' (fun _ f => f = .const nm us) (vec m p c)) r) (fun j hj => ?_)
      fun m' r ⟨G', S', h⟩ => ⟨G', S', .inr (by simpa only [set, ite_true] using h)⟩
    evloc [e 0 (by decide) (by decide), e 1 (by decide) (by decide),
      e 2 (by decide) (by decide), e 3 (by decide) (by decide), e0, e1, e2, e3, hd]
    refine wp_mono (hi j hj m₃ G₂ _ a l p c I₃ (by omega) (by omega)
      (by omega) ha hl hp (fun j hj => ?_) fun m' v K' b1 b2 b3 b4 _ b6 => ?_) ?_
    · rw [bit j hj]
      split
      · exact ⟨by decide, I₃.blank.1⟩
      · next hm =>
        rcases hargs j hj with h | ⟨-, h, h'⟩
        · exact (S₃ 0).grow.is h
        · exact absurd ((K.marked h).mpr h') hm
    · have hpr' : rd m' .pr (rd m' .ci a) ≠ 0 := by rw [K'.fixed .ci (by simp), K'.marks hpr₃]; exact hpr₃
      refine .capp (by omega) (by rw [b3, b4]; exact K₂₃.ghost.con (K.ghost.con hc)) (by rwa [b3]) fun j hj hm => ?_
      rw [b2] at hj; rw [b3] at hm
      rw [b6 j hj, bit j hj, ite_eq_left ((K₂₃.marked hpr).mp ((K'.marked hpr₃).mp hm))]
    · rintro m₄ l₄ ⟨G₄, S₄, b1, b2, b3, b4, b5, b6, -⟩
      generalize l₄ 0 = r at *
      have K₄ := (S₄ 0).grow
      refine ⟨G₄, fun F => (S₃ F).trans (S₄ F).but, Nat.pos_iff_ne_zero.mp b1.1, b1,
        fun w s hs hg => ⟨s, ?_, .refl s⟩⟩
      obtain ⟨_, ts, rfl, h1, rfl⟩ := hs
      obtain ⟨len, h2⟩ := List.forall₂_iff_get.mp h1
      have len : ts.length = c := by rw [← len, vec, List.length_map, List.length_range]
      have con₄ : G₄.con a l = some (nm, us) := K₄.ghost.con ((S₃ 0).grow.ghost.con hc)
      refine .capp ts (by omega) (by rw [b4, b5]; exact con₄) (len.trans b3.symm) fun j hj => ?_
      have hj' : j < c := len ▸ hj
      obtain ⟨cl, hv⟩ := h2 j (by rw [vec, List.length_map, List.length_range]; exact hj') hj
      simp only [vec, List.get_eq_getElem, List.getElem_map, List.getElem_range] at cl hv
      rw [b6 j hj', bit j hj']
      by_cases hm : marked m₂ a j
      · rw [ite_eq_left hm]
        refine .blank (S₄ 0).inv.blank.2.1 ((S₄ 0).inv.proofs a nm ((S₄ 0).inv.con _ _ _ _ con₄) ?_ j
          ((K₄.marked hpr₃).mpr ((K₂₃.marked hpr).mpr hm)) w.toWorld us ts hg hj) cl
        rw [K₄.fixed .ci (by simp), K₄.marks hpr₃]; exact hpr₃
      · rw [ite_eq_right hm]
        refine hv.resolve_left fun h0 => ?_
        rcases hargs j hj' with h | ⟨-, h, h'⟩
        · exact absurd h0 (Nat.pos_iff_ne_zero.mp h.1)
        · exact hm ((K.marked h).mpr h')
  refine wp_when (fun _ => ?_) fun _ => rest m G _ (fun F => (Step.refl hI F).but) (fun _ => rfl) rfl rfl rfl rfl rfl
  refine call_of (fun j hj => (ho j hj).conlit m G a l p c nm us hI hc ha hl hp hpc hargs)
    fun m₁ r ⟨G₁, S₁, h⟩ => ?_
  rcases h with ⟨h0, -, h⟩ | ⟨h0, h⟩
  · exact rest m₁ G₁ _ S₁ h rfl rfl rfl rfl h0
  · refine wp_ite (fun _ => wp_set ⟨G₁, S₁, .inr ?_⟩) fun h' => absurd ?_ h'
    · evloc; exact ⟨h0, h⟩
    · simpa only [Cnd.holds, Exp.eval, set, ite_true] using h0

end Soulgem.R
