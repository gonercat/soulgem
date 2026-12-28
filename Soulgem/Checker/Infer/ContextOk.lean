module

public import Soulgem.Checker.Infer.Spec

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Tabs B] {X : Fn → Stmt} {k n I F sp : Nat} {m m' : Mem} {G G' : Ghost}
  {E τ : Nat → Nat} {tt : Tree}

theorem own_seen (hq : ∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i) : ∀ c ∈ .cx :: .st :: seen, ∀ i, rd m' c i = rd m c i :=
  fun c hc => hq c (by revert c; decide) (by revert c; decide)

theorem own_grow (hq : ∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i)
    (hg : ∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) : Grow m G m' G :=
  .of_seen (fun c hc => own_seen hq c (.tail _ (.tail _ hc))) fun i hi => hg i (by omega) (by omega) (by omega)

theorem own_step (H : Hosts B) (hI : Inv m G B) (hq : ∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i)
    (hg : ∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) (p : Pairs m m')
    (hR : Rows m' G B) : Step m G B m' G F :=
  hI.of_seen (own_seen hq) (fun i hi => hg i (by omega) (by omega) (by omega)) (H.put hI.toCore (own_grow hq hg) p hI.tabs hR hq hg) F

theorem stat_own (hq : ∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i)
    (hg : ∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) (I : Nat) (t : Tree)
    (h : Stat.seen B m G I t) : Stat.seen B m' G I t :=
  Stat.keep (own_grow hq hg) (hg 4 (by decide) (by decide) (by decide)) (fun i hi => by
    obtain ⟨h1, h2⟩ := Stat.high i hi; exact hg i (by omega) (by omega) h2) h

theorem rows_own (H : Hosts B) (hI : Inv m G B) (hq : ∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i)
    (hg : ∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) (p : Pairs m m')
    (hr : ∀ c ∈ [Col.gk, .gt, .gv, .m4], ∀ i, rd m' c i = rd m c i) : Rows m' G B :=
  (H.get hI.tabs).fwd (own_grow hq hg) hI.toCore ⟨Nat.le_of_eq (hg 2 (by decide) (by decide) (by decide)).symm,
    fun _ _ h => .inl h⟩ p rfl (stat_own hq hg) (fun c hc => by
      by_cases h : c ∈ [Col.gk, .gt, .gv, .m4]
      · exact hr c h
      · exact hq c (by revert hc h; cases c <;> decide) (by rintro rfl; simp at hc))
    (fun v iv => .inl ⟨⟨iv.1, Nat.lt_of_lt_of_eq iv.2 (hg 0 (by decide) (by decide) (by decide))⟩, hr .m4 (by simp) v⟩)
    ((own_grow (G := G) hq hg).is ⟨by decide, hI.blank.1⟩)

theorem m4_step (H : Hosts B) (hI : Inv m G B) {v r : Nat} (iv : Is m v) (h1 : v ≠ 1) (ir : Is m r)
    (h : M4Ok m G B v r) : Step m G B (wr m .m4 v r) G F := by
  have e : ∀ c, c ≠ .m4 → ∀ i, rd (wr m .m4 v r) c i = rd m c i := fun c hc _ => rd_wr_col hc ..
  have hq : ∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd (wr m .m4 v r) c i = rd m c i := fun c hc _ => e c (by rintro rfl; exact hc (by decide))
  have hg : ∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd (wr m .m4 v r) .gl i = rd m .gl i := fun i _ _ _ => e _ (by decide) i
  have p : Pairs m (wr m .m4 v r) := ⟨Nat.le_of_eq (e _ (by decide) 8).symm, fun j _ => ⟨e _ (by decide) j, e _ (by decide) j⟩⟩
  have K := own_grow (G := G) hq hg
  have hs := stat_own (B := B) (G := G) hq hg
  have R := H.get hI.tabs
  have f : ∀ {t k x}, RowOk m G B t k x → RowOk (wr m .m4 v r) G B t k x := fun h =>
    h.fwd K hI.vals p hs (fun _ => id) fun x hx => (hI.hist _ x hx).2.2
  have es : ser (wr m .m4 v r) = ser m := e _ (by decide) 2
  have v32 : v % 2 ^ 32 = v := Nat.mod_eq_of_lt (Nat.lt_trans (hI.is_lt iv) (by decide))
  have r32 : r % Col.size .m4 = r := Nat.mod_eq_of_lt (Nat.lt_trans (hI.is_lt ir) (by decide))
  have cell : ∀ u < 2 ^ 32, rd (wr m .m4 v r) .m4 u = if u = v then r else rd m .m4 u := fun u hu => by
    rw [rd_wr, v32, Nat.mod_eq_of_lt hu, r32]; simp only [true_and]
  refine own_step H hI hq hg p {
    term := fun t tt ht => ⟨(R.term t tt ht).1, (R.term t tt ht).2.same rfl fun c hc => e c (by rintro rfl; simp at hc)⟩
    sorts := R.sorts
    kept := fun i => by
      rw [es, e _ (by decide), e _ (by decide), e _ (by decide)]; exact ⟨(R.kept i).1, f (R.kept i).2⟩
    blank := by rw [cell 1 (by decide), ite_eq_right (Ne.symm h1)]; exact R.blank
    types := fun u iu h0 => by
      have iu' : Is m u := ⟨iu.1, Nat.lt_of_lt_of_eq iu.2 (e .gl (by decide) 0)⟩
      rw [cell u (Nat.lt_trans (hI.is_lt iu') (by decide))] at h0 ⊢
      by_cases e : u = v
      · subst e; rw [ite_eq_left rfl]; exact ⟨K.is ir, h.fwd K hI.vals p hs iu' ir⟩
      · rw [ite_eq_right e] at h0 ⊢
        obtain ⟨a, b⟩ := R.types u iu' h0
        exact ⟨K.is a, b.fwd K hI.vals p hs iu' a⟩ }

theorem tc_SI (H : Hosts B) (hI : Inv m G B) {i v : Nat} (hi : F ≤ i) (h32 : i < 2 ^ 32) :
    SI m G B (wr m .tc i v) G F sp := by
  have hq : ∀ c, c ∉ wrote → c ≠ .gl → ∀ j, rd (wr m .tc i v) c j = rd m c j := fun c hc _ j =>
    rd_wr_col (by rintro rfl; exact hc (by decide)) ..
  have hg : ∀ j, rd (wr m .tc i v) .gl j = rd m .gl j := fun j => rd_wr_col (by decide) ..
  have p : Pairs m (wr m .tc i v) := ⟨Nat.le_of_eq (hg 8).symm, fun j _ => ⟨rd_wr_col (by decide) .., rd_wr_col (by decide) ..⟩⟩
  exact {
    step := own_step H hI hq (fun j _ _ _ => hg j) p (rows_own H hI hq (fun j _ _ _ => hg j) p fun c hc j =>
      rd_wr_col (by rintro rfl; simp at hc) ..)
    tc := fun j hj => rd_wr_ne _ _ _ (by omega)
    kept := fun j _ _ _ => rd_wr_col (by decide) ..
    pairs := p
    me := hg 9
    seen := stat_own hq fun j _ _ _ => hg j }

theorem cx_SI (hI : Inv m G B) {i v : Nat} (hi : F ≤ i) (h32 : i < 2 ^ 32) (hk : i < border ∨ sp ≤ i) :
    SI m G B (wr m .cx i v) G F sp := by
  refine { SI.of (sp := 0) (cx_step hI hi h32) (apart_wr (fun _ => by decide) (fun h => by cases h)) (fun j _ h2 => by omega) with
    kept := fun j h1 h2 h3 => rd_wr_ne _ _ _ (by rcases hk with h | h <;> omega) }

theorem zero_add_cell {s : Nat} (hs : s < 2 ^ 32) : (s * 2 ^ 32 % 2 ^ 64 + 0) % 2 ^ 64 % 2 ^ 64 / 2 ^ 32 = s := by omega

abbrev IP (X : Fn → Stmt) := inferProg X

theorem scope_SI (hs : ScopeSpec B (IP X) k) (hP : Spares (IP X) outer own (8 :: 9 :: Stat.gls B)) (hI : Inv m G B)
    {j v : Nat} {E : Nat → Nat} (hj : G.hist j = some (E, I)) (hv : v < 2 ^ 32) :
    Runs (IP X) k .scope [j, v] m fun m' r => ∃ G', (∀ F sp, SI m G B m' G' F sp) ∧ r < 2 ^ 32 ∧
      G'.hist r = some (pushN v E, I) := by
  refine wp_mono ((hs m G j v E I hI hj hv).apart hP) ?_
  rintro m' l ⟨⟨G', S, h⟩, a⟩
  have := ((S 0).inv.hist _ _ h).2.1
  exact ⟨G', fun F sp => .all S a, Nat.lt_of_le_of_lt this (S 0).inv.ser, h⟩

theorem cell_back {s v : Nat} (hv : v < 2 ^ 32) : (s * 2 ^ 32 + v) / 2 ^ 32 = s ∧ (s * 2 ^ 32 + v) % 2 ^ 32 = v := by
  omega

theorem CtxOk.push (c : CtxOk m G n E τ I) (S : SI m G B m' G' (n + 1) sp) {y D r s : Nat} (h1 : n + 1 + 1 < border)
    (hy : Is m' y) (hD : Is m' D) (hv : y < 2 ^ 32 ∧ D < 2 ^ 32)
    (e1 : rd m' .cx (n + 1) = r * 2 ^ 32 + y) (e2 : rd m' .tc (n + 1) = s * 2 ^ 32 + D)
    (hr : ∃ E', G'.hist r = some (pushN y E', I) ∧ ∀ j < n, E' j = E j)
    (hs : ∃ E', G'.hist s = some (pushN D (pushN y E'), I) ∧ E' (2 * n) = 0 ∧
      ∀ j < n, E' (2 * j) = τ j ∧ E' (2 * j + 1) = E j) : CtxOk m' G' (n + 1) (pushN y E) (pushN D τ) I := by
  have c' := c.step S (Nat.le_refl _)
  have d1 : (r * 2 ^ 32 + y) / 2 ^ 32 = r ∧ (r * 2 ^ 32 + y) % 2 ^ 32 = y := cell_back hv.1
  have d2 : (s * 2 ^ 32 + D) / 2 ^ 32 = s ∧ (s * 2 ^ 32 + D) % 2 ^ 32 = D := cell_back hv.2
  refine ⟨h1, c'.inst, c'.lt32, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> cases i with
    | zero => ?_
    | succ i => ?_
  · exact ⟨hy, hD⟩
  · exact c'.is i (by omega)
  · rw [Nat.sub_zero, e1, d1.2]; rfl
  · rw [Nat.add_sub_add_right]; exact c'.val i (by omega)
  · rw [Nat.sub_zero, e2, d2.2]; rfl
  · rw [Nat.add_sub_add_right]; exact c'.ty i (by omega)
  · obtain ⟨E', h, h'⟩ := hr
    rw [Nat.sub_zero, e1, d1.1]
    refine ⟨_, h, fun j hj => ?_⟩
    cases j with
    | zero => rfl
    | succ j => rw [Nat.zero_add]; exact h' j (by omega)
  · rw [Nat.add_sub_add_right]
    obtain ⟨E', h, h'⟩ := c'.vals i (by omega)
    exact ⟨E', h, fun j hj => by rw [h' j (by omega), Nat.add_right_comm]; rfl⟩
  · obtain ⟨E', h, h0, h'⟩ := hs
    rw [Nat.sub_zero, e2, d2.1]
    refine ⟨_, h, h0, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j => rw [Nat.zero_add]; exact h' j (by omega)
  · rw [Nat.add_sub_add_right]
    obtain ⟨E', h, h0, h'⟩ := c'.tys i (by omega)
    exact ⟨E', h, h0, fun j hj => by rw [Nat.add_right_comm]; exact h' j (by omega)⟩

theorem push_ok (H : Hosts B) (hP : Spares (IP X) outer own (8 :: 9 :: Stat.gls B)) (hs : ∀ j < k, ScopeSpec B (IP X) j) :
    PushSpec B (IP X) k := by
  rintro m G n E τ _ y D hI rfl c hy hD
  have y32 := Nat.lt_trans (hI.is_lt hy) (by decide : 2 ^ 31 < 2 ^ 32)
  have D32 := Nat.lt_trans (hI.is_lt hD) (by decide : 2 ^ 31 < 2 ^ 32)
  have hn := c.lt
  unfold border at hn
  have e0 : (n + 1 + 2 ^ 64 - 1) % 2 ^ 64 = n := by omega
  have e1 : (n + 1 + 1) % 2 ^ 64 = n + 1 + 1 := by omega
  obtain ⟨E₂, h2, h2'⟩ := c.vals 0 (Nat.zero_le _)
  obtain ⟨E₁, h1, h10, h1'⟩ := c.tys 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at h1 h2
  refine wp_seq (wp_need fun hb => wp_seq (call_eq (fun j hj => scope_SI (hs j hj) hP hI h1 y32) (by evloc; rw [e0]) ?_))
  rintro m₁ r₁ ⟨G₁, S₁, l₁, g₁⟩
  refine wp_seq (call_eq (fun j hj => scope_SI (hs j hj) hP (S₁ 0 0).step.inv g₁ D32) (by evloc) ?_)
  rintro m₂ r₂ ⟨G₂, S₂, l₂, g₂⟩
  have S₁₂ : ∀ F sp, SI m G B m₂ G₂ F sp := fun F sp => (S₁ F sp).trans (S₂ F sp) (Nat.le_refl _) (Nat.le_refl _)
  have c₂ := c.step (S₁₂ (n + 1) 0) (Nat.le_refl _)
  obtain ⟨E₂, h2, h2'⟩ := c₂.vals 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at h2
  refine wp_seq (call_eq (fun j hj => scope_SI (hs j hj) hP (S₁₂ 0 0).step.inv h2 y32) (by
    simp only [scopeOf]; evloc; rw [e0]) ?_)
  rintro m₃ r₃ ⟨G₃, S₃, l₃, g₃⟩
  have S₁₃ : ∀ F sp, SI m G B m₃ G₃ F sp := fun F sp => (S₁₂ F sp).trans (S₃ F sp) (Nat.le_refl _) (Nat.le_refl _)
  have g₂ := (S₃ 0 0).step.grow.ghost.hist g₂
  refine wp_seq (wp_store (wp_store ?_))
  simp only [cell]
  evloc
  obtain ⟨a1, a2, a3, a4⟩ := cell_eval l₃ y32
  obtain ⟨b1, b2, b3, b4⟩ := cell_eval l₂ D32
  rw [a1, b1]
  evloc at hb
  rw [e1] at hb
  have h32 : n + 1 < 2 ^ 32 := by omega
  have S₄ : ∀ sp, SI m₃ G₃ B (wr m₃ .cx (n + 1) (r₃ * 2 ^ 32 + y)) G₃ (n + 1) sp := fun sp =>
    cx_SI (S₁₃ 0 0).step.inv (Nat.le_refl _) h32 (.inl c.lt)
  have S₅ := fun sp => (S₄ sp).trans (tc_SI H (S₄ 0).step.inv (v := r₂ * 2 ^ 32 + D) (sp := sp) (Nat.le_refl _) h32)
    (Nat.le_refl _) (Nat.le_refl _)
  have S := fun sp => (S₁₃ (n + 1) sp).trans (S₅ sp) (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨G₃, S, c.push (S 0) hb ((S 0).step.grow.is hy) ((S 0).step.grow.is hD) ⟨y32, D32⟩ ?_ ?_ ⟨_, g₃, fun j hj => ?_⟩
    ⟨_, g₂, by simpa using h10, fun j hj => ?_⟩⟩
  · rw [rd_wr_col (by decide), rd_wr_same]; exact Nat.mod_eq_of_lt a4
  · rw [rd_wr_same]; exact Nat.mod_eq_of_lt b4
  · rw [h2' j (by omega), Nat.zero_add]
  · have := h1' j (by omega); rwa [Nat.zero_add] at this

theorem base_ok (H : Hosts B) (hP : Spares (IP X) outer own (8 :: 9 :: Stat.gls B)) (hs : ∀ j < k, ScopeSpec B (IP X) j)
    (hi : ∀ j < k, InstSpec B (IP X) j) (hI : Inv m G B) (h : (G.inst I).isSome) (h32 : I < 2 ^ 32) :
    Runs (IP X) k .base [I] m fun m' _ => ∃ G' E τ, Step m G B m' G' 0 ∧ rd m' .gl 9 = I ∧ CtxOk m' G' 0 E τ I := by
  refine wp_seq (call_eq (fun j hj => hi j hj m G I hI h) (by evloc) ?_)
  rintro m₁ r₁ ⟨G₁, E, S₁, g₁⟩
  have I₁ := (S₁ 0).inv
  have l₁ := Nat.lt_of_le_of_lt (I₁.hist _ _ g₁).2.1 I₁.ser
  refine wp_seq (call_eq (fun j hj => hs j hj m₁ G₁ r₁ 0 E I I₁ g₁ (by decide)) (by evloc) ?_)
  rintro m₂ r₂ ⟨G₂, S₂, g₂⟩
  have I₂ := (S₂ 0).inv
  have l₂ := Nat.lt_of_le_of_lt (I₂.hist _ _ g₂).2.1 I₂.ser
  have g₁ := (S₂ 0).grow.ghost.hist g₁
  refine wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))
  simp only [cell]
  evloc
  have hq : ∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd (wr m₂ .gl 9 I) c i = rd m₂ c i := fun c _ h _ => rd_wr_col h ..
  have hg : ∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd (wr m₂ .gl 9 I) .gl i = rd m₂ .gl i := fun i _ _ _ =>
    rd_wr_ne _ _ _ (by omega)
  have p : Pairs m₂ (wr m₂ .gl 9 I) := ⟨Nat.le_of_eq (rd_wr_ne _ _ _ (by decide)).symm, fun j _ =>
    ⟨rd_wr_col (by decide) .., rd_wr_col (by decide) ..⟩⟩
  have S₃ : Step m₂ G₂ B (wr m₂ .gl 9 I) G₂ 0 := own_step H I₂ hq hg p (rows_own H I₂ hq hg p fun c hc i =>
    rd_wr_col (by rintro rfl; simp at hc) ..)
  have S₄ := cx_SI (F := 0) (sp := 0) S₃.inv (v := (r₁ * 2 ^ 32 % 2 ^ 64 + 0) % 2 ^ 64) (Nat.zero_le 0) (by decide)
    (.inl (by decide))
  have S₅ := tc_SI (F := 0) (sp := 0) H S₄.step.inv (v := (r₂ * 2 ^ 32 % 2 ^ 64 + 0) % 2 ^ 64) (Nat.zero_le 0) (by decide)
  have S := (((S₁ 0).trans (S₂ 0) (Nat.le_refl _)).trans S₃ (Nat.le_refl _)).trans
    (S₄.step.trans S₅.step (Nat.le_refl _)) (Nat.le_refl _)
  refine ⟨G₂, fun _ => 0, fun _ => 0, S, ?_, by decide, (S.inv.hist _ _ g₁).2.2, h32, fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ => ⟨E, ?_, fun j hj => by omega⟩,
    fun i _ => ⟨pushN 0 E, ?_, by rw [Nat.zero_sub]; rfl, fun j hj => by omega⟩⟩
  · rw [rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_same]; exact Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))
  · rw [Nat.zero_sub, rd_wr_col (by decide), rd_wr_same]; exact (zero_add_cell l₁).symm ▸ g₁
  · rw [Nat.zero_sub, rd_wr_same]; exact (zero_add_cell l₂).symm ▸ g₂

end Soulgem.R
