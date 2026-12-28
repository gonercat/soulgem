module

public import Soulgem.Checker.Equality.StackOk
public import Soulgem.Checker.Equality.ValueOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] [Host B] {P : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}
  {l : Loc} {a b v y sp : Nat} {Q : Mem → Loc → Prop}

theorem wp_nay {m₀ : Mem} {G₀ : Ghost} (S : Step m₀ G₀ B m G border) : wp P (fun _ => True) n (0 ≔ #0) (fun m' _ => ∃ G', Step m₀ G₀ B m' G' border) m l :=
  wp_set ⟨G, S⟩

theorem wp_noPairs (hI : Inv m G B) (hQ : ∀ m', Step m G B m' G border → Q m' l) : wp P (fun _ => True) n noPair Q m l :=
  wp_store (hQ _ (st_step (F := border) hI hI.vsp (show gap < 2 ^ 32 by decide)))

theorem wp_no (hI : Inv m G B) : wp P (fun _ => True) n (0 ≔ #0) (fun m' _ => ∃ G', Inv m' G' B) m l := wp_set ⟨G, hI⟩

theorem border_ok : border ≤ border ∧ border ≤ 2 ^ 31 := by decide

theorem eqproof_ok (hP : Mine P) (hB : Beyond B P) : Moves B P .eqproof := by
  intro m₀ G as n hI₀
  refine hP.run (wp_seq (wp_noPairs hI₀ fun m S₀ => ?_))
  have hI := S₀.inv
  generalize args as = l
  refine wp_ite (fun ⟨ia, ib⟩ => ?_) fun _ => wp_nay S₀
  ev
  generalize ea : l 0 = a at *
  generalize eb : l 1 = b at *
  refine wp_seq (call_to (vs := [a, border]) (by ev; rw [ea]) (fun _ _ =>
    isproof_ok hP hB _ m G a hI ia border_ok.1 border_ok.2) ?_)
  rintro m₁ r₁ ⟨G₁, S₁, h1⟩
  refine wp_ite (fun _ => wp_nay (S₀.trans S₁ (Nat.le_refl _))) fun r1 => ?_
  ev
  refine wp_seq (call_to (vs := [b, border]) (by ev; rw [eb]) (fun _ _ =>
    isproof_ok hP hB _ m₁ G₁ b S₁.inv (S₁.grow.is ib) border_ok.1 border_ok.2) ?_)
  rintro m₂ r₂ ⟨G₂, S₂, h2⟩
  have S₀₂ := (S₀.trans S₁ (Nat.le_refl _)).trans S₂ (Nat.le_refl _)
  refine wp_ite (fun _ => wp_nay S₀₂) fun r2 => ?_
  ev
  have K := S₁.grow.trans S₂.grow
  have ib₁ := S₁.grow.is ib
  refine call_to (vs := [a, b]) (by ev; rw [ea, eb]) (fun _ _ => eqrow_ok hP S₂.inv (.inr ⟨K.is ia, K.is ib,
    .proofs ((h1 r1).2.fwd K hI.vals ia) ((h2 r2).2.fwd S₂.grow S₁.inv.vals ib₁) ?_ ?_⟩)) fun m' _ h => ⟨_, S₀₂.trans (h.step _) (Nat.le_refl _)⟩
  · rw [K.kind ia]; exact (h1 r1).1
  · rw [S₂.grow.kind ib₁]; exact (h2 r2).1

omit [Tabs B] [Host B] in
theorem wp_arg {N c i x v : Nat} (h1 : l N = cnt m v) (h2 : l c = rd m .vc v) (h3 : l i < 4096)
    (hQ : Q m (set l x (arg m v (l i)))) : wp P (fun _ => True) n (ifArg &N &c &i x) Q m l := by
  have : rd m .vc v < 2 ^ 32 := rd_lt m .vc v
  refine wp_ite (fun h => wp_set ?_) fun h => wp_set ?_ <;> evloc [h1] at h ⊢
  · rw [arg, ite_eq_left h] at hQ; rw [h2]; exact hQ
  · rw [arg, ite_eq_right h] at hQ; rw [h2, Nat.mod_eq_of_lt (by omega)]; exact hQ

omit [Tabs B] [Host B] in
theorem Fill.literal {W : Named B} {t : Tree} (h : Fill m G W v t) (k : kind m v = 3 ∨ kind m v = 4) :
    G.leaf (kind m v) (rd m .va v) (rd m .vb v) = some t := by
  cases h with
  | leaf _ _ h _ => exact h
  | _ => omega

theorem eqcong_ok (hP : Mine P) (hB : Beyond B P) : Moves B P .eqcong := by
  intro m G as n hI
  refine hP.run ?_
  generalize args as = l
  refine wp_ite (fun ⟨ia, ib, hh⟩ => ?_) fun _ => wp_nay (.refl hI _)
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  ev
  generalize ea : l 0 = a at *
  generalize eb : l 1 = b at *
  have hk : kind m b = kind m a := by unfold kind; omega
  have hn : cnt m b = cnt m a := by unfold cnt; rw [hh]
  let Head : Prop := ((6 ≤ kind m a ∧ kind m a ≤ 8 ∨ kind m a = 10) ∧ rd m .va b = rd m .va a ∧ rd m .vb b = rd m .vb a ∨
      kind m a = 9 ∧ EqV m G B (rd m .va a) (rd m .va b)) ∧ (kind m a = 10 → EqV m G B (rd m .vc a) (rd m .vc b))
  have ek : rd m .vh a / 2 ^ 28 = kind m a := rfl
  rw [ek]
  refine wp_ite (fun h2 => ?_) fun _ => ?_
  · ev
    refine wp_seq (call_to (vs := [a, b]) (by ev; rw [ea, eb]) (fun k _ => hB.ncmp k m G a b hI ia ib h2 (hk.trans h2)) ?_)
    rintro m₁ r₁ ⟨G₁, S₁, h1⟩
    refine wp_ite (fun h0 => ?_) fun _ => wp_nay S₁
    ev
    exact call_to (vs := [a, b]) (by ev; rw [ea, eb]) (fun _ _ => eqrow_ok hP S₁.inv
      (.inr ⟨S₁.grow.is ia, S₁.grow.is ib, (h1 h0).fwd S₁.grow hI.vals ia ib⟩)) fun m' _ h => ⟨_, S₁.trans (h.step _) (Nat.le_refl _)⟩
  refine wp_ite (fun ⟨h3, hv⟩ => ?_) fun _ => wp_seq ?_
  · replace h3 : kind m a = 3 ∨ kind m a = 4 := h3
    ev
    rw [ea, eb] at hv
    have va := rd_lt m .va a
    have vb := rd_lt m .va b
    have vn := rd_lt m .vb a
    simp only [Col.size] at va vb vn
    refine wp_seq (wp_set (wp_seq (wp_loop (fun m' l => m = m' ∧ l 0 = a ∧ l 1 = b ∧ l 9 ≤ rd m .vb a ∧
      ∀ i < l 9, rd m .nb (rd m .va a + i) = rd m .nb (rd m .va b + i)) ?_ ?_ ?_)))
    · exact ⟨rfl, ea, eb, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · rintro k - _ l₁ ⟨rfl, j0, j1, j9, je⟩ ⟨h1, h2⟩
      ev
      rw [j0] at h1
      rw [j0, j1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      refine wp_set ?_
      ev
      rw [show (l₁ 9 + 1) % 2 ^ 64 = l₁ 9 + 1 by omega]
      refine ⟨j0, j1, by omega, fun i hi => ?_⟩
      by_cases e : i = l₁ 9
      · rw [e]; exact h2
      · exact je i (by omega)
    · rintro _ l₁ ⟨rfl, j0, j1, j9, je⟩ -
      refine wp_ite (fun h9 => ?_) fun _ => wp_nay (.refl hI _)
      ev
      rw [j0] at h9
      rw [h9] at je
      have hl := hB.texts hI h3 je
      refine call_to (vs := [a, b]) (by ev; rw [j0, j1]) (fun _ _ => eqrow_ok hP hI (.inr ⟨ia, ib,
        .of_fill (by omega) (by omega) fun W t s f1 f2 g1 g2 => ?_⟩)) fun m' _ h => ⟨_, h.step _⟩
      have e1 := f1.literal h3
      have e2 := f2.literal (hk ▸ h3)
      rw [hk, ← hv, ← hl, e1] at e2
      cases e2
      exact f1.same f1 g1 g2
  refine wp_mono (Q' := fun m' l => m = m' ∧ l 0 = a ∧ l 1 = b ∧ (l 5 ≠ 0 → Head)) ?_ ?_
  · refine wp_ite (fun h => ?_) fun h => wp_when (fun h1 => wp_ite (fun h2 => ?_) fun h2 => wp_when (fun h3 => wp_set ?_)
      fun _ => ?_) fun _ => ?_
    all_goals ev
    · refine call_to (vs := [rd m .va a, rd m .va b]) (by ev; rw [ea, eb]) (fun _ _ => eqsame_ok hP hI _ _) ?_
      rintro _ r ⟨rfl, hr⟩
      ev
      exact ⟨ea, eb, fun h0 => ⟨.inr ⟨h, (hr h0).2.2⟩, fun h => by omega⟩⟩
    · refine call_to (vs := [rd m .vc a, rd m .vc b]) (by ev; rw [ea, eb]) (fun _ _ => eqsame_ok hP hI _ _) ?_
      rintro _ r ⟨rfl, hr⟩
      ev
      rw [ea, eb] at h1
      exact ⟨ea, eb, fun h0 => ⟨.inl ⟨.inr h2, h1.1.symm, h1.2.symm⟩, fun _ => (hr h0).2.2⟩⟩
    · rw [ea, eb] at h1
      exact ⟨ea, eb, fun _ => ⟨.inl ⟨.inl (by omega), h1.1.symm, h1.2.symm⟩, fun h => by omega⟩⟩
    · exact ⟨ea, eb, fun h => absurd rfl h⟩
    · exact ⟨ea, eb, fun h => absurd rfl h⟩
  rintro _ l₁ ⟨rfl, k0, k1, k5⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))
  ev
  rw [k0, k1]
  have hc : cnt m a < 4096 := Nat.mod_lt _ (by decide)
  refine wp_loop (fun m' l => m = m' ∧ l 0 = a ∧ l 1 = b ∧ l 6 = cnt m a ∧ l 7 = rd m .vc a ∧ l 8 = rd m .vc b ∧
    l 9 ≤ cnt m a ∧ (l 5 ≠ 0 → Head ∧ ∀ j < l 9, EqV m G B (arg m a j) (arg m b j))) ?_ ?_ ?_
  · exact ⟨rfl, k0, k1, rfl, rfl, rfl, Nat.zero_le _, fun h => ⟨k5 h, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  · rintro k - _ l₂ ⟨rfl, j0, j1, j6, j7, j8, j9, j5⟩ ⟨h1, h2⟩
    ev
    refine wp_seq (wp_arg (v := a) j6 j7 (by omega) (wp_seq (wp_arg (v := b) ?_ ?_ ?_ (wp_seq (call_to
      (vs := [arg m a (l₂ 9), arg m b (l₂ 9)]) ?_ (fun _ _ => eqsame_ok hP hI _ _) ?_))))) <;> ev
    · rw [hn]; exact j6
    · exact j8
    · omega
    rintro _ r ⟨rfl, hr⟩
    refine wp_set ?_
    ev
    rw [show (l₂ 9 + 1) % 2 ^ 64 = l₂ 9 + 1 by omega]
    refine ⟨j0, j1, j6, j7, j8, by omega, fun h0 => ⟨(j5 h2).1, fun j hj => ?_⟩⟩
    by_cases e : j = l₂ 9
    · rw [e]; exact (hr h0).2.2
    · exact (j5 h2).2 j (by omega)
  · rintro _ l₂ ⟨rfl, j0, j1, j6, j7, j8, j9, j5⟩ h1
    refine wp_ite (fun _ => wp_nay (.refl hI _)) fun h2 => ?_
    ev
    obtain ⟨⟨h3, h4⟩, h5⟩ := j5 h2
    refine call_to (vs := [a, b]) (by ev; rw [j0, j1]) (fun _ _ => eqrow_ok hP hI (.inr ⟨ia, ib,
      .cong hI.vals ia ib hk hn h3 ?_⟩)) fun m' _ h => ⟨_, h.step _⟩
    split
    · exact h4 ‹_›
    · exact fun j hj => h5 j (by omega)

omit [Host B] in
theorem st_put (h : Inv m G B) {i x : Nat} (h2 : i < 2 ^ 32) :
    Inv (wr m .st i x) G B ∧ Grow m G (wr m .st i x) G ∧ (∀ c, c ≠ .st → ∀ j, rd (wr m .st i x) c j = rd m c j) ∧
      ∀ j < 2 ^ 32, rd (wr m .st i x) .st j = if j = i then x % 2 ^ 32 else rd m .st j := by
  have q : ∀ c, c ≠ .st → ∀ j, rd (wr m .st i x) c j = rd m c j := fun c hc j => rd_wr_col hc _ _ _ _
  obtain ⟨a1, a2⟩ := h.quiet (m' := wr m .st i x) (fun c _ h2 _ => q c h2) (fun i _ _ => q _ (by decide) _)
    (by rw [show vsp (wr m .st i x) = vsp m from q _ (by decide) _]; exact h.vsp)
  refine ⟨a1, a2, q, fun j hj => ?_⟩
  rw [rd_wr]; split
  · rw [ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right]; rintro rfl; simp_all

theorem goal2_ok (hP : Mine P) (hI : Inv m G B) {x y z w : Nat} (i0 : Is m (l 0)) (i1 : Is m (l 1)) (ix : Is m (l x))
    (iy : Is m (l y)) (iz : Is m (l z)) (iw : Is m (l w))
    (h : EqV m G B (l x) (l y) → EqV m G B (l z) (l w) → EqV m G B (l 0) (l 1)) :
    wp P (fun _ => True) n (goal2 x y z w) (fun m' _ => ∃ G', Step m G B m' G' border) m l := by
  have hv := hI.vsp
  have lt : ∀ {v}, Is m v → v % 2 ^ 32 = v := fun h => Nat.mod_eq_of_lt (by have := hI.is_lt h; omega)
  refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store ?_)))))))
  evloc [rd_wr_col (show Col.gl ≠ Col.st by decide)]
  have e : ∀ c < 4, (rd m .gl 3 + c) % 2 ^ 64 = vsp m + c := fun c hc => by simp only [vsp] at *; omega
  rw [e 1 (by decide), e 2 (by decide), e 3 (by decide), show rd m .gl 3 = vsp m from rfl]
  obtain ⟨S1, e1⟩ := st_wr (F := border) hI (i := vsp m) (x := l x) (Nat.le_refl _) (by omega)
  obtain ⟨S2, e2⟩ := st_wr (F := border) S1.inv (i := vsp m + 1) (x := l y) (by rw [S1.vsp]; omega) (by omega)
  have S2 := S1.trans S2 (Nat.le_refl _)
  obtain ⟨S3, e3⟩ := st_wr (F := border) S2.inv (i := vsp m + 2) (x := l z) (by rw [S2.vsp]; omega) (by omega)
  have S3 := S2.trans S3 (Nat.le_refl _)
  obtain ⟨S4, e4⟩ := st_wr (F := border) S3.inv (i := vsp m + 3) (x := l w) (by rw [S3.vsp]; omega) (by omega)
  have S4 := S3.trans S4 (Nat.le_refl _)
  have K := S4.grow
  have ev' : rd (wr (wr (wr (wr m _ _ _) _ _ _) _ _ _) _ _ _) .gl 3 = vsp m := S4.vsp
  generalize wr (wr (wr (wr m _ _ _) _ _ _) _ _ _) _ _ _ = m₁ at *
  have f0 : rd m₁ .st (vsp m) = l x := by
    rw [e4 _ (by omega), ite_eq_right (by omega), e3 _ (by omega), ite_eq_right (by omega), e2 _ (by omega),
      ite_eq_right (by omega), e1 _ (by omega), ite_eq_left rfl, lt ix]
  have f1 : rd m₁ .st (vsp m + 1) = l y := by
    rw [e4 _ (by omega), ite_eq_right (by omega), e3 _ (by omega), ite_eq_right (by omega), e2 _ (by omega),
      ite_eq_left rfl, lt iy]
  have f2 : rd m₁ .st (vsp m + 2) = l z := by
    rw [e4 _ (by omega), ite_eq_right (by omega), e3 _ (by omega), ite_eq_left rfl, lt iz]
  have f3 : rd m₁ .st (vsp m + 2 + 1) = l w := by rw [e4 _ (by omega), ite_eq_left rfl, lt iw]
  refine call_to (vs := [l 0, l 1, vsp m, 2]) (by evloc [ev'])
    (fun _ _ => eqgoal_ok (c := 2) (p := vsp m) hP S4.inv (K.is i0) (K.is i1) (by omega) (fun i hi => ?_) fun h' => ?_)
    fun m' _ h => ⟨G, S4.trans (h.step _) (Nat.le_refl _)⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [Nat.mul_zero, Nat.add_zero, f0, f1]; exact ⟨K.is ix, K.is iy⟩
    · rw [Nat.mul_one, f2, f3]; exact ⟨K.is iz, K.is iw⟩
  · have h0 := h' 0 (by decide); have h1 := h' 1 (by decide)
    rw [Nat.mul_zero, Nat.add_zero, f0, f1] at h0
    rw [Nat.mul_one, f2, f3] at h1
    exact (h (h0.back K hI.vals ix iy) (h1.back K hI.vals iz iw)).fwd K hI.vals i0 i1

theorem wp_upTo {x : Nat} {e : Exp} (hQ : ∀ l', l x ≤ l' x → e.eval m l ≤ l' x → (∀ z, z ≠ x → l' z = l z) → Q m l') :
    wp P (fun _ => True) n (upTo x e) Q m l := by
  refine wp_when (fun h => wp_set ?_) fun h => ?_ <;> evloc at h
  · exact hQ _ (by simp only [set, ite_true]; omega) (by simp only [set, ite_true]; omega) fun z hz => by
      simp only [set, ite_eq_right hz]
  · exact hQ _ (Nat.le_refl _) (Nat.not_lt.mp h) fun _ _ => rfl

theorem Is.binder {x : Nat} (V : Vals m G) (iv : Is m v) (h : x = if kind m v = 11 then rd m .va v else v) : Is m x := by
  rw [h]; split; exacts [iv.inner V ‹_›, iv]

theorem wp_typed (hB : Beyond B P) {k z C : Nat} (hI : Inv m G B) (iC : Is m C) (ez : l z = C)
    (hQ : ∀ m' G' r, Step m G B m' G' border → (r ≠ 0 → Is m' r ∧ (l k = 11 ∧ TyV m' G' B C r ∨ l k ≠ 11 ∧ r = C)) →
      Q m' (set l z r)) : wp P (fun _ => True) n (typed k z) Q m l := by
  refine wp_when (fun h => ?_) fun h => ?_ <;> evloc at h
  · refine call_to (vs := [C, border]) (by evloc [ez]) (fun j _ =>
      hB.typeof j m G C border hI iC border_ok.1 border_ok.2) ?_
    rintro m' T ⟨G', S, hT⟩
    exact hQ m' G' T S fun h0 => ⟨(hT h0).1, .inl ⟨h, (hT h0).2⟩⟩
  · have : set l z C = l := by
      funext i; unfold set; split
      · rw [‹i = z›, ez]
      · rfl
    exact this ▸ hQ m G C (.refl hI _) fun _ => ⟨iC, .inr ⟨h, rfl⟩⟩

theorem side_of {k x D y C C₁ : Nat} (ix : Is m x) (bx : bnd m x ≤ k) (hx : x = if kind m v = 11 then rd m .va v else v)
    (hk : kind m v = 7 ∨ kind m v = 11 ∧ kind m x = 6) (hb : BindV m G B (kind m x - 5) x) (hD : DomV m G B x D)
    (hC : BodV m G B x y C) (h : kind m v = 11 ∧ TyV m G B C C₁ ∨ kind m v ≠ 11 ∧ C₁ = C) : SideV m G B k v x D y C₁ := by
  refine ⟨ix, bx, hD, ?_⟩
  rcases hk with h1 | ⟨h1, h2⟩
  · rw [ite_eq_right (by omega)] at hx
    subst hx
    rw [h1] at hb
    obtain ⟨h3, -⟩ | ⟨h3, rfl⟩ := h
    · omega
    · exact .inl ⟨h3, rfl, hb, hC⟩
  · rw [ite_eq_left h1] at hx
    rw [h2] at hb
    exact .inr ⟨h1, hx.symm, hb, C, hC, (h.resolve_right fun h => h.1 h1).2⟩

theorem eqbind_ok (hP : Mine P) (hB : Beyond B P) : Moves B P .eqbind := by
  intro m₀ G as n hI₀
  refine hP.run (wp_seq (wp_noPairs hI₀ fun m S₀ => ?_))
  have hI := S₀.inv
  generalize args as = l
  refine wp_ite (fun ⟨ia, ib⟩ => ?_) fun _ => wp_nay S₀
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))
  ev
  generalize ea : l 0 = a at *
  generalize eb : l 1 = b at *
  rw [show rd m .vh a / 2 ^ 28 = kind m a from rfl, show rd m .vh b / 2 ^ 28 = kind m b from rfl]
  refine wp_mono (Q' := fun m' l => m = m' ∧ (l 0 = a ∧ l 1 = b ∧ l 2 = kind m a ∧ l 3 = kind m b ∧ l 11 = b) ∧
    l 4 = if kind m a = 11 then rd m .va a else a) ?_ ?_
  · refine wp_when (fun h => wp_set ?_) fun h => ?_ <;> ev
    · exact ⟨⟨ea, eb⟩, by rw [ite_eq_left h, ea]⟩
    · exact ⟨⟨ea, eb⟩, by rw [ite_eq_right h]⟩
  rintro _ l₁ ⟨rfl, ⟨k0, k1, k2, k3, k11⟩, k4⟩
  refine wp_seq (wp_mono (Q' := fun m' l => m = m' ∧ (l 0 = a ∧ l 1 = b ∧ l 2 = kind m a ∧ l 3 = kind m b ∧ l 4 = l₁ 4) ∧
    l 11 = if kind m b = 11 then rd m .va b else b) ?_ ?_)
  · refine wp_when (fun h => wp_set ?_) fun h => ?_ <;> ev <;> rw [k3] at h
    · exact ⟨⟨k0, k1, k2, k3⟩, by rw [ite_eq_left h, k1]⟩
    · exact ⟨⟨k0, k1, k2, k3⟩, by rw [ite_eq_right h]; exact k11⟩
  clear k0 k1 k2 k3 k11
  rintro _ l₂ ⟨rfl, ⟨k0, k1, k2, k3, k4'⟩, k11⟩
  rw [← k4'] at k4
  refine wp_ite (fun h => ?_) fun _ => wp_nay S₀
  evloc [isPiV, kindE, k2, k3] at h
  generalize ex : l₂ 4 = x at *
  generalize ex' : l₂ 11 = x' at *
  have h : kind m a = 6 ∧ kind m b = 6 ∨ (kind m a = 7 ∨ kind m a = 11 ∧ kind m x = 6) ∧
    (kind m b = 7 ∨ kind m b = 11 ∧ kind m x' = 6) := h
  have ix := Is.binder hI.vals ia k4
  have ix' := Is.binder hI.vals ib k11
  have low : ∀ {v x}, (x = if kind m v = 11 then rd m .va v else v) → kind m v = 6 ∨ kind m v = 7 ∨ kind m v = 11 ∧ kind m x = 6 →
      kind m x = 6 ∨ kind m x = 7 := fun h1 h2 => by
    split at h1
    · omega
    · subst h1; omega
  have kx := low k4 (by omega)
  have kx' := low k11 (by omega)
  clear low k4'
  refine wp_seq (call_to (vs := [x, border]) (by ev; rw [ex]) (fun _ _ => eqdom_ok hP hB.eval hI ix kx border_ok.2) ?_)
  rintro m₁ D ⟨G₁, S₁, iD, hD, hbx⟩
  have K₁ := S₁.grow
  refine wp_seq (call_to (vs := [x', border]) (by ev; rw [ex']) (fun _ _ => eqdom_ok hP hB.eval S₁.inv (K₁.is ix')
    (by rw [K₁.kind ix']; exact kx') border_ok.2) ?_)
  rintro m₂ E ⟨G₂, S₂, iE, hE, hbb⟩
  have K₂ := S₂.grow
  have K₀₂ := K₁.trans K₂
  refine wp_seq (wp_set (wp_seq (wp_upTo fun l₃ u1 u2 q => wp_seq (wp_newVar (by decide) (by decide) hB S₂.inv ?_ ?_))))
  · rw [q 5 (by decide)]; exact K₂.is iD
  intro m₃ l₄ G₃ S₃ iy hy b1 b2 _ q'
  have r : ∀ z, z ≠ 7 → z ≠ 8 → l₄ z = set (set l₂ 5 D) 6 E z := fun z h1 h2 => (q' z h2 h1).trans ((q z h1).trans
    (by simp only [set, ite_eq_right h1]))
  have r0 : l₄ 0 = a := (r 0 (by decide) (by decide)).trans k0
  have r1 : l₄ 1 = b := (r 1 (by decide) (by decide)).trans k1
  have r2 : l₄ 2 = kind m a := (r 2 (by decide) (by decide)).trans k2
  have r3 : l₄ 3 = kind m b := (r 3 (by decide) (by decide)).trans k3
  have r4 : l₄ 4 = x := (r 4 (by decide) (by decide)).trans ex
  have r11 : l₄ 11 = x' := (r 11 (by decide) (by decide)).trans ex'
  have r5 : l₄ 5 = D := r 5 (by decide) (by decide)
  have r6 : l₄ 6 = E := r 6 (by decide) (by decide)
  have q5 : l₃ 5 = D := q 5 (by decide)
  have bx : bnd m₂ x ≤ l₄ 7 := by
    have : bnd m₂ x ≤ l₃ 7 := by evloc [bndE, ex] at u1; exact u1
    omega
  have bx' : bnd m₂ x' ≤ l₄ 7 := by
    have : bnd m₂ x' ≤ l₃ 7 := by evloc [bndE, ex'] at u2; exact u2
    omega
  rw [q5] at hy b2
  clear u1 u2 q q' b1 r q5
  generalize r8 : l₄ 8 = y at *
  generalize l₄ 7 = k at *
  have K₃ := (S₃ 0).grow
  have K₀₃ := K₀₂.trans K₃
  have ix₃ := K₀₃.is ix
  have ix₃' := K₀₃.is ix'
  refine wp_seq (call_to (vs := [x, y, border]) (by ev; rw [r4, r8]) (fun _ _ => cod_ok hP hB.eval (S₃ 0).inv ix₃
    (by rw [K₀₃.kind ix]; exact kx) iy border_ok.2) ?_)
  rintro m₄ C ⟨G₄, S₄, iC, hC⟩
  have K₄ := S₄.grow
  refine wp_seq (call_to (vs := [x', y, border]) (by ev; rw [r11, r8]) (fun _ _ => cod_ok hP hB.eval S₄.inv (K₄.is ix₃')
    (by rw [K₄.kind ix₃', K₀₃.kind ix']; exact kx') (K₄.is iy) border_ok.2) ?_)
  rintro m₅ C' ⟨G₅, S₅, iC', hC'⟩
  have K₅ := S₅.grow
  refine wp_seq (wp_typed (C := C) hB S₅.inv (K₅.is iC) rfl fun m₆ G₆ T S₆ hT => ?_)
  have K₆ := S₆.grow
  refine wp_seq (wp_typed (C := C') hB S₆.inv (K₆.is iC') rfl fun m₇ G₇ T' S₇ hT' => ?_)
  have K₇ := S₇.grow
  have S₀₇ := ((((((S₀.trans S₁ (Nat.le_refl _)).trans S₂ (Nat.le_refl _)).trans (S₃ border) (Nat.le_refl _)).trans S₄ (Nat.le_refl _)).trans S₅ (Nat.le_refl _)).trans S₆
    (Nat.le_refl _)).trans S₇ (Nat.le_refl _)
  refine wp_ite (fun _ => wp_nay S₀₇) fun h9 => ?_
  ev
  rw [r2] at hT; rw [r3] at hT'
  obtain ⟨h9, h10⟩ := not_or.mp h9
  obtain ⟨iT, hT⟩ := hT h9
  obtain ⟨iT', hT'⟩ := hT' h10
  have K₅₇ := K₆.trans K₇
  have K₃₇ := (K₄.trans K₅).trans K₅₇
  have K₂₇ := K₃.trans K₃₇
  have K₁₇ := K₂.trans K₂₇
  have K₀₇ := K₁.trans K₁₇
  have V := S₇.inv.vals
  refine wp_mono (goal2_ok hP S₇.inv ?_ ?_ ?_ ?_ ?_ ?_ ?_) (fun _ _ ⟨G', S⟩ => ⟨G', S₀₇.trans S (Nat.le_refl _)⟩) <;> ev
  · rw [r0]; exact K₀₇.is ia
  · rw [r1]; exact K₀₇.is ib
  · rw [r5]; exact K₁₇.is iD
  · rw [r6]; exact K₂₇.is iE
  · exact K₇.is iT
  · exact iT'
  rw [r0, r1, r5, r6]
  intro h1 h2
  have V₁ := S₁.inv.vals
  have V₂ := S₂.inv.vals
  have hbx := hbx.fwd K₁₇ V₁ (K₁.is ix)
  have hbb := hbb.fwd K₂₇ V₂ (K₀₂.is ix')
  have hD := hD.fwd K₁₇ V₁ (K₁.is ix) iD
  have hE := hE.fwd K₂₇ V₂ (K₀₂.is ix') iE
  have hy := hy.fwd K₃₇ iy
  have hC := hC.fwd (K₅.trans K₅₇) S₄.inv.vals (K₄.is ix₃) (K₄.is iy) iC
  have hC' := hC'.fwd K₅₇ S₅.inv.vals (K₅.is (K₄.is ix₃')) (K₅.is (K₄.is iy)) iC'
  have bx : bnd m₇ x ≤ k := by rw [K₂₇.bnd (K₀₂.is ix)]; exact bx
  have bx' : bnd m₇ x' ≤ k := by rw [K₂₇.bnd (K₀₂.is ix')]; exact bx'
  have bD : bnd m₇ D ≤ k := by rw [K₂₇.bnd (K₂.is iD)]; exact b2
  have ka := K₀₇.kind ia
  have kb := K₀₇.kind ib
  rw [← K₀₇.kind ix] at hbx
  rw [K₁.kind ix', ← K₀₇.kind ix'] at hbb
  rcases h with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · rw [ite_eq_right (by omega)] at k4 k11
    subst k4 k11
    obtain rfl := (hT.resolve_left fun h => by omega).2
    obtain rfl := (hT'.resolve_left fun h => by omega).2
    rw [ka, c1] at hbx; rw [kb, c2] at hbb
    exact .bind V (K₀₇.is ix) bx (K₀₇.is ix') bx' (by omega) (by omega) hbx hbb hD hE (K₁₇.is iD) bD hy hC hC' h1 h2
  · have hT := hT.imp (fun h => And.intro (ka.trans h.1) (h.2.fwd K₇ S₆.inv.vals (K₆.is (K₅.is iC)) iT))
      fun h => And.intro (ka ▸ h.1) h.2
    have hT' := hT'.imp (fun h => And.intro (kb.trans h.1) h.2) fun h => And.intro (kb ▸ h.1) h.2
    rw [← ka, ← K₀₇.va ia] at k4
    rw [← kb, ← K₀₇.va ib] at k11
    rw [← ka, ← K₀₇.kind ix] at c1
    rw [← kb, ← K₀₇.kind ix'] at c2
    exact .bindTy V (side_of (K₀₇.is ix) bx k4 c1 hbx hD hC hT) (side_of (K₀₇.is ix') bx' k11 c2 hbb hE hC' hT')
      (K₁₇.is iD) bD hy h1 h2

end Soulgem.R
