module

public import Soulgem.Checker.Blocks.CmpPf
public import Soulgem.Checker.Records.Rec
public import Soulgem.Checker.Evaluate.Mods
public import Soulgem.Checker.Evaluate.ClosureOk

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {N : Naming} {B : Judge Φ} [B.Lawful] {m m' : Mem} {G G' : Ghost} {P : Fn → Stmt} {n : Nat} {l l' : Loc}
  {Q : Mem → Loc → Prop} {g t e d s x : Nat} {gg tt : Tree} {f : Frm} [Tabs B] [CmpHost N B]

theorem cmpNote_ok (hI : Inv m G B) (A : NodeAt N m G l g t e d s x gg tt f) (h9 : l 9 ≠ 0) :
    wp P (fun _ => True) n cmpNote (Alike B m G l d s x gg tt f) m l := by
  have hC := CmpHost.rows (N := N) hI.tabs
  have W : ∃ G', Went B m G m G' := ⟨G, .refl hI⟩
  have hd := A.hd
  refine wp_seq (wp_need fun ⟨h1, h2, h3⟩ => wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_)))))
  have h2 : l 5 = 0 := h2
  have h3 : l 9 < 3 := h3
  have x0 : x = 0 := A.l5.symm.trans h2
  simp only [Cnd.holds, Exp.eval, A.l10] at h1
  obtain ⟨u, a, rfl, u1, a1⟩ := node_app hI A.left h1
  ev
  rw [A.l10]
  have fin : ∀ (l₁ : Loc) (c : Nat) (uc : Tree) (b : Nat) (bb : Tree), (∀ y < 13, l₁ y = l y) → l₁ 14 = b →
      G.term c = some uc → G.term b = some bb → l₁ 13 = rd m .nd c →
      (∀ cn ls, uc = .const cn ls → Ann Φ cn (l 9) → f.Row (Ann Φ) x s d bb tt →
        f.Row (Ann Φ) x s d (.app u a) tt) →
      wp P (fun _ => True) n (need (.shr 58 &13 ≐ #50) ;; 13 ≔ L .ci (idxE &13) ;; need (L .ck &13 ≐ #4) ;; 13 ≔ L .cp &13 ;;
        need (.not (&13 ≐ #0)) ;; 13 ≔ L .nd (&13 ⊟ #1) ;; need (.shr 62 &13 ≐ #1) ;; 13 ≔ L .nd (argE &13) ;;
        when (.not (&9 ≐ #1)) (need (.shr 62 &13 ≐ #1) ;; 13 ≔ L .nd (argE &13)) ;;
        need (.shr 58 &13 ≐ #48 ⋏ idxE &13 ≐ &9 ⊟ #1 ⋏ premE &6 &14 &1 &3 &4 &5))
        (Alike B m G l d s x (.app u a) tt f) m l₁ := by
    intro l₁ c uc b bb j j14 hc hb j13 fi
    refine wp_seq (wp_need fun k1 => wp_seq (wp_set (wp_seq (wp_need fun k2 => wp_seq (wp_set (wp_seq (wp_need fun k3 =>
      wp_seq (wp_set (wp_seq (wp_need fun k4 => wp_seq (wp_set (wp_seq ?_))))))))))))
    simp only [Cnd.holds, Exp.eval, set, idxE, argE, ite_true, j13] at k1 k2 k3 k4 ⊢
    obtain ⟨cn, ls, rfl, c1, -⟩ := node_const hI hc k1
    obtain ⟨ps, T, v, dv, tv⟩ := CmpHost.defn N hI.tabs c1 k2 k3
    have := rd_lt m .cp (rd m .ci (idxOf (rd m .nd c)))
    simp only [Col.size] at this
    have e2 : (rd m .cp (rd m .ci (rd m .nd c / 2 ^ 27 % 2 ^ 31)) + 2 ^ 64 - 1) % 2 ^ 64 =
        rd m .cp (rd m .ci (idxOf (rd m .nd c))) - 1 := by
      have k3 : rd m .cp (rd m .ci (idxOf (rd m .nd c))) ≠ 0 := k3
      change (rd m .cp (rd m .ci (idxOf (rd m .nd c))) + 2 ^ 64 - 1) % 2 ^ 64 = _; omega
    rw [e2] at k4
    obtain ⟨A₁, b₁, rfl, -, tb⟩ := node_lam (N := N) hI tv k4
    rw [e2]
    have key : ∀ l₃ : Loc, (∀ y < 13, l₃ y = l y) → l₃ 14 = b →
        l₃ 13 = rd m .nd (argOf (rd m .nd (rd m .cp (rd m .ci (idxOf (rd m .nd c))) - 1))) →
        wp P (fun _ => True) n (when (.not (&9 ≐ #1)) (need (.shr 62 &13 ≐ #1) ;; 13 ≔ L .nd (argE &13)))
          (wp P (fun _ => True) n (need (.shr 58 &13 ≐ #48 ⋏ idxE &13 ≐ &9 ⊟ #1 ⋏ premE &6 &14 &1 &3 &4 &5))
            (Alike B m G l d s x (.app u a) tt f)) m l₃ := by
      intro l₃ jj j14 j13
      refine wp_mono (Q' := fun m' l' => m = m' ∧ (∀ y < 13, l' y = l y) ∧ l' 14 = b ∧ (l' 13 / 2 ^ 58 = 48 →
        l' 13 / 2 ^ 27 % 2 ^ 31 = l 9 - 1 → Ann Φ cn (l 9))) ?_ ?_
      · refine wp_when (fun k5 => wp_seq (wp_need fun k6 => wp_set ⟨rfl, fun y hy => (if_neg (by omega)).trans (jj y hy),
          j14, fun k7 k8 => ?_⟩)) fun k5 => ⟨rfl, jj, j14, fun k7 k8 => ?_⟩
        · have h1 : l 9 ≠ 1 := fun h => k5 ((jj 9 (by decide)).trans h)
          have h92 : l 9 = 2 := by omega
          have k6 : l₃ 13 / 2 ^ 62 = 1 := k6
          rw [j13] at k6
          have k7 : rd m .nd (argOf (l₃ 13)) / 2 ^ 58 = 48 := k7
          have k8 : idxOf (rd m .nd (argOf (l₃ 13))) = l 9 - 1 := k8
          rw [j13] at k7 k8
          obtain ⟨D, b₂, rfl, -, tb₂⟩ := node_lam (N := N) hI tb k6
          have := node_bvar hI tb₂ k7
          rw [k8, h92] at this
          subst this
          exact ⟨ps, T, A₁, D, .inr ⟨h92, dv⟩⟩
        · have h91 : l 9 = 1 := by
            have : ¬ ¬ l₃ 9 = 1 := k5
            rw [jj 9 (by decide)] at this; exact Classical.not_not.mp this
          have k8 : idxOf (l₃ 13) = l 9 - 1 := k8
          rw [j13] at k7 k8
          have := node_bvar hI tb k7
          rw [k8, h91] at this
          subst this
          exact ⟨ps, T, A₁, A₁, .inl ⟨h91, dv⟩⟩
      rintro _ l₂ ⟨rfl, j2, j3, j4⟩
      refine wp_need fun ⟨k5, k6, k7⟩ => ⟨W, fun y hy => j2 y (by omega), ?_⟩
      have k6 : l₂ 13 / 2 ^ 27 % 2 ^ 31 = (l₂ 9 + 2 ^ 64 - 1) % 2 ^ 64 := k6
      rw [j2 9 (by decide)] at k6
      have e3 : (&3 : Exp).eval m l₂ = d := (j2 3 (by decide)).trans A.l3
      have e4 : (&4 : Exp).eval m l₂ = s := (j2 4 (by decide)).trans A.l4
      have e5 : (&5 : Exp).eval m l₂ = x := (j2 5 (by decide)).trans A.l5
      have p := prem hC k7 ((j2 2 (by decide)).trans A.l2) A.frame A.he j3 ((j2 1 (by decide)).trans A.l1) hb A.right
        (term_lt hI.toCore hb) (term_lt hI.toCore A.right) (by rw [e3]; omega) (by rw [e4]; exact A.hs) (by rw [e5]; exact A.hx)
      rw [e3, e4, e5] at p
      exact fi cn ls rfl (j4 k5 (by omega)) p
    refine key _ (fun y hy => ?_) ?_ ?_
    · have h13 : y ≠ 13 := by omega
      simp only [set, h13, ite_false]; exact j y hy
    · exact j14
    · rfl
  refine wp_ite (fun h => wp_seq (wp_need fun h4 => wp_seq (wp_set (wp_set ?_)))) fun h => wp_skip ?_
  · ev
    obtain ⟨u₁, a₂, rfl, u2, a2⟩ := node_app hI u1 h4
    refine fin _ _ _ _ _ (fun y hy => ?_) rfl u2 a2 rfl fun cn ls e1 h5 h6 => ?_
    · simp only [set, show y ≠ 13 by omega, show y ≠ 14 by omega, ite_false]
    · subst e1 x0
      refine ⟨fun f' lk => ?_, fun hw hg => h6.2 hw ?_⟩
      · rw [Frm.gen_app, Frm.gen_app, Frm.gen_const]
        exact .ann2 (by rwa [show l 9 = 2 by omega] at h5) (h6.1 f' lk)
      · simp only [Tree.levelsIn, Bool.and_eq_true] at hg; exact hg.1.2
  · have h91 : l 9 = 1 := Classical.not_not.mp h
    refine fin _ _ _ _ _ (fun y hy => ?_) rfl u1 a1 rfl fun cn ls e1 h5 h6 => ?_
    · simp only [set, show y ≠ 13 by omega, show y ≠ 14 by omega, ite_false]
    · subst e1 x0
      refine ⟨fun f' lk => ?_, fun hw hg => h6.2 hw ?_⟩
      · rw [Frm.gen_app, Frm.gen_const]
        exact .ann1 (by rwa [h91] at h5) (h6.1 f' lk)
      · simp only [Tree.levelsIn, Bool.and_eq_true] at hg; exact hg.2

theorem lowE_ok (hI : Inv m G B) (A : NodeAt N m G l g t e d s x gg tt f) (h0 : g = t) (h : lowE.holds m l) :
    f.Row (Ann Φ) x s d gg tt := by
  subst h0
  cases A.left.symm.trans A.right
  have T := hI.terms g gg A.left
  have he := A.he
  simp only [lowE, Cnd.holds, Exp.eval, wideE, rangeE, A.l0, A.l3, A.l4, A.l12] at h
  rw [show (8 * e + 3) % 2 ^ 64 = 8 * e + 3 by omega, show (8 * e + 4) % 2 ^ 64 = 8 * e + 4 by omega] at h
  obtain ⟨h1, h2⟩ := h
  have cells : fcell m e 3 = fcell m e 4 → f.lps s = (f.ps₀, f.us₀) := fun h2 => by
    have h3 := A.frame.inst; have h4 := A.frame.inst₀
    rw [h2, h4] at h3
    obtain ⟨h3, h4⟩ := Prod.mk.inj (Option.some.inj h3)
    unfold Frm.lps; split
    · rw [h3, h4]
    · rfl
  refine ⟨fun f' lk => .of_eq (f'.gen_low (fun i hi => ?_) ?_), fun _ hg => ?_⟩
  · rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hw := wide_iff.mp h3
      have := (T.wide hw i hi).1
      rw [rng_wide hw] at this; omega
    · obtain ⟨h5, h6⟩ := (T.mask (Bool.eq_false_iff.mpr fun h => h3 (wide_iff.mpr h)) i).mp hi
      rcases h4 with h4 | h4
      · omega
      · by_contra h7
        have h8 : (rd m .mk g % 2 ^ 30).testBit i = true := by
          rw [Nat.testBit_mod_two_pow, h6]; simp [h5]
        have h9 := congrArg (·.testBit (i - d % 64)) h4
        simp only [Nat.testBit_div_two_pow, Nat.zero_testBit] at h9
        rw [show i - d % 64 + d % 64 = i by omega, h8] at h9; cases h9
  · rcases h2 with h2 | h2 | h2
    · rw [T.plain h2, T.plain h2]
    · rw [Frm.lps, ite_eq_right h2]
    · exact lk.lps (cells h2) ▸ rfl
  · rcases h2 with h2 | h2 | h2
    · exact levelsIn_of_plain (T.plain h2) _
    · rwa [Frm.lps, ite_eq_right h2] at hg
    · rwa [cells h2] at hg

theorem RowSays.step {a b : Nat} (h : RowSays m G Φ a b) (hs : rd m .gl 161 ≤ 2 ^ 28)
    (hw : ∀ i < 8 * rd m .gl 161, rd m' .we i = rd m .we i) (hg : rd m .gl 161 ≤ rd m' .gl 161) : RowSays m' G Φ a b := by
  obtain ⟨h0, gg, tt, f, h1, h2, ⟨a1, a2, a3, a4, a5, a6⟩, h4⟩ := h
  refine ⟨by omega, gg, tt, f, h1, h2, ?_, h4⟩
  constructor <;> simp only [fcell] <;> rw [hw _ (by omega)] <;> assumption

theorem FrmOk.step (h : FrmOk N m G e) (he : e < rd m .gl 161) (hw : ∀ i < 8 * rd m .gl 161, rd m' .we i = rd m .we i)
    (hc : ∀ c ∈ [Col.dw, .nd, .ci, .cl], ∀ i, rd m' c i = rd m c i) : FrmOk N m' G e := by
  obtain ⟨f, ⟨a1, a2, a3, a4, a5, a6⟩, h2, h3, h4⟩ := h
  have w : ∀ i < 8, fcell m' e i = fcell m e i := fun i hi => hw _ (by omega)
  refine ⟨f, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, h3, ?_⟩
  · rw [w 0 (by decide)]; exact a1
  · rw [w 1 (by decide)]; exact a2
  · rw [w 2 (by decide)]; exact a3
  · rw [w 3 (by decide)]; exact a4
  · rw [w 4 (by decide)]; exact a5
  · rw [w 7 (by decide)]; exact a6
  · rw [w 6 (by decide), N.same _ (hc .dw (by decide))]; exact h2
  · simp only [w 5 (by decide), hc .nd (by decide), hc .ci (by decide), hc .cl (by decide), N.same _ (hc .dw (by decide))]
    exact h4

structure Has (P : Fn → Stmt) : Prop where
  cmp : P .bcmp = cmpP
  env : P .benv = envP
  clear : P .bclear = clearP

theorem bcmp_ok (hP : Has P) (hV : ∀ k < n, Levs N B P k) (hI : Inv m G B) (as : List Nat) :
    Runs P n .bcmp as m fun m' _ => ∃ G', Inv m' G' B := by
  unfold Runs
  rw [hP.cmp]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))))))))))))
  generalize set _ 2 _ = l
  have hC := CmpHost.rows (N := N) hI.tabs
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun h => wp_seq ?_)))))))
  ev
  obtain ⟨h0, h1, k0, k1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨gg, hg⟩ := CmpHost.used N hI.tabs h0 (keptE_ok k0) h2
  obtain ⟨tt, ht⟩ := CmpHost.used N hI.tabs h1 (keptE_ok k1) h3
  obtain ⟨f, hf, -⟩ := hC.frm _ h4
  have hs := hC.size
  have A : NodeAt N m G (fun y => if y = 12 then l 2 * 2 ^ 3 % 2 ^ 64 else if y = 11 then rd m .nd (l 1) else
      if y = 10 then rd m .nd (l 0) else l y) (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) gg tt f :=
    ⟨hg, ht, hf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by show l 2 * 2 ^ 3 % 2 ^ 64 = _; omega, by omega, h5, h6, h7⟩
  refine wp_mono (Q' := Alike B m G l (l 3) (l 4) (l 5) gg tt f) ?_ ?_
  · refine wp_mono (Q' := Alike B m G _ (l 3) (l 4) (l 5) gg tt f) (wp_ite (fun h => cmpNote_ok (N := N) hI A h) fun _ =>
      wp_ite (fun ⟨h, h'⟩ => wp_skip ⟨⟨G, .refl hI⟩, fun _ _ => rfl, lowE_ok hI A h h'⟩) fun _ => cmpNode_ok (N := N) hV hI A)
      fun m' l' ⟨a, b, c⟩ => ⟨a, fun i hi => (b i hi).trans
        ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))), c⟩
  rintro m₁ l₁ ⟨⟨G₁, S⟩, j, r⟩
  have hI₁ := (S.step 0).inv
  have K := (S.step 0).grow
  have hC₁ := CmpHost.rows (N := N) hI₁.tabs
  have g0 : rd m₁ .gl 160 = rd m .gl 160 := S.cells.gl 160 (by decide) (by decide)
  have g1 : rd m₁ .gl 161 = rd m .gl 161 := S.cells.gl 161 (by decide) (by decide)
  refine wp_seq (wp_set (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_set (wp_store ?_))))))))
  ev
  rw [j 0 (by decide), j 1 (by decide), j 2 (by decide), j 3 (by decide), j 4 (by decide), j 5 (by decide)]
  simp only [rd_wr_col (show Col.gl ≠ .xe by decide), rd_wr_col (show Col.gl ≠ .xg by decide)]
  rw [g0, key_eval (by omega) (by omega) h6 h7, show (l 0 * 2 ^ 32 % 2 ^ 64 + l 1) % 2 ^ 64 = l 0 * 2 ^ 32 + l 1 by omega,
    show (rd m .gl 160 + 1) % 2 ^ 64 = rd m .gl 160 + 1 by omega]
  generalize hq : rd m .gl 160 = q at *
  generalize hm : wr _ .gl 160 (q + 1) = m₃
  have M : Mine m₁ m₃ := hm ▸ (((Mine.refl m₁).wr (.inl (by decide))).wr (.inl (by decide))).wr (.inr ⟨rfl, by decide, by decide⟩)
  have e0 : rd m₃ .gl 160 = q + 1 := by rw [← hm, rd_wr_same]; exact Nat.mod_eq_of_lt (by simp only [Col.size]; omega)
  have e1 : ∀ i < 2 ^ 32, i ≠ 160 → rd m₃ .gl i = rd m₁ .gl i := fun i h1 h2 => by
    rw [← hm, rd_wr_ne _ _ _ (by omega), rd_wr_col (by decide), rd_wr_col (by decide)]
  have e2 : ∀ i, rd m₃ .we i = rd m₁ .we i := fun i => by
    rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide)]
  have e3 : ∀ i < 2 ^ 32, rd m₃ .xg i = if i = q then l 0 * 2 ^ 32 + l 1 else rd m₁ .xg i := fun i hi => by
    rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr]
    simp only [true_and, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega), Col.size]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rfl
  have e4 : ∀ i < 2 ^ 32, rd m₃ .xe i = if i = q then l 2 * 2 ^ 32 + l 3 * 2 ^ 17 + l 4 * 4 + l 5 else rd m₁ .xe i := fun i hi => by
    rw [← hm, rd_wr_col (by decide), rd_wr]
    simp only [true_and, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega), Col.size,
      rd_wr_col (show Col.xe ≠ .xg by decide)]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rfl
  have g3 : rd m₃ .gl 161 = rd m₁ .gl 161 := e1 161 (by decide) (by decide)
  refine ⟨G₁, (hI₁.mine (N := N) M ⟨⟨by omega, by rw [g3]; exact hC₁.size.2⟩, fun p hp => ?_, fun e he => ?_⟩ 0).inv⟩
  · rw [e0] at hp
    rw [e3 p (by omega), e4 p (by omega)]
    by_cases h : p = q
    · rw [ite_eq_left h, ite_eq_left h]
      refine ⟨by rw [g3, g1]; omega, gg, tt, f, ?_, ?_, ?_, ?_⟩
      · rw [show (l 0 * 2 ^ 32 + l 1) / 2 ^ 32 = l 0 by omega, K.ghost.term]; exact hg
      · rw [show (l 0 * 2 ^ 32 + l 1) % 2 ^ 32 = l 1 by omega, K.ghost.term]; exact ht
      · rw [show (l 2 * 2 ^ 32 + l 3 * 2 ^ 17 + l 4 * 4 + l 5) / 2 ^ 32 = l 2 by omega]
        exact (S.cells.frm K hf).still (fun _ => e2 _) rfl id
      · rw [show (l 2 * 2 ^ 32 + l 3 * 2 ^ 17 + l 4 * 4 + l 5) % 4 = l 5 by omega,
          show (l 2 * 2 ^ 32 + l 3 * 2 ^ 17 + l 4 * 4 + l 5) / 4 % 2 ^ 15 = l 4 by omega,
          show (l 2 * 2 ^ 32 + l 3 * 2 ^ 17 + l 4 * 4 + l 5) / 2 ^ 17 % 2 ^ 15 = l 3 by omega]
        exact r
    · rw [ite_eq_right h, ite_eq_right h]
      exact (hC₁.row p (by omega)).step hC₁.size.2 (fun _ _ => e2 _) (Nat.le_of_eq g3.symm)
  · rw [g3] at he
    exact (hC₁.frm e he).step he (fun _ _ => e2 _) fun c hc => M.1 c (by revert c; decide)

include N in
theorem bclear_ok (hP : Has P) (hI : Inv m G B) (as : List Nat) : Runs P n .bclear as m fun m' _ => ∃ G', Inv m' G' B := by
  unfold Runs
  rw [hP.clear]
  refine wp_seq (wp_store (wp_store ⟨G, (hI.mine (N := N) (((Mine.refl m).wr (.inr ⟨rfl, Nat.le_refl 160, (by decide : 160 < 176)⟩)).wr
    (.inr ⟨rfl, (by decide : 160 ≤ 161), (by decide : 161 < 176)⟩)) ⟨?_, fun p hp => ?_, fun e he => ?_⟩ 0).inv⟩))
  all_goals simp [Exp.eval, rd_wr] at *

include N in
theorem note_ok (hP : P .note = noteP) (hI : Inv m G B) (as : List Nat) : Runs P n .note as m fun m' _ => ∃ G', Inv m' G' B := by
  have put : ∀ c i v, c ∈ ([.rp, .bs, .rn] : List Col) → ∃ G', Inv (wr m c i v) G' B := fun c i v hc => by
    refine ⟨G, (hI.mine (N := N) ((Mine.refl m).wr (.inl (by revert c; decide))) ((CmpHost.rows (N := N) hI.tabs).still ?_) 0).inv⟩
    constructor <;> intros <;> first | rfl | assumption | exact rd_wr_col (by rintro rfl; revert hc; decide) ..
  unfold Runs
  rw [hP]
  exact wp_ite (fun _ => wp_store (put _ _ _ (by decide))) fun _ => wp_ite (fun _ => wp_store (put _ _ _ (by decide))) fun _ =>
    wp_ite (fun _ => wp_store (put _ _ _ (by decide))) fun _ => wp_refuse trivial

structure FrameCells (m₂ : Mem) (q : Nat) (v : Nat → Nat) (k : Nat) (m₃ : Mem) : Prop where
  new : ∀ i < k, rd m₃ .we (8 * q + i) = v i
  old : ∀ i < 8 * q, rd m₃ .we i = rd m₂ .we i
  mine : Mine m₂ m₃
  col : ∀ c, c ≠ .we → ∀ i, rd m₃ c i = rd m₂ c i

theorem FrameCells.next {m₂ m₃ : Mem} {q k : Nat} {v : Nat → Nat} (h : FrameCells m₂ q v k m₃) (hq : q < 2 ^ 28) (hk : k < 8)
    (hv : v k < 2 ^ 32) : FrameCells m₂ q v (k + 1) (wr m₃ .we (8 * q + k) (v k)) where
  new i hi := by
    by_cases e : i = k
    · rw [e, rd_wr_same]; exact Nat.mod_eq_of_lt hv
    · rw [rd_wr_ne _ _ _ (by omega)]; exact h.new i (by omega)
  old i hi := by rw [rd_wr_ne _ _ _ (by omega)]; exact h.old i hi
  mine := h.mine.wr (.inl (by decide))
  col c hc i := (rd_wr_col hc _ _ _ _).trans (h.col c hc i)

theorem benv_ok (hP : Has P) (hV : ∀ k < n, Levs N B P k) (hI : Inv m G B) (as : List Nat) :
    Runs P n .benv as m fun m' _ => ∃ G', Inv m' G' B := by
  unfold Runs
  rw [hP.env]
  generalize args as = l
  refine wp_seq (wp_set ?_)
  generalize set l 9 _ = l
  refine wp_seq (wp_need fun ⟨h0, k0, h1, h9, h2, h3, h4, h5, k5, h6⟩ => wp_seq (call_of (fun k hk => (hV k hk).self m G (l 3) hI h4) ?_))
  ev
  obtain ⟨w, hw⟩ := CmpHost.used N hI.tabs h0 (keptE_ok k0) h1
  rintro m₁ I₀ ⟨G₁, us₀, S₁, i0, i1, own⟩
  refine wp_seq (wp_set ?_)
  let Src : Mem → Ghost → Nat → Prop := fun m' G' I => I < 2 ^ 32 ∧ ∃ ps us, G'.inst I = some (ps, us) ∧
    (l 4 = 2 ^ 31 ∧ ps = N.at_ m (l 3) ∧ us = us₀ ∨ l 4 ≠ 2 ^ 31 ∧ rd m .ci (idxOf (rd m .nd (l 4))) ≠ 0 ∧ ∃ c ls,
      G.term (l 4) = some (.const c ls) ∧ ps = N.at_ m (rd m .cl (rd m .ci (idxOf (rd m .nd (l 4))))) ∧
      us.length = ps.length ∧ List.Forall₂ LevelEq (ls.map (·.subst (N.at_ m (l 3)) us₀)) us)
  refine wp_seq (wp_mono (Q' := fun m' l' => ∃ G', Went B m G m' G' ∧ G'.inst I₀ = some (N.at_ m (l 3), us₀) ∧
    Src m' G' (l' 6) ∧ l' 9 = l 9 ∧ ∀ i < 6, l' i = if i = 5 then I₀ else l i) ?_ ?_)
  · refine wp_when (fun k1 => wp_seq (wp_set (wp_seq (wp_need fun k2 => ?_)))) fun k1 => ?_
    · have k1 : l 4 ≠ 2 ^ 31 := k1
      simp only [Cnd.holds, Exp.eval, idxE, set, Nat.reduceEqDiff, ite_true, ite_false] at k2
      have nd : ∀ i, rd m₁ .nd i = rd m .nd i := S₁.same .nd (by decide)
      have ci : ∀ i, rd m₁ .ci i = rd m .ci i := S₁.same .ci (by decide)
      have cl : ∀ i, rd m₁ .cl i = rd m .cl i := S₁.same .cl (by decide)
      have dw : ∀ i, rd m₁ .dw i = rd m .dw i := S₁.cells.col .dw (by decide)
      rw [nd, ci] at k2
      obtain ⟨k2, k3⟩ := k2
      have h5 : l 4 < 2 ^ 31 := by omega
      obtain ⟨_, k4⟩ := CmpHost.used N hI.tabs h5 (keptE_ok (k5.resolve_right k1)) (by omega)
      obtain ⟨c, ls, rfl, c1, c2⟩ := node_const hI k4 k2
      have K₁ := (S₁.step 0).grow
      refine wp_seq (call_of (R := fun m' r => ∃ G' vs, Went B m₁ G₁ m' G' ∧ r < 2 ^ 32 ∧
        List.Forall₂ LevelEq (ls.map (·.subst (N.at_ m (l 3)) us₀)) vs ∧ G'.con (idxOf (rd m .nd (l 4))) r = some (c, vs)) (fun k hk => ?_) ?_)
      · have e : ([listE &7, &5].map (·.eval m₁ (set (set (set l 5 I₀) 6 I₀) 7 (rd m₁ .nd (l 4))))) = [rd m .nd (l 4) % 2 ^ 27, I₀] := by
          rw [← nd]; rfl
        refine e ▸ wp_mono ((hV k hk).levels m₁ G₁ _ I₀ ls _ _ (S₁.step 0).inv (K₁.ghost.list c2) i1) ?_
        rintro _ _ ⟨G', vs, a1, a2, -, a3, a4⟩
        exact ⟨G', vs, a1, a2, a3, a4 _ _ (K₁.ghost.name c1)⟩
      rintro m₂ r ⟨G₂, vs, S₂, r1, r2, r3⟩
      have S := S₁.trans S₂
      have ci : ∀ i, rd m₂ .ci i = rd m .ci i := S.same .ci (by decide)
      have cl : ∀ i, rd m₂ .cl i = rd m .cl i := S.same .cl (by decide)
      have dw : ∀ i, rd m₂ .dw i = rd m .dw i := S.cells.col .dw (by decide)
      refine call_of (R := fun m' I => ∃ G', Went B m₂ G₂ m' G' ∧ I < 2 ^ 32 ∧
        vs.length = (N.at_ m₂ (rd m .cl (rd m .ci (idxOf (rd m .nd (l 4)))))).length ∧
        G'.inst I = some (N.at_ m₂ (rd m .cl (rd m .ci (idxOf (rd m .nd (l 4))))), vs)) (fun k hk => ?_) ?_
      · have e : ([L .cl (L .ci (idxE &7)), &6].map (·.eval m₂ (set (set (set (set l 5 I₀) 6 I₀) 7 (rd m₁ .nd (l 4))) 6 r))) =
            [rd m .cl (rd m .ci (idxOf (rd m .nd (l 4)))), r] := by
          rw [← cl, ← ci, ← nd]; rfl
        exact e ▸ (hV k hk).inst m₂ G₂ _ r c vs _ (S₂.step 0).inv r3 (rd_lt m .cl _)
      rintro m₃ I ⟨G₃, S₃, a1, a2, a3⟩
      rw [N.same _ dw] at a2 a3
      refine ⟨G₃, S.trans S₃, (S₂.trans S₃).step 0 |>.grow.ghost.inst i1, ⟨a1, _, _, a3, .inr ⟨k1, k3, c, ls, k4, rfl, a2, r2⟩⟩, rfl, fun i hi => ?_⟩
      simp only [set, show i ≠ 6 by omega, show i ≠ 7 by omega, ite_false]
    · have k1 : l 4 = 2 ^ 31 := Classical.not_not.mp k1
      exact ⟨G₁, S₁, i1, ⟨i0, _, _, i1, .inl ⟨k1, rfl, rfl⟩⟩, rfl, fun i hi => by simp only [set, show i ≠ 6 by omega, ite_false]⟩
  rintro m₂ l₂ ⟨G₂, S, i2, ⟨b1, ps, us, b2, b3⟩, j9, j⟩
  have hI₂ := (S.step 0).inv
  have K := (S.step 0).grow
  have hC₂ := CmpHost.rows (N := N) hI₂.tabs
  have g1 : rd m₂ .gl 161 = rd m .gl 161 := S.cells.gl 161 (by decide) (by decide)
  refine wp_seq (wp_set (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store
    (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_set (wp_store ?_))))))))))))))))))))
  ev
  have j0 := j 0 (by decide); have j1 := j 1 (by decide); have j2 := j 2 (by decide); have j3 := j 3 (by decide)
  have j4 := j 4 (by decide); have j5 := j 5 (by decide)
  simp only [Nat.reduceEqDiff, ite_true, ite_false] at j0 j1 j2 j3 j4 j5
  rw [j0, j1, j2, j3, j4, j5, j9]
  simp only [rd_wr_col (show Col.gl ≠ .we by decide), g1]
  generalize hq : rd m .gl 161 = q at *
  rw [show q * 2 ^ 3 % 2 ^ 64 = 8 * q by omega]
  simp only [show ∀ i < 8, (8 * q + i) % 2 ^ 64 = 8 * q + i from fun i _ => by omega, Nat.reduceLT]
  rw [show (q + 1) % 2 ^ 64 = q + 1 by omega]
  let v : Nat → Nat := fun | 0 => l 0 | 1 => l 1 | 2 => l 2 | 3 => l₂ 6 | 4 => I₀ | 5 => l 4 | 6 => l 3 | 7 => l 9 | _ => 0
  have F0 : FrameCells m₂ q v 0 m₂ := ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, .refl _, fun _ _ _ => rfl⟩
  obtain ⟨w1, w2, M, wc⟩ := (((((((F0.next h6 (by decide) (by show l 0 < _; omega)).next h6 (by decide) h2).next h6 (by decide) h3).next h6
    (by decide) b1).next h6 (by decide) i0).next h6 (by decide) (by show l 4 < _; omega)).next h6 (by decide) h4).next h6 (by decide) h9
  change ∃ G', Inv (wr (wr _ .we (8 * q + 7) (v 7)) .gl 161 (q + 1)) G' B
  generalize wr _ .we (8 * q + 7) (v 7) = m₃ at w1 w2 M wc ⊢
  have M' : Mine m₂ (wr m₃ .gl 161 (q + 1)) := M.wr (.inr ⟨rfl, by decide, by decide⟩)
  have e0 : rd (wr m₃ .gl 161 (q + 1)) .gl 161 = q + 1 := by
    rw [rd_wr_same]; exact Nat.mod_eq_of_lt (by simp only [Col.size]; omega)
  have w1 : ∀ i < 8, rd (wr m₃ .gl 161 (q + 1)) .we (8 * q + i) = v i := fun i hi => (rd_wr_col (by decide) _ _ _ _).trans (w1 i hi)
  have w2 : ∀ i < 8 * q, rd (wr m₃ .gl 161 (q + 1)) .we i = rd m₂ .we i := fun i hi => (rd_wr_col (by decide) _ _ _ _).trans (w2 i hi)
  have g3 : rd (wr m₃ .gl 161 (q + 1)) .gl 160 = rd m₂ .gl 160 :=
    (rd_wr_ne _ _ _ (by decide)).trans (wc .gl (by decide) _)
  have g4 : ∀ c ∈ [Col.xg, .xe], ∀ i, rd (wr m₃ .gl 161 (q + 1)) c i = rd m₂ c i := fun c hc i =>
    (rd_wr_col (by rintro rfl; revert hc; decide) _ _ _ _).trans (wc c (by rintro rfl; revert hc; decide) i)
  generalize wr m₃ .gl 161 (q + 1) = m₄ at *
  have S₂ := hC₂.size
  refine ⟨G₂, (hI₂.mine (N := N) M' ⟨⟨by rw [g3]; exact S₂.1, by omega⟩, fun p hp => ?_, fun e he => ?_⟩ 0).inv⟩
  · rw [g4 .xg (by decide), g4 .xe (by decide)]
    exact (hC₂.row p (g3 ▸ hp)).step S₂.2 (fun i hi => w2 i (by omega)) (by omega)
  · by_cases h : e = q
    · subst h
      refine ⟨⟨w, l 1, l 2, ps, us, N.at_ m (l 3), us₀, l 9⟩, ⟨?_, w1 1 (by decide), w1 2 (by decide), ?_, ?_, w1 7 (by decide)⟩, ?_, own, ?_⟩
      · rw [fcell, w1 0 (by decide), K.ghost.term]; exact hw
      · rw [fcell, w1 3 (by decide)]; exact b2
      · rw [fcell, w1 4 (by decide)]; exact i2
      all_goals
        have dw : ∀ i, rd m₄ .dw i = rd m .dw i := fun i => (M'.1 .dw (by decide) i).trans (S.cells.col .dw (by decide) i)
      · rw [fcell, w1 6 (by decide), N.same _ dw]; rfl
      · have c : ∀ c ∈ [Col.nd, .ci, .cl], ∀ i, rd m₄ c i = rd m c i := fun c hc i =>
          (M'.1 c (by revert c; decide) i).trans (S.same c (by revert c; decide) i)
        simp only [fcell, w1 5 (by decide), c .nd (by decide), c .ci (by decide), c .cl (by decide), N.same _ dw, K.ghost.term]
        exact b3
    · exact (hC₂.frm e (by omega)).step (by omega) (fun i hi => w2 i (by omega)) fun c hc => M'.1 c (by revert c; decide)

end Soulgem.R.Blk
