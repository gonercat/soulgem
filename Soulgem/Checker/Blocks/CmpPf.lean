module

public import Soulgem.Checker.Blocks.CmpNode

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {N : Naming} {B : Blocks Φ} {m m' : Mem} {G G' : Ghost} {P : Fn → Stmt} {n : Nat} {l l' : Loc}
  {Q : Mem → Loc → Prop} {g t e d s x : Nat} {gg tt : Tree} {f : Frm} [Tabs B] [CmpHost N B]

omit [CmpHost N B] in
theorem Went.same (h : Went B m G m' G') (c : Col) (hc : c ∈ [Col.nd, .mk, .lt, .wt, .ci, .ck, .cl, .ct, .cp, .rr, .ru, .jt, .jw, .ld])
    (i : Nat) : rd m' c i = rd m c i := (h.step 0).grow.fixed c hc i

omit [CmpHost N B] in
theorem cmpLevels_ok (hI : Inv m G B) (A : NodeAt N m G l g t e d s x gg tt f) {fn : Fn} {a b : Exp} {va vb : Nat}
    {SL SR : Ghost → Nat → Prop} (ea : ∀ m' l', (∀ y < 13, l' y = l y) → a.eval m' l' = va)
    (eb : ∀ m' l', (∀ y < 13, l' y = l y) → b.eval m' l' = vb)
    (hL : ∀ I, G.inst I = some (f.lps s) → ∀ k < n, Runs P k fn [va, I] m fun m' r => ∃ G', Went B m G m' G' ∧ SL G' r)
    (hR : ∀ m₁ G₁ I, Went B m G m₁ G₁ → G₁.inst I = some (f.ps₀, f.us₀) → ∀ k < n,
      Runs P k fn [vb, I] m₁ fun m' r => ∃ G', Went B m₁ G₁ m' G' ∧ SR G' r)
    (mono : ∀ G₁ G₂ r, G₁.Le G₂ → SL G₁ r → SL G₂ r)
    (h1 : va = vb → f.lps s = (f.ps₀, f.us₀) → f.Row (Ann Φ) x s d gg tt)
    (h2 : ∀ G' r, SL G' r → SR G' r → x < 2 → f.Row (Ann Φ) x s d gg tt) :
    wp P (fun _ => True) n (cmpLevels fn a b) (Alike B m G l d s x gg tt f) m l := by
  have he := A.he
  have i4 : G.inst (rd m .we ((8 * e + 4) % 2 ^ 64)) = some (f.ps₀, f.us₀) := by
    rw [show (8 * e + 4) % 2 ^ 64 = 8 * e + 4 by omega]; exact A.frame.inst₀
  have i3 : G.inst (rd m .we ((8 * e + 3) % 2 ^ 64)) = some (f.ps, f.us) := by
    rw [show (8 * e + 3) % 2 ^ 64 = 8 * e + 3 by omega]; exact A.frame.inst
  refine wp_seq (wp_mono (Q' := fun m' l' => m = m' ∧ (∀ y < 13, l' y = l y) ∧ G.inst (l' 13) = some (f.lps s)) ?_ ?_)
  · refine wp_ite (fun h => wp_set ⟨rfl, fun y hy => ?_, ?_⟩) fun h => wp_set ⟨rfl, fun y hy => ?_, ?_⟩
    · exact if_neg (by omega)
    · ev; rw [A.l4] at h; rw [A.l12, Frm.lps, ite_eq_right h]; exact i4
    · exact if_neg (by omega)
    · ev; rw [A.l4] at h; rw [A.l12, Frm.lps, ite_eq_left (by simpa using h)]; exact i3
  rintro _ l₁ ⟨rfl, j1, j2⟩
  have q : (&12 ⊞ #4 : Exp).eval m l₁ = 8 * e + 4 := by
    simp only [Exp.eval, j1 12 (by decide), A.l12]; omega
  have i4 : G.inst (rd m .we ((&12 ⊞ #4 : Exp).eval m l₁)) = some (f.ps₀, f.us₀) := by rw [q]; exact A.frame.inst₀
  have key : ∀ l₂ : Loc, (∀ y < 13, l₂ y = l y) → l₂ 13 = l₁ 13 → l₂ 14 = rd m .we ((&12 ⊞ #4 : Exp).eval m l₁) →
      wp P (fun _ => True) n (.ite (&13 ≐ &14 ⋏ a ≐ b) .skip (need (&5 ≺ #2) ;; .call 13 fn [a, &13] ;;
        .call 14 fn [b, &14] ;; need (&13 ≐ &14))) (Alike B m G l d s x gg tt f) m l₂ := by
    generalize rd m .we ((&12 ⊞ #4 : Exp).eval m l₁) = I at i4
    intro l₂ j3 j13 j14
    refine wp_ite (fun ⟨h, h'⟩ => wp_skip ⟨⟨G, .refl hI⟩, fun y hy => j3 y (by omega), ?_⟩) fun _ => ?_
    · simp only [Cnd.holds, ea m l₂ j3, eb m l₂ j3] at h h'
      have h : l₂ 13 = l₂ 14 := h
      rw [j13, j14] at h
      exact h1 h' (Option.some.inj (j2.symm.trans (h ▸ i4)))
    refine wp_seq (wp_need fun h => wp_seq (call_of (R := fun m' r => ∃ G', Went B m G m' G' ∧ SL G' r) (fun k hk => ?_) ?_))
    · simp only [List.map_cons, List.map_nil, ea m l₂ j3]
      exact hL _ (by show G.inst (l₂ 13) = _; rw [j13]; exact j2) k hk
    rintro m₁ r₁ ⟨G₁, S₁, hr₁⟩
    have hx : x < 2 := by
      have h : l₂ 5 < 2 := h
      rwa [j3 5 (by decide), A.l5] at h
    have j4 : ∀ y < 13, set l₂ 13 r₁ y = l y := fun y hy => (if_neg (by omega)).trans (j3 y hy)
    refine wp_seq (call_of (R := fun m' r => ∃ G', Went B m₁ G₁ m' G' ∧ SR G' r) (fun k hk => ?_) ?_)
    · simp only [List.map_cons, List.map_nil, eb m₁ _ j4]
      exact hR m₁ G₁ _ S₁ ((S₁.step 0).grow.ghost.inst (by show G.inst (l₂ 14) = _; rw [j14]; exact i4)) k hk
    rintro m₂ r₂ ⟨G₂, S₂, hr₂⟩
    refine wp_need fun h => ⟨⟨G₂, S₁.trans S₂⟩, fun y hy => (if_neg (by omega)).trans (j4 y (by omega)), ?_⟩
    have h : r₁ = r₂ := h
    exact h2 G₂ r₂ (mono _ _ _ (S₂.step 0).grow.ghost (h ▸ hr₁)) hr₂ hx
  exact wp_seq (wp_set (key _ (fun y hy => (if_neg (by omega)).trans (j1 y hy)) rfl rfl))

theorem or_lt {x : Nat} (h : x < 4) : x ||| 1 < 4 := by
  match x, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide

theorem evals {us vs : List RawLevel} (h : List.Forall₂ LevelEq us vs) {ℓ : Nat} (lv : Name → Level ℓ) :
    us.map (·.eval lv) = vs.map (·.eval lv) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h lv]

theorem cellOf_ok {a b : Col} {et ew : Exp} {t' : Nat} {i y : Nat} (hi : i < 3) (e1 : et.eval m l = t')
    (e2 : ew.eval m l = rd m .nd t')
    (hQ : Q m (set l y (rd m (if t' < 2 ^ 30 then a else b) (idxOf (rd m .nd t') * 3 + i)))) :
    wp P (fun _ => True) n (cellOf a b et ew i y) Q m l := by
  have h : rd m .nd t' / 2 ^ 27 % 2 ^ 31 = idxOf (rd m .nd t') := rfl
  have h' : idxOf (rd m .nd t') < 2 ^ 31 := Nat.mod_lt _ (by decide)
  refine wp_ite (fun h1 => wp_set ?_) fun h1 => wp_set ?_ <;> ev <;> rw [e1] at h1 <;>
    rw [e2, h, show (idxOf (rd m .nd t') * 3 % 2 ^ 64 + i) % 2 ^ 64 = idxOf (rd m .nd t') * 3 + i by omega]
  · rw [ite_eq_left h1] at hQ; exact hQ
  · rw [ite_eq_right h1] at hQ; exact hQ

theorem cmpNode_ok (hV : ∀ k < n, Levs N B P k) (hI : Inv m G B) (A : NodeAt N m G l g t e d s x gg tt f) :
    wp P (fun _ => True) n cmpNode (Alike B m G l d s x gg tt f) m l := by
  have hC := CmpHost.rows (N := N) hI.tabs
  have W : ∃ G', Went B m G m G' := ⟨G, .refl hI⟩
  have hd := A.hd; have hs := A.hs; have hx := A.hx
  have lt : ∀ {t tt}, G.term t = some tt → t < 2 ^ 31 := term_lt hI.toCore
  have pr : ∀ {l' : Loc} {p a b ed ex : Exp} {g' t' x' : Nat} {gg' tt' : Tree} (y : Nat), y ≤ 1 →
      (premE p a b ed &4 ex).holds m l' → (∀ y < 13, l' y = l y) → a.eval m l' = g' → b.eval m l' = t' →
      G.term g' = some gg' → G.term t' = some tt' → ed.eval m l' = d + y → ex.eval m l' = x' → x' < 4 →
      f.Row (Ann Φ) x' s (d + y) gg' tt' := by
    intro l' p a b ed ex g' t' x' gg' tt' y hy h j ha hb hg ht h1 h2 h3
    have h4 : (&4 : Exp).eval m l' = s := (j 4 (by decide)).trans A.l4
    have := prem hC h ((j 2 (by decide)).trans A.l2) A.frame A.he ha hb hg ht (lt hg) (lt ht)
      (by rw [h1]; omega) (by rw [h4]; exact hs) (by rw [h2]; exact h3)
    rwa [h1, h2, h4] at this
  have two : ∀ {a b a' b' : Tree}, f.Names s a a' → f.Names s b b' → f.w.levelsIn f.ps₀ →
      (a.levelsIn (f.lps s).1 && b.levelsIn (f.lps s).1) = true → (a'.levelsIn f.ps₀ && b'.levelsIn f.ps₀) = true :=
    fun h1 h2 hw h => Bool.and_eq_true_iff.mpr ((Bool.and_eq_true_iff.mp h).imp (h1 hw) (h2 hw))
  have r0 : ∀ y < 13, l y = l y := fun _ _ => rfl
  have d0 : (&3 : Exp).eval m l = d + 0 := A.l3
  have d1 : ∀ {l' : Loc}, (∀ y < 13, l' y = l y) → (&3 ⊞ #1 : Exp).eval m l' = d + 1 := fun j => by
    simp only [Exp.eval, j 3 (by decide), A.l3]; omega
  have fg : (fnE &10).eval m l = fnOf (rd m .nd g) := by simp only [fnE, Exp.eval, A.l10]; rfl
  have ag : (argE &10).eval m l = argOf (rd m .nd g) := by simp only [argE, Exp.eval, A.l10]; rfl
  have ft : (fnE &11).eval m l = fnOf (rd m .nd t) := by simp only [fnE, Exp.eval, A.l11]; rfl
  have at' : (argE &11).eval m l = argOf (rd m .nd t) := by simp only [argE, Exp.eval, A.l11]; rfl
  have cells : ∀ {a b : Col} {l' : Loc} {i : Nat} {Q} {Q' : Mem → Loc → Prop}, i < 3 → (∀ y < 13, l' y = l y) → (∀ l₁ : Loc, (∀ y < 13, l₁ y = l y) →
      l₁ 13 = rd m (if g < 2 ^ 30 then a else b) (idxOf (rd m .nd g) * 3 + i) → l₁ 14 = rd m (if t < 2 ^ 30 then a else b) (idxOf (rd m .nd t) * 3 + i) →
        wp P (fun _ => True) n Q Q' m l₁) →
      wp P (fun _ => True) n (cellOf a b &0 &10 i 13) (wp P (fun _ => True) n (cellOf a b &1 &11 i 14 ;; Q) Q') m l' :=
    fun hi j hQ => cellOf_ok hi ((j 0 (by decide)).trans A.l0) ((j 10 (by decide)).trans A.l10) (wp_seq (cellOf_ok hi
      ((j 1 (by decide)).trans A.l1) ((j 11 (by decide)).trans A.l11) (hQ _ (fun y hy => (if_neg (by omega)).trans
        ((if_neg (by omega)).trans (j y hy))) rfl rfl)))
  refine wp_ite (fun h => wp_need fun ⟨h1, h2, h3⟩ => ?_) fun h => wp_ite (fun h' => wp_need fun ⟨h1, h2, h3⟩ => ?_)
    fun h' => wp_ite (fun h1 => ?_) fun h1 => wp_seq (wp_need fun h2 => ?_)
  · simp only [Cnd.holds, Exp.eval, A.l10, A.l11] at h h1
    obtain ⟨a, b, rfl, a1, b1⟩ := node_app hI A.left h
    obtain ⟨a', b', rfl, a2, b2⟩ := node_app hI A.right h1
    have p := pr 0 (by decide) h2 r0 fg ft a1 a2 d0 A.l5 hx
    have q := pr 0 (by decide) h3 r0 ag at' b1 b2 d0 A.l5 hx
    refine ⟨W, fun _ _ => rfl, fun f' lk => ?_, two p.2 q.2⟩
    rw [Frm.gen_app]
    exact .app (p.1 f' lk) (q.1 f' lk)
  · simp only [Cnd.holds, Exp.eval, A.l10, A.l11] at h h' h1
    have : rd m .nd g / 2 ^ 62 = 1 ∨ rd m .nd g / 2 ^ 62 = 2 := by omega
    rcases this with h4 | h4
    · obtain ⟨a, b, rfl, a1, b1⟩ := node_lam (N := N) hI A.left h4
      obtain ⟨a', b', rfl, a2, b2⟩ := node_lam (N := N) hI A.right (h1.symm.trans h4)
      have p := pr 0 (by decide) h2 r0 fg ft a1 a2 d0 A.l5 hx
      have q := pr 1 (by decide) h3 r0 ag at' b1 b2 (d1 r0) A.l5 hx
      refine ⟨W, fun _ _ => rfl, fun f' lk => ?_, two p.2 q.2⟩
      rw [Frm.gen_lam]
      exact .lam (p.1 f' lk) (q.1 f' lk)
    · obtain ⟨a, b, rfl, a1, b1⟩ := node_pi (N := N) hI A.left h4
      obtain ⟨a', b', rfl, a2, b2⟩ := node_pi (N := N) hI A.right (h1.symm.trans h4)
      have p := pr 0 (by decide) h2 r0 fg ft a1 a2 d0 A.l5 hx
      have q := pr 1 (by decide) h3 r0 ag at' b1 b2 (d1 r0) A.l5 hx
      refine ⟨W, fun _ _ => rfl, fun f' lk => ?_, two p.2 q.2⟩
      rw [Frm.gen_pi]
      exact .pi (p.1 f' lk) (q.1 f' lk)
  · simp only [Cnd.holds, Exp.eval, A.l10] at h1
    exact cmpVar_ok hI A h1
  simp only [Cnd.holds, Exp.eval, A.l10, A.l11] at h2
  refine wp_ite (fun h3 => ?_) fun h3 => wp_ite (fun h4 => wp_seq (wp_need fun h5 => ?_)) fun h4 => wp_ite (fun h5 => ?_)
    fun h5 => wp_seq (wp_need fun h6 => ?_)
  · simp only [Cnd.holds, Exp.eval, A.l10] at h3
    obtain ⟨u, rfl⟩ := node_sort hI A.left h3
    obtain ⟨u', rfl⟩ := node_sort hI A.right (h2.symm.trans h3)
    refine cmpLevels_ok (N := N) hI A (va := idxOf (rd m .nd g)) (vb := idxOf (rd m .nd t))
      (SL := fun G r => ∃ v, G.leaf 1 r 0 = some (.sort v) ∧ LevelEq (u.subst (f.lps s).1 (f.lps s).2) v)
      (SR := fun G r => ∃ v, G.leaf 1 r 0 = some (.sort v) ∧ LevelEq (u'.subst f.ps₀ f.us₀) v ∧ u'.levelsIn f.ps₀)
      (fun _ l' j => by simp only [idxE, Exp.eval, j 10 (by decide), A.l10]; rfl)
      (fun _ l' j => by simp only [idxE, Exp.eval, j 11 (by decide), A.l11]; rfl)
      (fun I hi k hk => wp_mono ((hV k hk).linst m G g u I _ _ hI A.left h3 hi) fun m' l' ⟨G', v, h6, h7, h8, _⟩ => ⟨G', h6, v, h7, h8⟩)
      (fun m₁ G₁ I S hi k hk => ?_) (fun _ _ _ hg ⟨v, h6, h7⟩ => ⟨v, hg.leaf h6, h7⟩) (fun h6 h7 => ?_) fun G' r => ?_
    · rw [← S.same .nd (by decide) t]
      exact wp_mono ((hV k hk).linst m₁ G₁ t u' I _ _ (S.step 0).inv (by rw [(S.step 0).grow.ghost.term]; exact A.right)
        (by rw [S.same .nd (by decide)]; exact h2.symm.trans h3) hi) fun m' l' ⟨G', v, h6, h7, h8⟩ => ⟨G', h6, v, h7, h8⟩
    · cases CmpHost.sort N hI.tabs A.left A.right h6
      refine ⟨fun f' lk => ?_, fun _ hg => by rwa [h7] at hg⟩
      rw [Frm.gen_sort, lk.lps h7]; exact .of_eq rfl
    · rintro ⟨v, h6, h7⟩ ⟨v', h8, h9, h11⟩ h10
      refine ⟨fun f' lk => ?_, fun _ _ => h11⟩
      cases lk.low h10
      cases h6.symm.trans h8
      rw [Frm.gen_sort]
      exact .sort h10 fun lv => (h7 lv).trans (h9 lv).symm
  · simp only [Cnd.holds, Exp.eval, idxE, A.l10, A.l11] at h4 h5
    obtain ⟨c, us, rfl, c1, c2⟩ := node_const hI A.left h4
    obtain ⟨c', us', rfl, c1', c2'⟩ := node_const hI A.right (h2.symm.trans h4)
    have h5 : idxOf (rd m .nd g) = idxOf (rd m .nd t) := h5
    cases (h5 ▸ c1).symm.trans c1'
    refine cmpLevels_ok (N := N) hI A (va := rd m .nd g % 2 ^ 27) (vb := rd m .nd t % 2 ^ 27)
      (SL := fun G' r => ∃ vs, List.Forall₂ LevelEq (us.map (·.subst (f.lps s).1 (f.lps s).2)) vs ∧
        G'.con (idxOf (rd m .nd g)) r = some (c, vs))
      (SR := fun G' r => us'.all (·.levelsIn f.ps₀) ∧ ∃ vs, List.Forall₂ LevelEq (us'.map (·.subst f.ps₀ f.us₀)) vs ∧
        G'.con (idxOf (rd m .nd g)) r = some (c, vs))
      (fun _ l' j => by simp only [listE, Exp.eval, j 10 (by decide), A.l10])
      (fun _ l' j => by simp only [listE, Exp.eval, j 11 (by decide), A.l11])
      (fun I hi k hk => wp_mono ((hV k hk).levels m G _ I us _ _ hI c2 hi) fun m' l' ⟨G', v, h6, _, _, h7, h8⟩ =>
        ⟨G', h6, v, h7, h8 _ _ c1⟩)
      (fun m₁ G₁ I S hi k hk => wp_mono ((hV k hk).levels m₁ G₁ _ I us' _ _ (S.step 0).inv
        ((S.step 0).grow.ghost.list c2') hi) fun m' l' ⟨G', v, h6, _, h9, h7, h8⟩ =>
        ⟨G', h6, h9, v, h7, h8 _ _ ((S.step 0).grow.ghost.name c1)⟩)
      (fun _ _ _ hg ⟨v, h6, h7⟩ => ⟨v, h6, hg.con h7⟩) (fun h6 h7 => ?_) fun G' r => ?_
    · cases (h6 ▸ c2).symm.trans c2'
      refine ⟨fun f' lk => ?_, fun _ hg => by rwa [h7] at hg⟩
      rw [Frm.gen_const, lk.lps h7]; exact .of_eq rfl
    · rintro ⟨v, h6, h7⟩ ⟨h11, v', h8, h9⟩ h10
      refine ⟨fun f' lk => ?_, fun _ _ => h11⟩
      cases lk.low h10
      cases h7.symm.trans h9
      rw [Frm.gen_const]
      exact .const h10 fun lv => (evals h6 lv).trans (evals h8 lv).symm
  · simp only [Cnd.holds, Exp.eval, A.l10] at h5
    obtain ⟨a, v, b, rfl, a1, v1, b1⟩ := node_letE (N := N) hI A.left h5
    obtain ⟨a', v', b', rfl, a2, v2, b2⟩ := node_letE (N := N) hI A.right (h2.symm.trans h5)
    refine wp_seq (cells (by decide) r0 fun l₁ j1 q1 q2 => wp_seq (wp_need fun p1 => wp_seq (cells (by decide) j1 fun l₂ j2 q3 q4 =>
      wp_seq (wp_need fun p2 => wp_seq (cells (by decide) j2 fun l₃ j3 q5 q6 => wp_need fun p3 => ?_)))))
    have r1 := pr 0 (by decide) p1 j1 q1 q2 a1 a2 ((j1 3 (by decide)).trans A.l3) ((j1 5 (by decide)).trans A.l5) hx
    have r2 := pr 0 (by decide) p2 j2 q3 q4 v1 v2 ((j2 3 (by decide)).trans A.l3) (x' := x ||| 1)
      (by simp only [Exp.eval]; rw [j2 5 (by decide), A.l5]) (or_lt hx)
    have r3 := pr 1 (by decide) p3 j3 q5 q6 b1 b2 (d1 j3) ((j3 5 (by decide)).trans A.l5) hx
    refine ⟨W, fun y hy => j3 y (by omega), fun f' lk => ?_, fun hw hg => ?_⟩
    · rw [Frm.gen_letE]
      exact .letE hx (r1.1 f' lk) (r2.1 f' (lk.mono fun h => Nat.le_trans h (Nat.left_le_or ..))) (r3.1 f' lk)
    · simp only [Tree.levelsIn, Bool.and_eq_true] at hg ⊢
      exact ⟨⟨r1.2 hw hg.1.1, r2.2 hw hg.1.2⟩, r3.2 hw hg.2⟩
  · simp only [Cnd.holds, Exp.eval, A.l10] at h6
    obtain ⟨S, a, rfl, s1, a1⟩ := node_proj hI A.left h6
    obtain ⟨S', a', rfl, s2, a2⟩ := node_proj hI A.right (h2.symm.trans h6)
    refine wp_seq (cells (by decide) r0 fun l₁ j1 q1 q2 => wp_seq (wp_need fun p1 => wp_seq (cells (by decide) j1 fun l₂ j2 q3 q4 =>
      wp_seq (wp_need fun p2 => wp_seq (cells (by decide) j2 fun l₃ j3 q5 q6 => wp_need fun p3 => ?_)))))
    have p1 : l₁ 13 = l₁ 14 := p1
    have p2 : l₂ 13 = l₂ 14 := p2
    have q1 : _ = pcell m g 0 := q1; have q2 : _ = pcell m t 0 := q2; have q3 : _ = pcell m g 1 := q3; have q4 : _ = pcell m t 1 := q4
    rw [q1, q2] at p1; rw [q3, q4] at p2
    cases (p1 ▸ s1).symm.trans s2
    have r := pr 0 (by decide) p3 j3 q5 q6 a1 a2 ((j3 3 (by decide)).trans A.l3) ((j3 5 (by decide)).trans A.l5) hx
    refine ⟨W, fun y hy => j3 y (by omega), fun f' lk => ?_, r.2⟩
    rw [Frm.gen_proj, p2]
    exact .proj (r.1 f' lk)

end Soulgem.R.Blk
