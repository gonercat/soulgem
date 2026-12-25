module

public import Soulgem.Checker.Evaluate.WalkRecOk

@[expose] public section

namespace Soulgem.R.Walk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {Y : Fn → Stmt} {n : Nat} {m₀ m m' : Mem} {G₀ G G' : Ghost} {sp : Nat}
  {l₀ l l' : Loc} {S : Named B → Tree → Prop} {R q q' t e s : Nat}

theorem More.of_step (U : Up m₀ G₀ B m G sp room) (T : Step m G B m' G' sp) (hq : q ≤ vsp m₀ + room) : More m G q m' G' q :=
  ⟨T.grow, fun i hi => T.st i (by have := U.vsp; omega), Nat.le_refl _⟩

theorem Live.more (L : Live S m G R q t e s) (M : More m G q m' G' q) (W : Vals m G) : Live S m' G' R q t e s where
  recs := L.recs.more M
  head := L.head.more M
  list := L.list
  tree w a h1 h2 := by
    obtain ⟨u, us, h3, h4, h5⟩ := L.tree w a h1 h2
    exact ⟨u, us, h3.more M L.recs W L.head, h4.more M L.recs W, h5⟩

omit [Tabs B] in
theorem red_mid {w : World B} {f : Tree} {xs ys : List Tree} {e u : Tree} (h : w.Red e u) :
    w.Red (f.apps (xs ++ e :: ys)) (f.apps (xs ++ u :: ys)) := by
  have a : ∀ x : Tree, xs ++ x :: ys = (xs ++ [x]) ++ ys := fun x => by simp
  rw [a, a, apps_append, apps_append _ (xs ++ [u])]; exact red_head (red_last h) ys

theorem Den.fill {w : Named B} {v : Nat} {s : Tree} (h : Den m G R q w v 0 s) : Fill m G w v s := by
  cases h with
  | val h => exact h
  | clo _ _ h => exact absurd rfl h

theorem wp_rec [Forms B] (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True)
    (hc : ∀ j < n, NatconSpec B (prog Y) j) (V : Base m₀ G₀ sp l₀ B m G l)
    (L : Live S m G (vsp m₀) (l 6) (l 7) (l 8) (l 9)) (h8 : l 8 ≠ 0) (h11 : l 11 = 0) (h : rd m .nd (l 7) / 2 ^ 58 = 50)
    (h4 : l₀ 4 = sp) (hsp : sp ≤ 2 ^ 31) (h14 : l 14 = idxOf (rd m .nd (l 7))) :
    wp (prog Y) (fun _ => True) n walkP.recursor (Walks m₀ G₀ sp l₀ S) m l := by
  have hI := V.up.inv
  obtain ⟨he, tt, ht⟩ := L.head.2 h8
  obtain ⟨c, us₀, rfl, hn⟩ : ∃ c us, tt = .const c us ∧ G.name (l 14) = some c := by
    cases (hI.terms _ _ ht).node with
    | const _ h1 _ => exact ⟨_, _, rfl, h14 ▸ h1⟩
    | _ => omega
  generalize ha : l 14 = a at *
  have r32 : ∀ {m : Mem} (x i), rr m x i < 2 ^ 32 := fun x i => rd_lt _ .rr _
  refine wp_seq (wp_set ?_)
  have e16 : (Soulgem.R.L .rr (rowE &14)).eval m l = rr m a 0 := by evloc [rowE, ha, rr]; congr 1; have : rd m .ci a < 2 ^ 32 := rd_lt m .ci a; omega
  rw [e16]
  refine wp_ite (fun _ => wp_set ⟨G, (V.put (by decide)).put (by decide), .inl rfl⟩) fun h0 => ?_
  have h0 : rr m a 0 ≠ 0 := h0
  refine wp_seq (wp_find (a := rr m a 0 - 1) L.recs L.list ?_ (by have := r32 (m := m) a 0; omega) fun l₁ g1 g2 g3 => ?_)
  · evloc; have := r32 (m := m) a 0; omega
  have g3 : 1 < l₁ 12 → Nth m (vsp m₀) (l 6) (l 9) (rr m a 0 - 1) (l₁ 12) := g3
  have g : ∀ j, j ∉ [12, 13, 16] → l₁ j = l j := fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rw [g1 j hj.1 hj.2.1]; simp only [set, hj.2.2, ite_false]
  have V₁ : Base m₀ G₀ sp l₀ B m G l₁ := V.of V.up fun i hi => g i (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
  refine wp_ite (fun h1 => ?_) fun _ => wp_set ⟨G, V₁.put (by decide), .inl rfl⟩
  have N := g3 h1
  obtain ⟨k0, k1, k2⟩ := N.is.cells L.recs
  obtain ⟨s1, n1⟩ := L.recs.recs _ N.is
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))
  evloc [stE, k0, k1, k2]
  generalize hl₀ : set (set (set l₁ 28 _) 29 _) 17 _ = l₀'
  have f₀ : ∀ j, j ∉ [12, 13, 16, 17, 28, 29] → l₀' j = l j := fun j hj => by
    have h' : j ≠ 17 ∧ j ≠ 28 ∧ j ≠ 29 ∧ j ∉ [12, 13, 16] := by simp at hj ⊢; omega
    subst hl₀; simp only [set, h'.1, h'.2.1, h'.2.2.1, ite_false]; exact g j h'.2.2.2
  have f28 : l₀' 28 = rd m .st (l₁ 12) := by subst hl₀; rfl
  have f29 : l₀' 29 = rd m .st (l₁ 12 + 1) := by subst hl₀; rfl
  have f17₀ : l₀' 17 = rd m .st (l₁ 12 + 2) := by subst hl₀; rfl
  refine wp_seq (wp_resolve (by decide) (by decide) hI L.recs (by rw [f28, f29]; exact s1) fun l₂ r1 s2 d₀ => ?_)
  rw [f28, f29] at d₀
  have f : ∀ j, j ∉ [12, 13, 16, 17, 28, 29] → l₂ j = l j := fun j hj =>
    (r1 j (by simp at hj ⊢; omega)).trans (f₀ j hj)
  have f17 : l₂ 17 = rd m .st (l₁ 12 + 2) := (r1 17 (by decide)).trans f17₀
  have V₂ : Base m₀ G₀ sp l₀ B m G l₂ := V.of V.up fun i hi => f i (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
  refine wp_ite (fun h2 => ?_) fun _ => wp_set ⟨G, V₂.put (by decide), .inl rfl⟩
  have h2 : l₂ 29 = 0 := h2
  rw [h2] at s2 d₀
  generalize hv₀ : l₂ 28 = v₀ at *
  have is₀ : Is m v₀ := s2.1 rfl
  have hq : l 6 ≤ vsp m₀ + room := L.recs.high.1
  refine wp_seq (call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧ Ok (B := B) m' G' (Of m' G' v₀) r) (fun j hj => ?_) ?_)
  · have ea : [&28, &4].map (·.eval m l₂) = [v₀, sp] := by
      evloc [hv₀, V₂.loc 4 (by decide), h4]
    rw [ea]
    exact wp_mono (hw j hj m G v₀ sp hI is₀ trivial hsp) fun m' l' ⟨G', T, o⟩ => ⟨G', T, (o (.inl trivial)).1⟩
  rintro m₁ v ⟨G₁, T₁, o₁⟩
  refine wp_seq (wp_mono (Q' := fun m₂ l₃ => ∃ G₂ v', Step m G B m₂ G₂ sp ∧ l₃ = set l₂ 18 v' ∧
      (v' ≠ 0 → Ok (B := B) m₂ G₂ (Of m₂ G₂ v₀) v')) ?_ ?_)
  · refine wp_when (fun _ => ?_) fun _ => ⟨G₁, v, T₁, rfl, fun _ => o₁⟩
    refine call_of (R := fun m' r => ∃ G', (∀ F, Step m₁ G₁ B m' G' F) ∧ (r ≠ 0 → Ok (B := B) m' G' (Of m' G' v) r))
      (fun j hj => hc j hj m₁ G₁ v T₁.inv o₁.1) ?_
    rintro m₂ r ⟨G₂, T₂, o₂⟩
    refine ⟨G₂, r, T₁.trans (T₂ sp) (Nat.le_refl _), ?_, fun h => o₁.via T₁.inv (T₁.grow.is is₀) (T₂ sp).grow (o₂ h)⟩
    funext y; simp only [set]; split <;> rfl
  rintro m₂ _ ⟨G₂, v', T₂, rfl, o₂⟩
  clear o₁ T₁
  have I₂ := T₂.inv
  have K := T₂.grow
  have M := More.of_step V.up T₂ hq
  have L₂ := L.more M hI.vals
  have x34 : rr m₂ a 2 + rr m₂ (rd m₂ .va v') 2 < 2 ^ 34 := by
    have := r32 (m := m₂) a 2; have := r32 (m := m₂) (rd m₂ .va v') 2; omega
  refine wp_seq (wp_set ?_)
  have a14 : (set l₂ 18 v') 14 = a := (f 14 (by decide)).trans ha
  have e19 : (Soulgem.R.L .rr (rowE &14 ⊞ #2) ⊞ Soulgem.R.L .rr (rowE (Soulgem.R.L .va &18) ⊞ #2) : Exp).eval m₂ (set l₂ 18 v') =
      rr m₂ a 2 + rr m₂ (rd m₂ .va v') 2 := by
    rw [Exp.eval, row_eval (a := a) (by exact a14) (by decide), row_eval (a := rd m₂ .va v') rfl (by decide)]; omega
  rw [e19]
  generalize rr m₂ a 2 + rr m₂ (rd m₂ .va v') 2 = x at *
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  rw [rule_eval (x := x) rfl x34 (by decide), rule_eval (x := x) rfl x34 (by decide)]
  generalize hl₄ : set (set (set (set l₂ 18 v') 19 x) 20 _) 21 _ = l₄
  have g₄ : ∀ j, j ∉ [18, 19, 20, 21] → l₄ j = l₂ j := fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; subst hl₄; simp only [set, hj, ite_false]
  have g₅ : ∀ j < 12, l₄ j = l j := fun j hj => (g₄ j (by simp; omega)).trans (f j (by simp; omega))
  have p18 : l₄ 18 = v' := by subst hl₄; rfl
  have p19 : l₄ 19 = x := by subst hl₄; rfl
  have p20 : l₄ 20 = ru m₂ x 2 := by subst hl₄; rfl
  have p21 : l₄ 21 = ru m₂ x 3 := by subst hl₄; rfl
  have p14 : l₄ 14 = a := (g₄ 14 (by decide)).trans a14
  have V₄ : Base m₀ G₀ sp l₀ B m₂ G₂ l₄ := V.of (V.up.step T₂) fun i hi => g₅ i (by omega)
  refine wp_ite (fun ⟨c1, c2, c3, c4, c5, c6⟩ => ?_) fun _ => wp_seq (wp_set (wp_set ⟨G₂, (V₄.put (by decide)).put (by decide), .inl rfl⟩))
  rw [Cnd.holds, rule_eval₀ (e := &19) (x := x) p19 x34] at c2
  rw [Cnd.holds, rule_eval (e := &19) (x := x) p19 x34 (by decide)] at c3
  have e6 : (Soulgem.R.L .rr (rowE (Soulgem.R.L .va &18) ⊞ #3)).eval m₂ l₄ = rr m₂ (rd m₂ .va v') 3 :=
    row_eval (by rw [Exp.eval, Exp.eval, p18]) (by decide)
  have c6 : (rcntE &18).eval m₂ l₄ = (Soulgem.R.L .rr (rowE (Soulgem.R.L .va &18) ⊞ #3)).eval m₂ l₄ / 2 ^ 1 := c6
  rw [e6] at c6
  evloc [rkindE, rcntE, p14, p18, p20, p21] at c1 c2 c3 c4 c5 c6
  have hv0 : v' ≠ 0 := by rintro rfl; have := I₂.zero; have : kind m₂ 0 = 8 := c1; omega
  obtain ⟨iv, ov⟩ := o₂ hv0
  have h0₂ : rr m₂ a 0 = rr m a 0 := rr_grow K a 0
  rw [← g₅ 6 (by decide), ← g₅ 7 (by decide), ← g₅ 8 (by decide), ← g₅ 9 (by decide)] at L₂
  refine wp_rule (a := a) (v := v') (x := x) (c := c) V₄ L₂.recs L₂.list ?_ ?_ (by rw [g₅ 11 (by decide), h11]) p14 p18 p20 p21
  · rw [g₅ 6 (by decide), g₄ 17 (by decide), f17]; exact n1
  refine ⟨iv, c1, K.ghost.name hn, by rw [h0₂]; exact h0, x34, c2, c3, Nat.not_lt.mp c4, c5, by rw [c3]; exact c6, fun w b hb hg => ?_⟩
  obtain ⟨u, us, d1, d2, d3⟩ := L.tree w b hb hg
  obtain ⟨ls, rfl⟩ := d1.con h8 ht
  obtain ⟨xs, e₀, ys, rfl, d4, d5, d6⟩ := d2.nth N
  obtain ⟨e, d7, d8⟩ := ov w e₀ ((d₀ w e₀ d5).fill.fwd K hI.vals is₀) ((d3.good hg).args e₀ (by simp))
  refine ⟨ls, xs, e₀, e, ys, by rw [h0₂]; exact d4, ?_, ?_, d7, d3.trans (red_mid d8)⟩
  · rw [g₅ 6 (by decide), g₅ 9 (by decide)]; exact d2.more M L.recs hI.vals
  · rw [g₅ 6 (by decide), g₄ 17 (by decide), f17]; exact d6.more M L.recs hI.vals

theorem abbr_holds {a : Nat} (h : l 15 = rd m .ci a) (hc : (walkP.abbr).holds m l) :
    rd m .ck (rd m .ci a) = 4 ∧ rd m .cp (rd m .ci a) ≠ 0 := by
  simpa only [Cnd.holds, Exp.eval, h] using And.intro hc.1 hc.2.1

theorem wp_const [Forms B] (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True)
    (hc : ∀ j < n, NatconSpec B (prog Y) j) (V : Base m₀ G₀ sp l₀ B m G l)
    (L : Live S m G (vsp m₀) (l 6) (l 7) (l 8) (l 9)) (h8 : l 8 ≠ 0) (h11 : l 11 = 0) (h10 : l 10 = rd m .nd (l 7))
    (h : rd m .nd (l 7) / 2 ^ 58 = 50) (h4 : l₀ 4 = sp) (hsp : sp ≤ 2 ^ 31) :
    wp (prog Y) (fun _ => True) n walkP.const (Walks m₀ G₀ sp l₀ S) m l := by
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  have e14 : (idxE &10).eval m l = idxOf (rd m .nd (l 7)) := by evloc [idxE, h10, idxOf]
  rw [e14]
  generalize hl : set (set l 14 _) 15 _ = l₁
  have g : ∀ j, j < 14 → l₁ j = l j := fun j hj => by
    subst hl; simp only [set, show j ≠ 14 ∧ j ≠ 15 by omega, ite_false]
  have g14 : l₁ 14 = idxOf (rd m .nd (l 7)) := by subst hl; rfl
  have g15 : l₁ 15 = rd m .ci (idxOf (rd m .nd (l 7))) := by subst hl; rfl
  have V₁ : Base m₀ G₀ sp l₀ B m G l₁ := V.of V.up fun i hi => g i (by omega)
  refine wp_ite (fun ha => ?_) fun _ => ?_
  · obtain ⟨a1, a2⟩ := abbr_holds g15 ha
    refine wp_seq (wp_set (wp_set ⟨G, (V₁.put (by decide)).put (by decide), .inr ?_⟩))
    have c32 : rd m .cp (rd m .ci (idxOf (rd m .nd (l 7)))) < 2 ^ 32 := rd_lt m .cp _
    evloc [g15, g 6 (by decide), g 9 (by decide), g 11 (by decide)]
    rw [sub_eval (by omega) (by omega)]
    exact ⟨L.unfold V.up.inv h8 h rfl a1 a2, .inl ⟨h11, by decide⟩⟩
  · refine wp_rec hw hc V₁ ?_ ?_ ?_ ?_ h4 hsp ?_
    · rw [g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide)]; exact L
    · rw [g 8 (by decide)]; exact h8
    · rw [g 11 (by decide)]; exact h11
    · rw [g 7 (by decide)]; exact h
    · rw [g 7 (by decide)]; exact g14

theorem wp_step [Forms B] (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True)
    (hc : ∀ j < n, NatconSpec B (prog Y) j) (V : Base m₀ G₀ sp l₀ B m G l)
    (L : Live S m G (vsp m₀) (l 6) (l 7) (l 8) (l 9)) (h8 : l 8 ≠ 0) (h11 : l 11 = 0) (h4 : l₀ 4 = sp) (hsp : sp ≤ 2 ^ 31) :
    wp (prog Y) (fun _ => True) n (10 ≔ Soulgem.R.L .nd &7 ;; walkP.step) (Walks m₀ G₀ sp l₀ S) m l := by
  refine wp_seq (wp_set ?_)
  have V₁ := V.put (x := 10) (v := (Soulgem.R.L .nd &7).eval m l) (by decide)
  have L₁ : Live S m G (vsp m₀) (set l 10 ((Soulgem.R.L .nd &7).eval m l) 6) (set l 10 ((Soulgem.R.L .nd &7).eval m l) 7)
    (set l 10 ((Soulgem.R.L .nd &7).eval m l) 8) (set l 10 ((Soulgem.R.L .nd &7).eval m l) 9) := L
  have h8 : set l 10 ((Soulgem.R.L .nd &7).eval m l) 8 ≠ 0 := h8
  have h11 : set l 10 ((Soulgem.R.L .nd &7).eval m l) 11 = 0 := h11
  have h10 : set l 10 ((Soulgem.R.L .nd &7).eval m l) 10 = rd m .nd (set l 10 ((Soulgem.R.L .nd &7).eval m l) 7) := rfl
  generalize set l 10 ((Soulgem.R.L .nd &7).eval m l) = l₁ at *
  refine wp_ite (fun h => wp_app V₁ L₁ h8 h11 h10 ?_) fun _ => wp_ite (fun h => wp_lam V₁ L₁ h8 h11 h10 ?_) fun _ =>
    wp_ite (fun _ => wp_var V₁ L₁ h11) fun _ => wp_ite (fun h => wp_const hw hc V₁ L₁ h8 h11 h10 ?_ h4 hsp) fun _ =>
      wp_set ⟨G, V₁.put (x := 11) (by decide), .inl rfl⟩
  all_goals rw [← h10]; exact h

end Soulgem.R.Walk
