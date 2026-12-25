module

public import Soulgem.Checker.Evaluate.WalkStepOk

@[expose] public section

namespace Soulgem.R.Walk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {Y : Fn → Stmt} {n : Nat} {m₀ m m' : Mem} {G₀ G G' : Ghost} {sp : Nat}
  {l₀ l l' : Loc} {S : Named B → Tree → Prop} {R q q' t e s : Nat}

structure Tail (S : Named B → Tree → Prop) (m : Mem) (G : Ghost) (R q f k s : Nat) (mid : List Nat) : Prop where
  recs : Recs m G R q
  room : q + k ≤ R + room
  head : Is m f
  cells : StVals m q k
  list : Lnk R q s
  tree : ∀ w a, S w a → w.Good a → ∃ u as ms ys, Fill m G w f u ∧ List.Forall₂ (Fill m G w) (vec m q k) as ∧
    List.Forall₂ (Fill m G w) mid ms ∧ Lst m G R q w s ys ∧ w.Red a (u.apps (as ++ ms ++ ys))

omit [Tabs B] in
theorem fill_fwd {w : Named B} {L : List Nat} (K : Grow m G m' G') (W : Vals m G) (h : ∀ v ∈ L, Is m v) {ts}
    (h' : List.Forall₂ (Fill m G w) L ts) : List.Forall₂ (Fill m' G' w) L ts := by
  induction h' with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.fwd K W (h _ (.head _))) (ih fun v hv => h v (.tail _ hv))

def Ends (m₀ : Mem) (G₀ : Ghost) (sp : Nat) (l₀ : Loc) (S : Named B → Tree → Prop) (m : Mem) (l : Loc) : Prop :=
  ∃ G, Base m₀ G₀ sp l₀ B m G l ∧ (l 11 = 2 ∨ l 11 = 1 ∧ Tail S m G (vsp m₀) (l 10) (l 7) (l 22) (l 9) [])

theorem wp_keep {v : Nat} (V : Base m₀ G₀ sp l₀ B m G l) (h14 : l 14 = v) (hv : Is m v) (h11 : l 11 = 1)
    (T : Tail S m G (vsp m₀) (l 10) (l 7) (l 22) (l 9) [v]) :
    wp (prog Y) (fun _ => True) n walkP.keep (Ends m₀ G₀ sp l₀ S) m l := by
  have hI := V.up.inv
  have hh := T.recs.high
  have hl := T.recs.low.1
  have hr := T.room
  have r14 : Soulgem.R.room = 2 ^ 14 := rfl
  have h5 : l 5 = vsp m₀ := (V.loc 5 (by decide)).trans V.start
  refine wp_seq (wp_need fun hn => ?_)
  evloc [h5] at hn
  have hn : l 10 + l 22 < vsp m₀ + room := by omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show vsp m₀ ≤ l 10 by omega)
  refine wp_seq (wp_store (wp_set ?_))
  evloc [h14]
  rw [Nat.mod_eq_of_lt (show l 10 + l 22 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show l 22 + 1 < 2 ^ 64 by omega)]
  obtain ⟨U, K⟩ := V.up.store (j := j + l 22) (v := v) (by omega)
  rw [← Nat.add_assoc, ← hj] at U K
  have v32 := hI.is_lt hv
  have hc : ∀ i < 2 ^ 32, rd (wr m .st (l 10 + l 22) v) .st i = if i = l 10 + l 22 then v else rd m .st i := by
    intro i hi
    simp only [rd_wr, true_and, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show l 10 + l 22 < 2 ^ 32 by omega),
      show Col.size .st = 2 ^ 32 from rfl, Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega)]
  generalize wr m .st (l 10 + l 22) v = m' at *
  have M : More m G (l 10) m' G (l 10) := ⟨K, fun i hi => by rw [hc i (by omega), ite_eq_right (by omega)], Nat.le_refl _⟩
  have ev : vec m' (l 10) (l 22 + 1) = vec m (l 10) (l 22) ++ [v] := by
    rw [vec_succ, hc _ (by omega), ite_eq_left rfl]
    congr 1
    exact List.map_congr_left fun i hi => by
      have := List.mem_range.mp hi; rw [hc _ (by omega), ite_eq_right (by omega)]
  refine ⟨G, V.of U fun i hi => by simp only [set, show i ≠ 22 by omega, ite_false], .inr ⟨h11, ?_⟩⟩
  simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
  refine ⟨T.recs.more M, by omega, K.is T.head, fun i hi => ?_, T.list, fun w a h1 h2 => ?_⟩
  · rw [hc _ (by omega)]; split
    · exact K.is hv
    · exact K.is (T.cells i (by omega))
  · obtain ⟨u, as, ms, ys, b1, b2, b3, b4, b5⟩ := T.tree w a h1 h2
    refine ⟨u, as ++ ms, [], ys, b1.fwd K hI.vals T.head, ?_, .nil, b4.more M T.recs hI.vals, by simpa using b5⟩
    rw [ev]
    exact forall₂_append (fill_fwd K hI.vals (vec_is T.cells) b2)
      (fill_fwd K hI.vals (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv) b3)

theorem wp_last {a lv p : Nat} {nm : Name} {us : List RawLevel} (hf : ∀ j < n, FireSpec B (prog Y) j)
    (ha : ∀ j < n, ApplySpec B (prog Y) j) (W : Walks m₀ G₀ sp l₀ S m l) (h11 : l 11 ≠ 0)
    (hcon : G₀.con a lv = some (nm, us)) (hlv : lv < 2 ^ 32) (hp : p ≤ vsp m₀) (hsp : sp ≤ 2 ^ 31)
    (hx : ∃ x, Φ.typeOf nm = some x) (l0 : l₀ 0 = a) (l1 : l₀ 1 = lv) (l2 : l₀ 2 = p) (l4 : l₀ 4 = sp)
    {Q : Mem → Loc → Prop}
    (hQ : ∀ m' G' l', Up m₀ G₀ B m' G' sp room → l' 5 = vsp m₀ → (l' 8 ≠ 0 → Ok (B := B) m' G' S (l' 8)) → Q m' l') :
    wp (prog Y) (fun _ => True) n walkP.last Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  refine wp_loop (Ends m₀ G₀ sp l₀ S) ?_ ?_ ?_
  · obtain ⟨G, V, h⟩ := W
    refine ⟨G, (V.put (by decide)).put (by decide), ?_⟩
    evloc
    refine h.imp id fun ⟨L, h⟩ => ?_
    obtain ⟨h1, h2⟩ := h.resolve_left fun h => h11 h.1
    refine ⟨h1, L.recs, by have := L.recs.high.1; omega, L.head.1 h2, fun j hj => absurd hj (Nat.not_lt_zero _), L.list,
      fun w a h3 h4 => ?_⟩
    obtain ⟨u, us, h5, h6, h7⟩ := L.tree w a h3 h4
    rw [h2] at h5
    exact ⟨u, [], [], us, h5.fill, .nil, .nil, h6, h7⟩
  · rintro k hk m l ⟨G, V, h⟩ ⟨c1, c2⟩
    evloc at c1 c2
    have T := (h.resolve_left (by omega)).2
    have hI := V.up.inv
    have a9 : At (vsp m₀) (l 10) (l 9) := T.list.resolve_left (by omega)
    obtain ⟨s1, n1⟩ := T.recs.recs _ a9
    obtain ⟨k0, k1, k2⟩ := a9.cells T.recs
    refine wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_set ?_)))))
    generalize hl : set (set (set l 14 _) 15 _) 9 _ = l₀'
    have g : ∀ j, j ∉ [9, 14, 15] → l₀' j = l j := fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; subst hl; simp only [set, hj, ite_false]
    have g9 : l₀' 9 = rd m .st (l 9 + 2) := by
      subst hl; evloc [stE, k2]
    have g14 : l₀' 14 = rd m .st (l 9) := by
      subst hl; evloc [stE, k0]
    have g15 : l₀' 15 = rd m .st (l 9 + 1) := by
      subst hl; evloc [stE, k1]
    rw [← g14, ← g15] at s1
    refine wp_seq (wp_resolve (by decide) (by decide) hI T.recs s1 fun l₁ r1 s1 d₀ => ?_)
    rw [g14, g15] at d₀
    replace g : ∀ j, j ∉ [9, 12, 13, 14, 15] → l₁ j = l j := fun j hj =>
      (r1 j (by simp at hj ⊢; omega)).trans (g j (by simp at hj ⊢; omega))
    replace g9 : l₁ 9 = rd m .st (l 9 + 2) := (r1 9 (by decide)).trans g9
    have V₁ : Base m₀ G₀ sp l₀ B m G l₁ := V.of V.up fun i hi => g i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
    have tr : ∀ w b, S w b → w.Good b → ∃ u as x ys, Fill m G w (l 7) u ∧ List.Forall₂ (Fill m G w) (vec m (l 10) (l 22)) as ∧
        Den m G (vsp m₀) (l 10) w (l₁ 14) (l₁ 15) x ∧ Lst m G (vsp m₀) (l 10) w (l₁ 9) ys ∧
        w.Red b (u.apps (as ++ [x] ++ ys)) := fun w b h1 h2 => by
      obtain ⟨u, as, ms, ys, b1, b2, b3, b4, b5⟩ := T.tree w b h1 h2
      cases b3
      obtain ⟨x, ys, rfl, b6, b7⟩ := b4.cut (by omega)
      rw [← g9] at b7
      exact ⟨u, as, x, ys, b1, b2, d₀ w x b6, b7, by simpa using b5⟩
    rw [← g9] at n1
    have e11 : l₁ 11 = 1 := (g 11 (by decide)).trans c2
    refine wp_ite (fun h0 => ?_) fun h0 => wp_ite (fun hm => ?_) fun _ => wp_set ⟨G, V₁.put (by decide), .inl rfl⟩
    · have h0 : l₁ 15 = 0 := h0
      refine wp_keep V₁ rfl (s1.1 h0) e11 ?_
      rw [g 10 (by decide), g 7 (by decide), g 22 (by decide)]
      refine ⟨T.recs, T.room, T.head, T.cells, n1, fun w b h1 h2 => ?_⟩
      obtain ⟨u, as, x, ys, b1, b2, b3, b4, b5⟩ := tr w b h1 h2
      rw [h0] at b3
      exact ⟨u, as, [x], ys, b1, b2, .cons b3.fill .nil, b4, b5⟩
    · have h0 : l₁ 15 ≠ 0 := h0
      have hm : rd m .mk (l₁ 14) = 0 := hm
      obtain ⟨-, tt, ht⟩ := s1.2 h0
      have O := hI.terms _ _ ht
      have nr : ∀ i, ¬ tt.reads i := fun i hi => by
        have := ((O.mask (by rw [hm]; exact Nat.zero_testBit _)) i).mp hi
        rw [hm, Nat.zero_testBit] at this; exact absurd this.2 (by decide)
      have pl := O.plain (by rw [hm]; decide)
      obtain ⟨y, hy⟩ := hx
      have hcon' := V.up.grow.ghost.con hcon
      refine wp_seq (call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧
        Ok (B := B) m' G' (Ap m' G' (fun _ => Inst G Φ nm (l₁ 14) us) (vec m p 0)) r) (fun j hj => ?_) ?_)
      · have ea : [&0, &1, &14, &2, (#0 : Exp), &4].map (·.eval m l₁) = [a, lv, l₁ 14, p, 0, sp] := by
          evloc [V₁.loc 0 (by decide), V₁.loc 1 (by decide), V₁.loc 2 (by decide), V₁.loc 4 (by decide), l0, l1, l2,
            l4]
        rw [ea]
        exact hf j (by omega) m G a lv (l₁ 14) p 0 sp nm us hI hcon' hlv ⟨y, tt, hy, ht, nr⟩ (by rw [V.up.vsp]; omega)
          fun j hj => absurd hj (Nat.not_lt_zero _)
      rintro m₂ v ⟨G₂, T₂, iv, ov⟩
      have K := T₂.grow
      have hq := T.recs.high.1
      have hr := T.room
      have M := More.of_step V.up T₂ hq
      have hvsp : vsp m = vsp m₀ + room := V.up.vsp
      have g₂ : ∀ j, j ≠ 14 → (set l₁ 14 v) j = l₁ j := fun j hj => by simp only [set, hj, ite_false]
      refine wp_keep (v := v) (V₁.of (V.up.step T₂) fun i hi => g₂ i (by omega)) rfl iv ((g₂ 11 (by decide)).trans e11) ?_
      rw [g₂ 10 (by decide), g₂ 7 (by decide), g₂ 22 (by decide), g₂ 9 (by decide), g 10 (by decide), g 7 (by decide), g 22 (by decide)]
      refine ⟨T.recs.more M, hr, K.is T.head, T.cells.step T₂ (by omega), n1, fun w b h1 h2 => ?_⟩
      obtain ⟨u, as, x, ys, b1, b2, b3, b4, b5⟩ := tr w b h1 h2
      obtain rfl := b3.plain h0 ht nr pl
      obtain ⟨x', c1, c2⟩ := ov w x ⟨x, [], by have := Inst.intro (G := G) (us := us) (A := y.2) hy ht; rwa [pl] at this, .nil, rfl⟩
        ((b5.good h2).args x (by simp))
      refine ⟨u, as, [x'], ys, b1.fwd K hI.vals T.head, ?_, .cons c1 .nil, b4.more M T.recs hI.vals, b5.trans ?_⟩
      · rw [vec_step T₂ (by omega)]; exact fill_fwd K hI.vals (vec_is T.cells) b2
      · have := red_mid (f := u) (xs := as) (ys := ys) c2; simpa using this
  · rintro m l ⟨G, V, h⟩ hc
    have e5 : ∀ {x} {v : Nat}, x ≠ 5 → (set l x v) 5 = vsp m₀ := fun {x v} hx => by
      rw [set, ite_eq_right (Ne.symm hx)]; exact (V.loc 5 (by decide)).trans V.start
    refine wp_ite (fun h1 => ?_) fun _ => wp_set (hQ m G _ V.up (e5 (by decide)) fun h => absurd rfl h)
    have h1 : l 11 = 1 := h1
    have T := (h.resolve_left (by omega)).2
    have hI := V.up.inv
    have e9 : l 9 = 1 := T.list.resolve_right fun h => hc ⟨by have := h.1; evloc; omega, h1⟩
    have hr := T.room
    have hvsp : vsp m = vsp m₀ + room := V.up.vsp
    refine call_of (R := fun m' r => ∃ G', Step m G B m' G' sp ∧
      Ok (B := B) m' G' (Ap m' G' (Of m G (l 7)) (vec m (l 10) (l 22))) r) (fun j hj => ?_) ?_
    · have ea : [&7, &10, &22, &4].map (·.eval m l) = [l 7, l 10, l 22, sp] := by
        evloc [V.loc 4 (by decide), l4]
      rw [ea]
      exact ha j hj m G (l 7) (l 10) (l 22) sp _ hI ⟨T.head, fun w s h _ => ⟨s, h, .refl _⟩⟩ (by omega) T.cells hsp
    rintro m₂ r ⟨G₂, T₂, o⟩
    refine hQ m₂ G₂ _ (V.up.step T₂) (e5 (by decide)) fun _ => ?_
    show Ok m₂ G₂ S r
    refine o.red fun w b h1 h2 => ?_
    obtain ⟨u, as, ms, ys, b1, b2, b3, b4, b5⟩ := T.tree w b h1 h2
    cases b3
    rw [e9] at b4
    have : ys = [] := by
      cases b4 with
      | nil => rfl
      | cons h => have := h.1; omega
    subst this
    refine ⟨u.apps as, ⟨u, as, b1, ?_, rfl⟩, by simpa using b5⟩
    exact (fill_fwd T₂.grow hI.vals (vec_is T.cells) b2).imp fun _ _ h => ⟨h.closed, .inr h⟩

theorem walk_ok [Forms B] (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True)
    (hc : ∀ j < n, NatconSpec B (prog Y) j) (hf : ∀ j < n, FireSpec B (prog Y) j) (ha : ∀ j < n, ApplySpec B (prog Y) j)
    (hY : prog Y .walk = walkP) : StepSpec B (prog Y) n .walk := by
  intro m G a lv p c sp nm us hI hcon hlv hp hcells hsp
  unfold Runs; rw [hY]
  have r14 : room = 2 ^ 14 := rfl
  have hv := hI.vsp
  have no : ∀ {m' : Mem} {G' : Ghost} {l : Loc}, Step m G B m' G' sp → l 0 = 0 → ∃ G', Step m G B m' G' sp ∧
      (l 0 ≠ 0 → Ok (B := B) m' G' (Ap m' G' (Con B nm us) (vec m p c)) (l 0)) := fun T h => ⟨_, T, fun h' => absurd h h'⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))
  generalize hl₀ : set (set (set (args [a, lv, p, c, sp]) 14 _) 15 _) 5 _ = l₀
  have z0 : l₀ 0 = a := by subst hl₀; rfl
  have z1 : l₀ 1 = lv := by subst hl₀; rfl
  have z2 : l₀ 2 = p := by subst hl₀; rfl
  have z3 : l₀ 3 = c := by subst hl₀; rfl
  have z4 : l₀ 4 = sp := by subst hl₀; rfl
  have z5 : l₀ 5 = vsp m := by subst hl₀; rfl
  have z15 : l₀ 15 = rd m .ci a := by subst hl₀; rfl
  clear hl₀
  refine wp_ite (fun ⟨h1, h2, _⟩ => ?_) fun _ => wp_set (no (.refl hI _) rfl)
  obtain ⟨a1, a2⟩ := abbr_holds z15 h1
  evloc [z5] at h2
  have h2 : vsp m + room < 2 ^ 31 := by omega
  obtain ⟨d1, d2⟩ := (Forms.get hI.tabs).defs a nm (hI.con _ _ _ _ hcon) a1 a2
  have U := up_start (F := sp) hI h2
  have K₀ := U.grow
  have e5 : (&5 ⊞ #room : Exp).eval m l₀ = vsp m + room := by evloc [z5]; omega
  refine wp_seq (wp_store ?_)
  rw [e5, show (#3 : Exp).eval m l₀ = 3 from rfl]
  generalize wr m .gl 3 (vsp m + room) = m₁ at *
  let S : Named B → Tree → Prop := Ap m G (Con B nm us) (vec m p c)
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))))
  have e6 : (&5 ⊞ #2 : Exp).eval m₁ l₀ = vsp m + 2 := by evloc [z5]; omega
  rw [e6]
  generalize hl₁ : set (set (set (set (set l₀ 6 _) 9 _) 11 _) 8 _) 10 _ = l₁
  have y6 : l₁ 6 = vsp m + 2 := by subst hl₁; rfl
  have y9 : l₁ 9 = 1 := by subst hl₁; rfl
  have y11 : l₁ 11 = 0 := by subst hl₁; rfl
  have y8 : l₁ 8 = 0 := by subst hl₁; rfl
  have y10 : l₁ 10 = c := by subst hl₁; exact z3
  have y : ∀ i < 6, l₁ i = l₀ i := fun i hi => by
    subst hl₁; simp only [set, show i ≠ 6 ∧ i ≠ 9 ∧ i ≠ 11 ∧ i ≠ 8 ∧ i ≠ 10 by omega, ite_false]
  have y15 : l₁ 15 = rd m .ci a := by subst hl₁; exact z15
  clear hl₁
  refine wp_mono (Q' := fun m' l' => Base m G sp l₀ B m' G l' ∧ Recs m' G (vsp m) (l' 6) ∧ Lnk (vsp m) (l' 6) (l' 9) ∧
    l' 11 = 0 ∧ l' 15 = rd m .ci a ∧ ∀ (w : Named B) ts, List.Forall₂ (Arg m G w) (vec m p c) ts →
      Lst m' G (vsp m) (l' 6) w (l' 9) ts) ?_ ?_
  · refine wp_loop (fun m' l' => Base m G sp l₀ B m' G l' ∧ Recs m' G (vsp m) (l' 6) ∧ Lnk (vsp m) (l' 6) (l' 9) ∧
      l' 11 = 0 ∧ l' 8 = 0 ∧ l' 15 = rd m .ci a ∧ l' 10 ≤ c ∧ ∀ (w : Named B) ts, List.Forall₂ (Arg m G w) (vec m p c) ts →
        Lst m' G (vsp m) (l' 6) w (l' 9) (ts.drop (l' 10))) ?_ ?_ ?_
    · refine ⟨⟨U, y, z5⟩, ⟨by rw [y6]; omega, by rw [y6]; omega, fun r hr => ?_⟩, .inl y9, y11, y8, y15, by omega, fun w ts h => ?_⟩
      · have := hr.1; have := hr.2.1; omega
      · rw [y9, y10, List.drop_eq_nil_of_le (by rw [← h.length_eq, length_vec])]; exact .nil
    · rintro k - m₂ l₂ ⟨V, H, n9, x11, x8, x15, x10, st⟩ h0
      evloc at h0
      refine wp_seq (wp_set (wp_seq (wp_set ?_)))
      have q10 : (&10 ⊟ #1 : Exp).eval m₂ l₂ = l₂ 10 - 1 := by evloc; omega
      rw [q10]
      have q7 : (Soulgem.R.L .st (&2 ⊞ &10)).eval m₂ (set l₂ 10 (l₂ 10 - 1)) = rd m .st (p + (l₂ 10 - 1)) := by
        evloc [V.loc 2 (by decide), z2]
        rw [Nat.mod_eq_of_lt (by omega)]; exact V.up.st _ (by omega)
      rw [q7]
      generalize hj : l₂ 10 - 1 = j
      have cj := hcells j (by omega)
      have V₃ := (V.put (x := 10) (v := j) (by decide)).put (x := 7) (v := rd m .st (p + j)) (by decide)
      have su : Sus m₂ G (vsp m) (l₂ 6) (rd m .st (p + j)) 0 := ⟨fun _ => V.up.grow.is cj, fun h => absurd rfl h⟩
      refine wp_recd V₃ H (by decide) (by simp only [set, Nat.reduceEqDiff, ite_true, ite_false, x8]; exact su) n9
        fun m₃ U₃ M H₃ A b0 b1 b2 => ?_
      simp only [set, Nat.reduceEqDiff, ite_true, ite_false] at M H₃ A b0 b1 b2
      refine ⟨V₃.of U₃ fun i hi => by simp only [set, show i ≠ 6 ∧ i ≠ 9 by omega, ite_false], ?_⟩
      simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
      refine ⟨H₃, .inr A, x11, x8, x15, by omega, fun w ts h => ?_⟩
      have lt := h.length_eq; rw [length_vec] at lt
      have aj := (List.forall₂_iff_get.mp h).2 j (by rw [length_vec]; omega) (by omega)
      simp only [List.get_eq_getElem, vec_get] at aj
      rw [List.drop_eq_getElem_cons (by omega)]
      refine .cons A ?_ ?_
      · rw [b0, b1, x8]
        exact (Den.val ((aj.2.resolve_left (Nat.pos_iff_ne_zero.mp cj.1)).fwd V.up.grow hI.vals cj)).more M H V.up.inv.vals su
      · rw [b2, show j + 1 = l₂ 10 by omega]; exact (st w ts h).more M H V.up.inv.vals
    · rintro m₂ l₂ ⟨V, H, n9, x11, -, x15, -, st⟩ h0
      evloc [Classical.not_not] at h0
      exact ⟨V, H, n9, x11, x15, fun w ts h => by have := st w ts h; rwa [h0] at this⟩
  rintro m₂ l₂ ⟨V, H, n9, x11, x15, st⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  have c32 : rd m .cp (rd m .ci a) < 2 ^ 32 := rd_lt m .cp _
  have K₂ := V.up.grow
  have e7 : (Soulgem.R.L .cp &15 ⊟ #1 : Exp).eval m₂ l₂ = rd m .cp (rd m .ci a) - 1 := by
    evloc [x15, K₂.fixed .cp (by decide)]; omega
  rw [e7]
  obtain ⟨x, tt, f1, f2, f3⟩ := id d1
  have W : Walks m G sp l₀ S m₂ (set (set l₂ 7 (rd m .cp (rd m .ci a) - 1)) 8 1) := by
    refine ⟨G, (V.put (by decide)).put (by decide), .inr ?_⟩
    simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
    refine ⟨⟨H, ⟨fun h => absurd h (by decide), fun _ => ⟨.inl rfl, tt, f2⟩⟩, n9, ?_⟩, .inl ⟨x11, by decide⟩⟩
    rintro w _ ⟨_, ts, rfl, h, rfl⟩ hg
    have i : Inst G Φ nm (rd m .cp (rd m .ci a) - 1) us (tt.instL x.1 us) := .intro (A := x.2) f1 f2
    exact ⟨_, ts, inst_den i d1, st w ts h, red_head (d2 us _ i w.toWorld hg.head) ts⟩
  rw [show (#1 : Exp).eval m₂ (set l₂ 7 (rd m .cp (rd m .ci a) - 1)) = 1 from rfl]
  refine wp_mono (Q' := fun m' l' => Walks m G sp l₀ S m' l' ∧ l' 11 ≠ 0) ?_ ?_
  · refine wp_loop (Walks m G sp l₀ S) W ?_ fun _ _ h h' => ⟨h, h'⟩
    rintro k hk m₃ l₃ ⟨G₃, V₃, h₃⟩ h0
    have h0 : l₃ 11 = 0 := h0
    refine wp_ite (fun _ => wp_set ⟨G₃, V₃.put (by decide), .inl rfl⟩) fun _ => ?_
    obtain ⟨L, h⟩ := h₃.resolve_left (by omega)
    exact wp_step (fun j hj => hw j (by omega)) (fun j hj => hc j (by omega)) V₃ L
      (h.resolve_right fun h => absurd (h0.symm.trans h.1) (by decide)).2 h0 z4 hsp
  rintro m₃ l₃ ⟨W₃, h₃⟩
  refine wp_seq (wp_mono (Q' := fun m' l' => Walks m G sp l₀ S m' l' ∧ l' 11 ≠ 0) (wp_when (fun ⟨h2, _⟩ => ?_) fun _ => ⟨W₃, h₃⟩) ?_)
  · obtain ⟨G₃, V₃, -⟩ := W₃
    refine wp_store ⟨⟨G₃, ⟨?_, V₃.loc, V₃.start⟩, .inl h2⟩, h₃⟩
    have b : (triedE &0).eval m₃ l₃ = 2 ^ 31 + 2 ^ 12 + l₃ 0 % 2 ^ 12 := by
      show (2 ^ 31 + 2 ^ 12 + l₃ 0 % 2 ^ 12) % 2 ^ 64 = _
      omega
    have := (V₃.up.store (j := 2 ^ 31 + 2 ^ 12 + l₃ 0 % 2 ^ 12 - vsp m) (v := (&0 : Exp).eval m₃ l₃) (by omega)).1
    rwa [show vsp m + (2 ^ 31 + 2 ^ 12 + l₃ 0 % 2 ^ 12 - vsp m) = (triedE &0).eval m₃ l₃ by rw [b]; omega] at this
  clear W₃ h₃
  rintro m₃ l₃ ⟨W₃, h₃⟩
  refine wp_seq (wp_last hf ha W₃ h₃ hcon hlv (by omega) hsp ⟨x, f1⟩ z0 z1 z2 z4 fun m₄ G₄ l₄ U₄ v5 o => ?_)
  refine wp_seq (wp_store (wp_set ?_))
  obtain ⟨T, K₅⟩ := U₄.end hI
  have e : (&5 : Exp).eval m₄ l₄ = vsp m := v5
  rw [e, show (#3 : Exp).eval m₄ l₄ = 3 from rfl]
  refine ⟨G₄, T, fun h => ?_⟩
  refine (o h).fwd K₅ U₄.inv.vals fun w s hs => ?_
  exact hs.back T.grow hI.vals (fun a ha => .inr (vec_is hcells a ha)) fun _ h => h

end Soulgem.R.Walk
