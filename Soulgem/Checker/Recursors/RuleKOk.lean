module

public import Soulgem.Checker.Recursors.IotaOk
public import Soulgem.Checker.Equality.Grow

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {Y : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}

theorem plug_ok (hi : ∀ j < n, InstSpec B (prog Y) j) (hs : ∀ j < n, ScopeSpec B (prog Y) j)
    (he : ∀ j < n, EvalSpec B (prog Y) j .eval) (hY : prog Y .plug = plugP) : PlugSpec B (prog Y) n := by
  intro m G t tt I p c sp hI ht hin hI32 hr hp hcells hsp
  have hv := hI.vsp
  unfold Runs; rw [hY]
  refine wp_seq (wp_need fun ⟨h1, h2⟩ => wp_seq ?_)
  locals
  refine call_of (R := fun m' r => ∃ G' E, (∀ F, Step m G B m' G' F) ∧ G'.hist r = some (E, I))
    (fun k hk => hi k hk m G I hI hin) ?_
  rintro m₁ s ⟨G₁, E, S₁, hs₁⟩
  have I₁ := (S₁ 0).inv
  have s32 : s < 2 ^ 32 := by have := (I₁.hist _ _ hs₁).2.1; have := I₁.ser; omega
  refine wp_seq (wp_store (wp_seq (wp_set ?_)))
  simp only [cell]
  locals
  obtain ⟨e1, e2, -, e4⟩ := cell_eval s32 (show 0 < 2 ^ 32 by decide)
  rw [e1]
  have S₂ := cx_step I₁ (F := sp) (i := sp) (v := s * 2 ^ 32 + 0) (Nat.le_refl _) (by omega)
  have S₀ := (S₁ sp).trans S₂ (Nat.le_refl _)
  have ec : rd (wr m₁ .cx sp (s * 2 ^ 32 + 0)) .cx sp = s * 2 ^ 32 + 0 := by rw [rd_wr_same]; exact Nat.mod_eq_of_lt e4
  generalize wr m₁ .cx sp (s * 2 ^ 32 + 0) = m₂ at *
  have es : (sp + 1) % 2 ^ 64 = sp + 1 := by omega
  have F₀ : Frame m₂ G₁ (sp + 1) (fun i => tt.reads (i + c)) E I :=
    ⟨Nat.succ_pos _, fun i h => absurd (hr _ h) (by omega), E, by rw [Nat.add_sub_cancel, ec, e2]; exact hs₁, fun _ _ => rfl⟩
  have ht₂ : G₁.term t = some tt := by rw [(S₁ 0).grow.ghost.term]; exact ht
  rw [es]
  generalize hl : set (set (args [t, I, p, c, sp]) 5 s) 6 (sp + 1) = l₀
  have g0 : l₀ 0 = t := by rw [← hl]; rfl
  have g1 : l₀ 1 = I := by rw [← hl]; rfl
  have g2 : l₀ 2 = p := by rw [← hl]; rfl
  have g3 : l₀ 3 = c := by rw [← hl]; rfl
  have g6 : l₀ 6 = sp + 1 := by rw [← hl]; rfl
  clear hl
  refine wp_seq (wp_binds (I := I) (E := E) hs (by decide) S₀.inv (fun j i => tt.reads (i + (c - j)))
    ?_ (by rw [g6, g3]; omega) (by rw [g2, g3, S₀.vsp]; omega) ?_ ?_ ?_)
  · rw [g6]; exact F₀
  · rw [g3, g2]; intro j hj _; exact Is.step S₀ (by omega) (hcells j hj)
  · rw [g3]; intro j hj i hi
    rwa [show i + 1 + (c - (j + 1)) = i + (c - j) by omega] at hi
  · intro m₃ G₃ l₃ S₃ fr₃ e6 u _
    simp only [g3, g2, g6, Nat.sub_self, Nat.add_zero] at S₃ fr₃ e6 u
    rw [vec_step S₀ hp] at fr₃
    refine call_of (R := fun m' r => ∃ G', Step m₃ G₃ B m' G' (sp + 1 + c) ∧ Kept m₃ m' (sp + 1 + c) (sp + 1 + c) ∧
      Ok (B := B) m' G' (Cl m' G' tt (pushes (vec m p c) E) I) r) (fun j hj => ?_) fun m₄ r ⟨G₄, S₄, _, h⟩ => ?_
    · simp only [List.map_cons, List.map_nil, Exp.eval, e6, u 0 (by decide), u 1 (by decide), g0, g1]
      exact he j hj m₃ G₃ _ tt _ _ _ _ S₃.inv (by rw [S₃.grow.ghost.term]; exact ht₂) fr₃ (Nat.le_refl _) (by omega) hI32
    · refine ⟨G₄, (S₀.trans S₃ (Nat.le_succ _)).trans S₄ (by omega), h.mono fun w s hs => hs.congr fun i hi => ?_⟩
      have : ∀ {E E' : Nat → Nat} (as : List Nat) i, i < as.length → pushes as E i = pushes as E' i := fun {E E'} as => by
        induction as using List.reverseRecOn with
        | nil => exact fun i h => absurd h (Nat.not_lt_zero _)
        | append_singleton as a ih =>
          intro i hi
          simp only [pushes, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
          cases i with
          | zero => rfl
          | succ i => exact ih i (by simpa using hi)
      exact this _ i (by rw [length_vec]; exact hr i hi)

omit [Tabs B] in
theorem Fill.above {W : Named B} {w' : World B} {v : Nat} {t : Tree} (V : Vals m G) (iv : Is m v)
    (l : World.Above t W.toWorld w') (h : Fill m G W v t) : Fill m G (W.above w') v t := by
  induction l with
  | refl => exact h
  | push hA hk _ ih => exact Fill.lift (W := W.above _) V hA hk ih iv
  | up _ ih => exact ih.up

theorem cl_under {w : Named B} {D : Tree} {ps : List Name} {us : List RawLevel} {I : Nat} {vs : List Nat} {ts : List Tree}
    (hin : G.inst I = some (ps, us)) (h : List.Forall₂ (Fill m G w) vs ts) (hr : ∀ i, D.reads i → i < vs.length)
    (h0 : ∀ v ∈ vs, v ≠ 0) : Cl m G D (pushes vs fun _ => 0) I w (under D ps us ts) := by
  have h' : List.Forall₂ (Arg m G w) vs ts := h.imp fun _ _ h => ⟨h.closed, .inr h⟩
  refine ⟨ps, us, pushT ts fun _ => .sort .zero, hin, closed_pushT (fun u hu => ?_) fun _ _ h => h, ?_, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ((List.forall₂_iff_get.mp h).2 i (by have := h.length_eq; omega) hi).closed
  · exact fill_pushes h' (M := D.reads) (fun i hi => absurd (hr _ hi) (by omega)) fun j hj _ => h0 _ (List.getElem_mem hj)

theorem near_ok (hn : ∀ j < n, NearSpec B (prog Y) j) (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True)
    (hs : ∀ j < n, RedSameSpec B (prog Y) j) (hY : prog Y .near = nearP) : NearSpec B (prog Y) n := by
  intro m G x y d sp hI hx hy hsp
  unfold Runs; rw [hY]
  refine wp_seq (call_of (R := fun m' r => m' = m ∧ (r ≠ 0 → Is m x ∧ Is m y ∧ EqV m G B x y)) (fun j hj => hs j hj m G x y hI) ?_)
  rintro m₀ r ⟨rfl, hr⟩
  refine wp_seq (wp_mono (Q' := fun m' l => ∃ G', Step m₀ G B m' G' sp ∧ (l 4 ≠ 0 → EqV m' G' B x y))
    (wp_when (fun _ => ?_) fun _ => ⟨G, .refl hI _, fun h => (hr h).2.2⟩) fun _ _ ⟨G', S, h⟩ => wp_set ⟨G', S, h⟩)
  have form : ∀ {m G z}, Inv m G B → Is m z → ∀ j < n, Runs (prog Y) j .whnf [z, sp] m fun m' u => ∃ G', Step m G B m' G' sp ∧
      Is m' u ∧ RedV m' G' B z u := fun hI hz j hj => wp_mono (hw j hj _ _ _ sp hI hz trivial hsp) fun _ _ ⟨G', S, o⟩ =>
    ⟨G', S, (o (.inl trivial)).1.1, fun k => (o (.inl trivial)).2 ((S.grow.kind hz).symm.trans k), (o (.inl trivial)).1.2⟩
  refine wp_seq (call_of (form hI hx) ?_)
  rintro m₁ u ⟨G₁, S₁, iu, ru⟩
  refine wp_seq (call_of (form S₁.inv (S₁.grow.is hy)) ?_)
  rintro m₂ v ⟨G₂, S₂, iv, rv⟩
  have S := S₁.trans S₂ (Nat.le_refl _)
  replace ru := ru.fwd S₂.grow S₁.inv.vals (S₁.grow.is hx) iu
  replace iu := S₂.grow.is iu
  have ix := S.grow.is hx
  have iy := S.grow.is hy
  refine wp_seq (call_of (R := fun m' r => m' = m₂ ∧ (r ≠ 0 → Is m₂ u ∧ Is m₂ v ∧ EqV m₂ G₂ B u v)) (fun j hj => hs j hj m₂ G₂ u v S₂.inv) ?_)
  rintro m₃ r₂ ⟨rfl, hr₂⟩
  have V := S₂.inv.vals
  have up : ∀ {m' G'}, Step m₃ G₂ B m' G' sp → EqV m₃ G₂ B u v → EqV m' G' B x y := fun S' h =>
    ((h.red ru).symm.red rv).symm.fwd S'.grow V ix iy
  refine wp_when (fun ⟨_, h1, h2, h3, h4⟩ => ?_) fun _ => ⟨G₂, S, fun h => up (.refl S₂.inv _) (hr₂ h).2.2⟩
  have h1 : kind m₃ u = 8 := h1
  have h2 : rd m₃ .vh u / 2 ^ 16 = rd m₃ .vh v / 2 ^ 16 := h2
  have h3 : rd m₃ .va u = rd m₃ .va v := h3
  have h4 : rd m₃ .vb u = rd m₃ .vb v := h4
  have hk : kind m₃ v = kind m₃ u := by unfold kind; omega
  have hc : cnt m₃ v = cnt m₃ u := by unfold cnt; rw [h2]
  have c10 : cnt m₃ u < 4096 := Nat.mod_lt _ (by decide)
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))))))
  refine wp_loop (fun m' l => ∃ G', Step m₃ G₂ B m' G' sp ∧ l 3 = sp ∧ l 5 ≤ cnt m₃ u ∧ l 6 = cnt m₃ u ∧ l 9 = rd m₃ .vc u ∧
    l 10 = rd m₃ .vc v ∧ (l 4 ≠ 0 → ∀ j < l 5, EqV m₃ G₂ B (arg m₃ u j) (arg m₃ v j))) ?_ ?_ ?_
  · exact ⟨G₂, .refl S₂.inv _, rfl, Nat.zero_le _, rfl, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro k hk' m' l ⟨G', S', l3, l5, l6, l9, l10, lh⟩ ⟨c1, c2⟩
    have hj : l 5 < cnt m₃ u := by have c2 : l 5 < l 6 := c2; omega
    have hj' : l 5 < cnt m₃ v := by omega
    have ia := ((V u iu).args _ hj).1
    have ib := ((V v iv).args _ hj').1
    have K := S'.grow
    have vu : rd m' .vc u < 2 ^ 32 := rd_lt m' .vc u
    have vv : rd m' .vc v < 2 ^ 32 := rd_lt m' .vc v
    refine wp_seq (arg_eval (v := u) (l6.trans (K.cnt iu).symm) (l9.trans (K.vc iu).symm) (by omega) (wp_seq (arg_eval (v := v)
      (l6.trans (hc.symm.trans (K.cnt iv).symm)) (l10.trans (K.vc iv).symm) ?_ (wp_seq (call_of (R := fun m'' r => ∃ G'', Step m' G' B m'' G'' sp ∧
        (r ≠ 0 → EqV m'' G'' B (arg m₃ u (l 5)) (arg m₃ v (l 5)))) (fun j h => ?_) ?_)))))
    · show rd m' .vc v + l 5 < 2 ^ 64; omega
    · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, l3, K.argOf iu (V u iu) hj, K.argOf iv (V v iv) hj']
      exact hn j (by omega) m' G' _ _ _ sp S'.inv (K.is ia) (K.is ib) hsp
    rintro m'' r ⟨G'', S'', h⟩
    have e : (l 5 + 1) % 2 ^ 64 = l 5 + 1 := by omega
    refine wp_set ⟨G'', S'.trans S'' (Nat.le_refl _), l3, ?_, l6, l9, l10, fun h0 j hj => ?_⟩
    · show (l 5 + 1) % 2 ^ 64 ≤ _; omega
    · have hj : j < (l 5 + 1) % 2 ^ 64 := hj
      by_cases e' : j = l 5
      · subst e'; exact (h h0).back (K.trans S''.grow) V ia ib
      · exact lh (fun h => c1 h) j (by omega)
  · rintro m' l ⟨G', S', -, l5, l6, -, -, lh⟩ h
    refine ⟨G', S.trans S' (Nat.le_refl _), fun h0 => up S' (.cong V iu iv hk hc (.inl ⟨.inl (by omega), h3.symm, h4.symm⟩) ?_)⟩
    rw [ite_eq_right (by omega)]
    exact fun j hj => lh h0 j (Decidable.byContradiction fun c => h ⟨h0, show l 5 < l 6 by omega⟩)

theorem krule_ok [Forms B] (hc : ∀ j < n, RedContySpec B (prog Y) j) (hp' : ∀ j < n, PlugSpec B (prog Y) j)
    (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True) (hs : ∀ j < n, NearSpec B (prog Y) j)
    (hY : prog Y .krule = kruleP) : KruleSpec B (prog Y) n := by
  intro m G a l p x sp nm us hI hcon hl hq hp hcells hk hx hsp
  have hv := hI.vsp
  subst hx
  have r32 : ∀ {m : Mem} a i, rr m a i < 2 ^ 32 := fun a i => rd_lt _ .rr _
  have u32 : ∀ {m : Mem} a i, ru m a i < 2 ^ 32 := fun a i => rd_lt _ .ru _
  have x32 := r32 (m := m) a 2
  have q32 := r32 (m := m) a 0
  unfold Runs; rw [hY]
  refine wp_ite (fun ⟨h0, h31⟩ => ?_) fun _ => wp_set ⟨G, .refl hI _, fun h => absurd rfl h⟩
  have h0 : ru m (rr m a 2) 0 = a := by
    have h : rd m .ru (rr m a 2 * 2 ^ 2 % 2 ^ 64) = a := h0
    rwa [show rr m a 2 * 2 ^ 2 % 2 ^ 64 = rr m a 2 * 4 + 0 by omega] at h
  have h31 : a < 2 ^ 31 := h31
  obtain ⟨ps, A, D, k, kps, kA, S, UT, e1, e2, e3, e4, e5, eS, e6, rU, facts⟩ := (Forms.get hI.tabs).ks a nm (hI.con _ _ _ _ hcon) hq hk h0
  have hcells' : StVals m p (rr m a 0 - 1) := fun j hj => hcells j (by omega)
  refine wp_seq (call_of (fun j hj => hc j hj m G a l nm us hI hcon h31 hl) ?_)
  rintro m₁ I ⟨G₁, ps', A', S₁, h32, hin, -, hty, -, -⟩
  cases e1.symm.trans hty
  have K₁ := (S₁ 0).grow
  refine wp_seq (call_of (R := fun m' r => ∃ G', Step m₁ G₁ B m' G' sp ∧ Ok (B := B) m' G' (Cl m' G' D
    (pushes (vec m p (rr m a 0 - 1)) fun _ => 0) I) r) (fun j hj => ?_) ?_)
  · have e : (rr m a 0 + 2 ^ 64 - 1) % 2 ^ 64 = rr m a 0 - 1 := by omega
    simp only [List.map_cons, List.map_nil, Exp.eval, set, args, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceEqDiff,
      ite_true, ite_false, e]
    have := hp' j hj m₁ G₁ _ D I p (rr m a 0 - 1) sp (S₁ 0).inv (by rw [K₁.ghost.term]; exact e2) (by rw [hin]; rfl) h32 e3
      (by rw [(S₁ 0).vsp]; omega) (hcells'.step (S₁ 0) (by omega)) hsp
    rwa [vec_step (S₁ 0) (by omega)] at this
  rintro m₂ T₀ ⟨G₂, S₂, o₂⟩
  refine wp_seq (wp_form hw S₂.inv o₂.1 hsp rfl fun m₃ G₃ T S₃ o₃ => ?_)
  have S₀₃ := ((S₁ sp).trans S₂ (Nat.le_refl _)).trans S₃ (Nat.le_refl _)
  have K₀₃ := S₀₃.grow
  have I₃ := S₃.inv
  have V₃ := I₃.vals T o₃.1
  have hv₃ := I₃.vsp
  have vc32 : rd m₃ .vc T < 2 ^ 32 := rd_lt m₃ .vc T
  have c10 : cnt m₃ T < 4096 := Nat.mod_lt _ (by decide)
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))
  generalize hl₀ : set _ 17 _ = l₀
  have g : l₀ 0 = a ∧ l₀ 5 = rr m a 2 ∧ l₀ 6 = sp ∧ l₀ 8 = T ∧ l₀ 10 = ru m (rr m a 2) 1 ∧
      l₀ 11 = ru m (rr m a 2) 7 ∧ l₀ 17 = cnt m₃ T := by
    have c2 : ∀ i < 8, (rr m a 2 * 2 ^ 2 % 2 ^ 64 + i) % 2 ^ 64 = rr m a 2 * 4 + i := fun i hi => by omega
    rw [← hl₀]
    exact ⟨rfl, rfl, rfl, rfl, (congrArg (rd m₃ .ru) (c2 1 (by decide))).trans (ru_grow K₀₃ _ _),
      (congrArg (rd m₃ .ru) (c2 7 (by decide))).trans (ru_grow K₀₃ _ _), rfl⟩
  clear hl₀
  obtain ⟨g0, g5, g6, g8, g10, g11, g17⟩ := g
  refine wp_ite (fun ⟨h1, h2, h4⟩ => ?_) fun _ => wp_set ⟨G₃, S₀₃, fun h => absurd rfl h⟩
  have h1 : kind m₃ T = 8 := by
    have h : rd m₃ .vh (l₀ 8) / 2 ^ 28 = 8 := h1
    rwa [g8] at h
  have h2 : rd m₃ .va T = ru m (rr m a 2) 6 := by
    have h : rd m₃ .va (l₀ 8) = rd m₃ .ru ((l₀ 5 * 2 ^ 2 % 2 ^ 64 + 6) % 2 ^ 64) := h2
    rw [g8, g5, show (rr m a 2 * 2 ^ 2 % 2 ^ 64 + 6) % 2 ^ 64 = rr m a 2 * 4 + 6 by omega] at h
    exact h.trans (ru_grow K₀₃ _ _)
  have h4 : ru m (rr m a 2) 7 ≤ cnt m₃ T := by
    have h4 : ¬ l₀ 17 < l₀ 11 := h4
    omega
  obtain ⟨S', us', hS⟩ := I₃.capp o₃.1 h1
  cases (h2 ▸ I₃.con _ _ _ _ hS : G₃.name (ru m (rr m a 2) 6) = some S').symm.trans (K₀₃.ghost.name eS)
  have hk₃ : G₃.con (ru m (rr m a 2) 1) (rd m₃ .vb T) = some (k, us') := I₃.cons _ _ _ _ _ _ hS (K₀₃.ghost.name e4)
  have np32 := u32 (m := m) (rr m a 2) 7
  generalize ru m (rr m a 2) 7 = np at *
  refine wp_seq (wp_set (wp_seq (wp_need fun ⟨h5, h6⟩ => wp_seq (wp_store (wp_seq (wp_set ?_))))))
  have e8 : ((&13 ⊞ &11 : Exp).eval m₃ (set l₀ 13 ((C 3).eval m₃ l₀))) = vsp m₃ + np := by
    show (vsp m₃ + l₀ 11) % 2 ^ 64 = _
    rw [g11]; omega
  have h5 : vsp m₃ + np < 2 ^ 31 := by rw [← e8]; exact h5
  have h6 : ru m (rr m a 2) 1 < 2 ^ 31 := by rw [← g10]; exact h6
  rw [e8]
  have U := up_start (F := sp) I₃ h5
  have hvc := U.grow.vc o₃.1
  generalize hl₁ : set (set l₀ 13 _) 12 _ = l₁
  have g : (∀ y, y ≠ 12 → y ≠ 13 → l₁ y = l₀ y) ∧ l₁ 13 = vsp m₃ ∧ l₁ 12 = rd m₃ .vc T := by
    rw [← hl₁]
    refine ⟨fun y h h' => by simp only [set, h, h', ite_false], rfl, ?_⟩
    show rd (wr m₃ .gl 3 (vsp m₃ + np)) .vc (l₀ 8) = _
    rw [g8, hvc]
  clear hl₁
  show wp _ _ _ _ _ (wr m₃ .gl 3 (vsp m₃ + np)) _
  generalize wr m₃ .gl 3 (vsp m₃ + np) = m₃' at *
  obtain ⟨gy, g13, g12⟩ := g
  refine wp_seq (wp_spread (q := 11) (k := 17) (a := 12) (b := 13) (i := 16) I₃ U o₃.1 h4 (by omega) (fun _ _ => rfl) (by decide) (by decide)
    ((gy 11 (by decide) (by decide)).trans g11) ((gy 17 (by decide) (by decide)).trans g17) g12 g13 fun m₄ l₄ U₄ b new₄ => ?_)
  clear U hvc
  replace b : ∀ y ∉ [14, 15, 16, 19, 20, 21], l₄ y = l₁ y := b
  have b8 : l₄ 8 = T := ((b 8 (by decide)).trans (gy 8 (by decide) (by decide))).trans g8
  have b5 : l₄ 5 = rr m a 2 := ((b 5 (by decide)).trans (gy 5 (by decide) (by decide))).trans g5
  have b6 : l₄ 6 = sp := ((b 6 (by decide)).trans (gy 6 (by decide) (by decide))).trans g6
  have b10 : l₄ 10 = ru m (rr m a 2) 1 := ((b 10 (by decide)).trans (gy 10 (by decide) (by decide))).trans g10
  have b11 : l₄ 11 = np := ((b 11 (by decide)).trans (gy 11 (by decide) (by decide))).trans g11
  have b13 : l₄ 13 = vsp m₃ := (b 13 (by decide)).trans g13
  clear b gy g13 g12 g0 g5 g6 g8 g10 g11 g17
  refine wp_seq (call_of (R := fun m' r => ∃ G' ps A, (∀ F, Step m₄ G₃ B m' G' F) ∧ r < 2 ^ 32 ∧ G'.inst r = some (ps, us') ∧
    us'.length = ps.length ∧ Φ.typeOf k = some (ps, A) ∧ G'.term (rd m' .ct (rd m' .ci (ru m (rr m a 2) 1))) = some A ∧
    ∀ i, ¬ A.reads i) (fun j hj => ?_) ?_)
  · simp only [List.map_cons, List.map_nil, Exp.eval, b8, b10, U₄.grow.vb o₃.1]
    exact hc j hj m₄ G₃ _ _ k us' U₄.inv hk₃ h6 (rd_lt m₃ .vb T)
  rintro m₅ I₂ ⟨G₅, kps', kA', S₅, i32, hin₂, -, hty₂, -, -⟩
  cases e5.symm.trans hty₂
  have cells₅ : ∀ j < np, rd m₅ .st (vsp m₃ + j) = arg m₃ T j := fun j hj =>
    ((S₅ 0).st _ (by rw [U₄.vsp]; omega)).trans (new₄ j hj)
  have is₅ : StVals m₅ (vsp m₃) np := fun j hj => by
    rw [cells₅ j hj]; exact (U₄.grow.trans (S₅ 0).grow).is (V₃.args j (by omega)).1
  refine wp_seq (call_of (R := fun m' r => ∃ G', Step m₅ G₅ B m' G' sp ∧ Ok (B := B) m' G' (Cl m' G' UT
    (pushes (vec m₅ (vsp m₃) np) fun _ => 0) I₂) r) (fun j hj => ?_) ?_)
  · have r2 : rr m a 2 < 2 ^ 32 := rd_lt m .rr _
    have e : rd m₅ .ru ((rr m a 2 * 2 ^ 2 % 2 ^ 64 + 5) % 2 ^ 64) = ru m (rr m a 2) 5 := by
      rw [show (rr m a 2 * 2 ^ 2 % 2 ^ 64 + 5) % 2 ^ 64 = rr m a 2 * 4 + 5 by omega]
      exact ru_grow (K₀₃.trans (U₄.grow.trans (S₅ 0).grow)) _ _
    simp only [List.map_cons, List.map_nil, rowE, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, b5, b6, b11, b13, e]
    exact hp' j hj m₅ G₅ _ UT I₂ (vsp m₃) np sp (S₅ 0).inv (by rw [(K₀₃.trans (U₄.grow.trans (S₅ 0).grow)).ghost.term]; exact e6) (by rw [hin₂]; rfl) i32 rU
      (by rw [(S₅ 0).vsp, U₄.vsp]) is₅ hsp
  rintro m₆ T' ⟨G₆, S₆, o₆⟩
  obtain ⟨S₇, K₇⟩ := (U₄.step ((S₅ sp).trans S₆ (Nat.le_refl _))).end I₃
  refine wp_seq (wp_store (wp_seq ?_))
  have e13 : (&13 : Exp).eval m₆ (set (set l₄ 7 I₂) 14 T') = vsp m₃ := b13
  rw [e13]
  show wp _ _ _ _ _ (wr m₆ .gl 3 (vsp m₃)) _
  generalize wr m₆ .gl 3 (vsp m₃) = m₇ at *
  refine call_of (R := fun m' r => ∃ G', Step m₇ G₆ B m' G' sp ∧ (r ≠ 0 → EqV m' G' B T T')) (fun j hj => ?_) ?_
  · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, b8, b6]
    exact hs j hj m₇ G₆ T T' _ sp S₇.inv (S₇.grow.is o₃.1) (K₇.is o₆.1) hsp
  rintro m₈ r ⟨G₈, S₈, hr⟩
  replace S₇ := S₇.trans S₈ (Nat.le_refl _)
  replace K₇ := K₇.trans S₈.grow
  have S := S₀₃.trans S₇ (Nat.le_refl _)
  have K₃₆ := (U₄.grow.trans (S₅ 0).grow).trans S₆.grow
  refine wp_when (fun h => ?_) fun h => ⟨G₈, S, fun _ => ⟨h0, ?_⟩⟩
  · have h : r = 0 := h
    have hv₈ := S₇.inv.vsp
    refine wp_ite (fun _ => wp_seq (wp_store (wp_store ?_))) fun _ => wp_seq (wp_store (wp_store ?_))
    · have s1 := st_step (F := sp) (i := gap + 2) (v := (&8 : Exp).eval m₈ (set (set (set l₄ 7 I₂) 14 T') 0 r)) S₇.inv (Nat.le_add_right_of_le hv₈) (by decide)
      have s2 := st_step (F := sp) (i := gap + 3) (v := (&14 : Exp).eval (wr m₈ .st (gap + 2) ((&8 : Exp).eval m₈ (set (set (set l₄ 7 I₂) 14 T') 0 r))) (set (set (set l₄ 7 I₂) 14 T') 0 r)) s1.inv
        (by rw [s1.vsp]; exact Nat.le_add_right_of_le hv₈) (by decide)
      exact ⟨G₈, (S.trans s1 (Nat.le_refl _)).trans s2 (Nat.le_refl _), fun h' => absurd h h'⟩
    have s1 := st_step (F := sp) (i := gap) (v := (&8 : Exp).eval m₈ (set (set (set l₄ 7 I₂) 14 T') 0 r)) S₇.inv hv₈ (by decide)
    have s2 := st_step (F := sp) (i := gap + 1) (v := (&14 : Exp).eval (wr m₈ .st gap ((&8 : Exp).eval m₈ (set (set (set l₄ 7 I₂) 14 T') 0 r)))
      (set (set (set l₄ 7 I₂) 14 T') 0 r)) s1.inv (by rw [s1.vsp]; exact Nat.le_succ_of_le hv₈) (by decide)
    exact ⟨G₈, (S.trans s1 (Nat.le_refl _)).trans s2 (Nat.le_refl _), fun h' => absurd h h'⟩
  have eqv := hr h
  intro w before mid e f f1 P hg hR
  obtain ⟨P1, P2, P3⟩ := P
  have ev : vec m p (rr m a 0) = vec m p (rr m a 0 - 1) ++ [rd m .st (p + (rr m a 0 - 1))] := by
    rw [← vec_succ]; congr 1; omega
  have len : (vec m p (rr m a 0 - 1)).length = (before ++ mid).length := by rw [length_vec]; omega
  rw [ev] at f1
  have f2 : List.Forall₂ (Fill m₈ G₈ w) (vec m p (rr m a 0 - 1)) (before ++ mid) := by
    have := List.forall₂_take (vec m p (rr m a 0 - 1)).length f1
    rwa [List.take_left, len, List.take_left] at this
  have ce : e.Closed := by
    have := List.forall₂_drop (vec m p (rr m a 0 - 1)).length f1
    rw [List.drop_left, len, List.drop_left] at this
    cases this with | cons h _ => exact h.closed
  refine (facts w.toWorld us before mid e f ⟨P1, P2, P3⟩ ce hg hR).2.2 fun w' la hg' => ?_
  obtain ⟨g1, g2, -⟩ := facts w' us before mid e f ⟨P1, P2, P3⟩ ce hg' hR
  have iv := vec_is hcells'
  have f3 : List.Forall₂ (Fill m G (w.above w')) (vec m p (rr m a 0 - 1)) (before ++ mid) := by
    refine List.forall₂_iff_get.mpr ⟨f2.length_eq, fun j j1 j2 => ?_⟩
    have := (List.forall₂_iff_get.mp (fill_back S.grow hI.vals iv f2)).2 j j1 j2
    refine this.above hI.vals (iv _ (List.get_mem _ _)) (la.mono fun x hx => ?_)
    exact Tree.mem_apps _ _ (.inr ⟨_, List.mem_append_left _ (List.get_mem _ _), hx⟩)
  have fwd : ∀ {m' : Mem} {G' : Ghost}, Grow m G m' G' → List.Forall₂ (Fill m' G' (w.above w')) (vec m p (rr m a 0 - 1)) (before ++ mid) :=
    fun K => List.forall₂_iff_get.mpr ⟨f3.length_eq, fun j j1 j2 =>
      ((List.forall₂_iff_get.mp f3).2 j j1 j2).fwd K hI.vals (iv _ (List.get_mem _ _))⟩
  have K₀₂ := (S₁ 0).grow.trans S₂.grow
  obtain ⟨t₀, f₀, r₀⟩ := o₂.2 (w.above w') _ (cl_under (S₂.grow.ghost.inst hin) (fwd K₀₂) (by rw [length_vec]; exact e3)
    fun v hv => Nat.pos_iff_ne_zero.mp (iv v hv).1) g1
  obtain ⟨t, ft, rt⟩ := o₃.2 (w.above w') t₀ (f₀.fwd S₃.grow S₂.inv.vals o₂.1) (r₀.good g1)
  have ft' := ft
  cases ft with
  | @capp _ c' ls' as d1 d2 d3 d4 =>
    cases d2.symm.trans hS
    have ca := Fill.all_closed d4
    have rD := r₀.trans rt
    have gU := g2 us' as ca (by omega) rD
    have f5 : List.Forall₂ (Fill m₆ G₆ (w.above w')) (vec m₅ (vsp m₃) np) (as.take np) := by
      refine List.forall₂_iff_get.mpr ⟨by rw [length_vec, List.length_take]; omega, fun j j1 j2 => ?_⟩
      rw [length_vec] at j1
      simp only [List.get_eq_getElem, vec_get, List.getElem_take, cells₅ j j1]
      exact (d4 j (by omega)).fwd K₃₆ I₃.vals (V₃.args j (by omega)).1
    obtain ⟨M, fM, rM⟩ := o₆.2 (w.above w') _ (cl_under (S₆.grow.ghost.inst hin₂) f5 (by rw [length_vec]; exact rU) fun v hv =>
      Nat.pos_iff_ne_zero.mp (vec_is is₅ v hv).1) gU
    exact ⟨us', as, M, rD, ca, by omega, rM, eqv.fill (ft'.fwd S₇.grow I₃.vals o₃.1)
      (fM.fwd K₇ S₆.inv.vals o₆.1) (rD.good g1).1 (rM.good gU).1⟩
  | _ => omega

theorem structof_ok [Forms B] (hY : prog Y .structof = structofP) : StructofSpec B (prog Y) n := by
  intro m G T hI hT
  have c32 : rd m .ci (rd m .va T) < 2 ^ 32 := rd_lt m .ci _
  have r32 : rr m (rd m .va T) 3 < 2 ^ 32 := rd_lt m .rr _
  unfold Runs; rw [hY]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun ⟨h1, h2, h3⟩ => wp_set ⟨rfl, fun h => ?_⟩) fun _ => wp_set ⟨rfl, fun h => absurd rfl h⟩))))
  have c1 : rd m .ci (rd m .va T) * 2 ^ 2 % 2 ^ 64 = rd m .ci (rd m .va T) * 4 := by omega
  have e2 : rd m .rr ((rd m .ci (rd m .va T) * 2 ^ 2 % 2 ^ 64 + 3) % 2 ^ 64) = rr m (rd m .va T) 3 := by
    rw [c1, rr]; congr 1; omega
  have h1 : kind m T = 8 := h1
  have h2 : rd m .rr (rd m .ci (rd m .va T) * 2 ^ 2 % 2 ^ 64) = 0 := h2
  have h3 : rr m (rd m .va T) 1 ≠ 0 := fun e => h3 (by
    show rd m .rr ((rd m .ci (rd m .va T) * 2 ^ 2 % 2 ^ 64 + 1) % 2 ^ 64) = 0
    rw [← e, c1, rr]; congr 1; omega)
  replace h : rd m .rr ((rd m .ci (rd m .va T) * 2 ^ 2 % 2 ^ 64 + 3) % 2 ^ 64) / 2 ^ 1 ≠ 0 := h
  rw [c1] at h2
  rw [e2] at h
  show rd m .rr ((rd m .ci (rd m .va T) * 2 ^ 2 % 2 ^ 64 + 3) % 2 ^ 64) / 2 ^ 1 < 2 ^ 32 ∧ _ ∧ ∃ S, _ ∧
    StructV m G B T S (rd m .rr ((rd m .ci (rd m .va T) * 2 ^ 2 % 2 ^ 64 + 3) % 2 ^ 64) / 2 ^ 1 - 1)
  rw [e2]
  obtain ⟨S, us, hS⟩ := hI.capp hT h1
  have hn := hI.con _ _ _ _ hS
  refine ⟨by omega, h1, S, hn, fun W A hA hg => ?_⟩
  cases hA with
  | @capp _ c us' as _ d2 =>
    cases d2.symm.trans hS
    exact (Forms.get hI.tabs).sizes _ S hn h2 h3 h W.toWorld _ as hg
  | _ => omega

end Soulgem.R
