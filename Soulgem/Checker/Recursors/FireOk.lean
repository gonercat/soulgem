module

public import Soulgem.Checker.Recursors.RedState
public import Soulgem.Checker.Evaluate.AllOk

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {Y : Fn → Stmt} {n : Nat}

omit [Tabs B] in
theorem cl_closed {m : Mem} {G : Ghost} {w : Named B} {ps us} {tt : Tree} {E I} (hi : G.inst I = some (ps, us))
    (hc : ∀ i, ¬ tt.reads i) : Cl m G tt E I w (tt.instL ps us) := by
  refine ⟨ps, us, fun _ => .sort .zero, hi, fun _ _ h => h, fun i h => absurd h (hc i), ?_⟩
  exact (Tree.close_closed _ _ 0 fun j hj => absurd ((Tree.reads_instL _ _ _ _).mp hj) (hc j)).symm

theorem StVals.step {m m' : Mem} {G G' : Ghost} {F p c : Nat} (S : Step m G B m' G' F) (h : p + c ≤ vsp m)
    (hc : StVals m p c) : StVals m' p c := fun j hj => Is.step S (by omega) (hc j hj)

theorem set_set {l : Loc} {x a b : Nat} : set (set l x a) x b = set l x b := by funext y; simp only [set]; split <;> rfl

theorem one_lt {m : Mem} {G : Ghost} {v : Nat} (hI : Inv m G B) (hv : Is m v) (h : kind m v < 11) : 1 < v := by
  refine Nat.lt_of_le_of_ne hv.1 fun e => ?_
  rw [← e, hI.blank.2.1] at h; exact absurd h (by decide)

omit [Tabs B] in
theorem Fill.all_closed {m : Mem} {G : Ghost} {w : Named B} {f : Nat → Nat} {as : List Tree} (h : ∀ j (h : j < as.length), Fill m G w (f j) as[j]) :
    ∀ t ∈ as, t.Closed := fun t ht => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht; exact (h j hj).closed

theorem Inv.capp {m : Mem} {G : Ghost} {v : Nat} (hI : Inv m G B) (hv : Is m v) (hk : kind m v = 8) :
    ∃ nm us, G.con (rd m .va v) (rd m .vb v) = some (nm, us) := by
  cases (hI.vals v hv).shape with
  | @capp x _ h => exact ⟨x.1, x.2, h⟩
  | _ => omega

theorem wp_form {f : Fn} {as : List Exp} {xs : Nat → Nat → List Nat} {m : Mem} {G : Ghost} {u sp x : Nat} {l : Loc} {Q : Mem → Loc → Prop}
    (hf : ∀ j < n, FormSpec B (prog Y) j f xs True) (hI : Inv m G B) (hu : Is m u) (hsp : sp ≤ 2 ^ 31) (e : as.map (·.eval m l) = xs u sp)
    (h : ∀ m₁ G₁ r, Step m G B m₁ G₁ sp → Ok (B := B) m₁ G₁ (Of m₁ G₁ u) r → Q m₁ (set l x r)) : wp (prog Y) (fun _ => True) n (.call x f as) Q m l :=
  call_eq (fun j hj => hf j hj m G u sp hI hu trivial hsp) e fun m₁ r ⟨G₁, S, o⟩ => h m₁ G₁ r S (o (.inl trivial)).1

theorem fire_ok (hc : ∀ j < n, RedContySpec B (prog Y) j) (hi : ∀ j < n, InstSpec B (prog Y) j)
    (hs : ∀ j < n, ScopeSpec B (prog Y) j) (he : ∀ j < n, EvalSpec B (prog Y) j .eval)
    (ha : ∀ j < n, ApplySpec B (prog Y) j) (hY : prog Y .fire = fireP) : FireSpec B (prog Y) n := by
  intro m G a l t p c sp nm us hI hcon hl ⟨x, tt, hx, ht, hr⟩ hp hcells
  have hv := hI.vsp
  unfold Runs; rw [hY]
  refine wp_seq (wp_need fun ⟨h1, h3, h2⟩ => wp_seq ?_)
  have h1 : a < 2 ^ 31 := h1
  have h2 : sp < 2 ^ 30 := h2
  have h3 : c < 2 ^ 30 := h3
  locals
  refine call_of (fun k hk => hc k hk m G a l nm us hI hcon h1 hl) ?_
  rintro m₁ I ⟨G₁, ps, A, S₁, h32, hin, -, hty, -, -⟩
  obtain rfl : (ps, A) = x := Option.some.inj (hty.symm.trans hx)
  refine wp_seq (call_of (R := fun m' r => ∃ G' E, (∀ F, Step m₁ G₁ B m' G' F) ∧ G'.hist r = some (E, I))
    (fun k hk => hi k hk m₁ G₁ I (S₁ 0).inv (by rw [hin]; rfl)) ?_)
  rintro m₂ s ⟨G₂, E, S₂, hs₂⟩
  have I₂ := (S₂ 0).inv
  have s32 : s < 2 ^ 32 := by have := (I₂.hist _ _ hs₂).2.1; have := I₂.ser; omega
  refine wp_seq (wp_store (wp_seq (wp_set ?_)))
  simp only [cell]
  locals
  obtain ⟨e1, e2, -, e4⟩ := cell_eval s32 (show 0 < 2 ^ 32 by decide)
  rw [e1]
  have S₃ := cx_step I₂ (F := sp) (i := sp) (v := s * 2 ^ 32 + 0) (Nat.le_refl _) (by omega)
  have S₀ := ((S₁ sp).trans (S₂ sp) (Nat.le_refl _)).trans S₃ (Nat.le_refl _)
  generalize hm₃ : wr m₂ .cx sp (s * 2 ^ 32 + 0) = m₃ at *
  have ec : rd m₃ .cx sp = s * 2 ^ 32 + 0 := by rw [← hm₃, rd_wr_same]; exact Nat.mod_eq_of_lt e4
  have ht₃ : G₂.term t = some tt := by rw [(S₂ 0).grow.ghost.term, (S₁ 0).grow.ghost.term]; exact ht
  rw [show (sp + 1) % 2 ^ 64 = sp + 1 by omega]
  generalize hl₀ : set (set (set (args [a, l, t, p, c, sp]) 6 I) 7 s) 8 (sp + 1) = l₀
  have g1 : l₀ 2 = t ∧ l₀ 3 = p ∧ l₀ 4 = c ∧ l₀ 5 = sp ∧ l₀ 6 = I ∧ l₀ 8 = sp + 1 := by
    rw [← hl₀]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hl₀
  refine wp_assoc (wp_seq (wp_chain (t := t) (by decide) (by decide) (by decide) g1.1 (by rw [g1.2.2.1]; omega)
    fun l₂ L kc g => ?_))
  obtain ⟨-, g3, g4, g5, g6, g8⟩ := g1
  rw [g4] at kc
  replace g3 := (g 3 (by decide) (by decide)).trans g3
  replace g4 := (g 4 (by decide) (by decide)).trans g4
  replace g5 := (g 5 (by decide) (by decide)).trans g5
  replace g6 := (g 6 (by decide) (by decide)).trans g6
  replace g8 := (g 8 (by decide) (by decide)).trans g8
  generalize hk' : l₂ 9 = k at *
  obtain ⟨yy, hy, hr', -⟩ := L.spec S₃.inv ht₃
  have hcells₃ : StVals m₃ p c := hcells.step S₀ hp
  refine wp_seq (wp_binds (I := I) (E := E) hs (by decide) S₃.inv (fun j i => yy.reads (i + (k - j)))
    ?_ (by rw [g8, hk']; omega) (by rw [g3, hk', S₀.vsp]; omega) ?_ ?_ ?_)
  · rw [g8]
    exact ⟨Nat.succ_pos _, fun i h => absurd (hr' i h) (hr i), E, by rw [Nat.add_sub_cancel, ec, e2]; exact hs₂, fun _ _ => rfl⟩
  · rw [hk', g3]; exact fun j hj _ => hcells₃ j (by omega)
  · rw [hk']; intro j hj i hi
    rwa [show i + 1 + (k - (j + 1)) = i + (k - j) by omega] at hi
  intro m₄ G₄ l₄ S₄ fr₄ e8 u _
  simp only [hk', g3, g8, Nat.sub_self, Nat.add_zero] at S₄ fr₄ e8 u
  have T₄ := S₀.trans S₄ (Nat.le_succ _)
  refine wp_seq (call_of (R := fun m' r => ∃ G', Step m₄ G₄ B m' G' (sp + 1 + k) ∧ Kept m₄ m' (sp + 1 + k) (sp + 1 + k) ∧
    Ok (B := B) m' G' (Cl m' G' yy (pushes (vec m₃ p k) E) I) r) (fun j hj => ?_) ?_)
  · simp only [List.map_cons, List.map_nil, Exp.eval, e8, u 2 (by decide), u 6 (by decide), g6]
    exact he j hj m₄ G₄ _ yy _ _ _ _ S₄.inv (by rw [S₄.grow.ghost.term]; exact hy) fr₄ (Nat.le_refl _) (by omega) h32
  rintro m₅ f ⟨G₅, S₅, -, o⟩
  have T₅ := T₄.trans S₅ (by omega)
  have K₅ := S₄.grow.trans S₅.grow
  have hin₅ : G₅.inst I = some (ps, us) := K₅.ghost.inst ((S₂ 0).grow.ghost.inst hin)
  have ev : vec m₅ p k = vec m₃ p k := by rw [vec_step T₅ (by omega), vec_step S₀ (by omega)]
  have o' : Ok (B := B) m₅ G₅ (Ap m₅ G₅ (fun _ => Inst G Φ nm t us) (vec m₅ p k)) f := by
    refine o.red fun w s hs _ => ?_
    have hs' : Ap m₅ G₅ (Cl m₅ G₅ tt E I) (vec m₅ p k ++ []) w s := by
      rw [List.append_nil]
      exact hs.mono fun f h => by
        obtain ⟨h1, h2⟩ := h
        cases h1.symm.trans hx; cases h2.symm.trans ht
        exact cl_closed hin₅ hr
    obtain ⟨s', q1, q2⟩ := (L.grow K₅).beta T₅.inv (by rw [K₅.ghost.term]; exact ht₃) (by rw [K₅.ghost.term]; exact hy)
      (length_vec _ _ _) (fun j hj _ => by
        rw [vec_get]; exact Nat.pos_iff_ne_zero.mp (hcells.step T₅ hp j (by rw [length_vec] at hj; omega)).1) hs'
    rw [ev] at q1
    exact ⟨s', q1.nil, q2⟩
  refine call_of (R := fun m' r => ∃ G', Step m₅ G₅ B m' G' sp ∧ Ok (B := B) m' G'
    (Ap m' G' (Ap m₅ G₅ (fun _ => Inst G Φ nm t us) (vec m₅ p k)) (vec m₅ (p + k) (c - k))) r) (fun j hj => ?_) ?_
  · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, u 3 (by decide), u 4 (by decide),
      u 5 (by decide), u 9 (by decide), g3, g4, g5, hk', show (p + k) % 2 ^ 64 = p + k by omega,
      show (c + 2 ^ 64 - k) % 2 ^ 64 = c - k by omega]
    exact ha j hj m₅ G₅ f (p + k) (c - k) sp _ T₅.inv o' (by rw [T₅.vsp]; omega)
      (fun i hi => by rw [Nat.add_assoc]; exact hcells.step T₅ hp (k + i) (by omega)) (by omega)
  rintro m₆ r ⟨G₆, S₆, h⟩
  refine ⟨G₆, T₅.trans S₆ (Nat.le_refl _), h.mono fun w s hs => ?_⟩
  have e : vec m p c = vec m₅ p k ++ vec m₅ (p + k) (c - k) := by
    rw [← vec_append, Nat.add_sub_cancel' kc, vec_step T₅ hp]
  rw [e] at hs
  exact (Ap.split.mp hs).mono fun f h => h.back S₆.grow T₅.inv.vals (fun v hv => .inr (by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact hcells.step T₅ hp j (by have := List.mem_range.mp hj; omega))) fun _ h => h

omit [Tabs B] in
theorem Ap.con {m' : Mem} {G G' : Ghost} {w : Named B} {nm us} {as : List Nat} {s : Tree} {t : Nat}
    (hd : ∀ r, Inst G Φ nm t us r → Steps B (.const nm us) r) (hc : Closes G Φ nm t)
    (h : Ap m' G' (Con B nm us) as w s) (hg : w.Good s) :
    ∃ s', Ap m' G' (fun _ => Inst G Φ nm t us) as w s' ∧ w.Red s s' := by
  obtain ⟨f, us', rfl, h2, rfl⟩ := h
  obtain ⟨x, tt, h3, h4, -⟩ := hc
  have i : Inst G Φ nm t us (tt.instL x.1 us) := .intro (A := x.2) h3 h4
  exact ⟨_, ⟨_, us', i, h2, rfl⟩, red_head (hd _ i _ hg.head) us'⟩

omit [Tabs B] in
theorem Inst.grow {m m' : Mem} {G G' : Ghost} (K : Grow m G m' G') {nm t us r} (h : Inst G Φ nm t us r) : Inst G' Φ nm t us r := by
  obtain ⟨h1, h2⟩ := h; exact .intro h1 (by rw [K.ghost.term]; exact h2)

omit [Tabs B] in
theorem Closes.grow {m m' : Mem} {G G' : Ghost} (K : Grow m G m' G') {nm t} (h : Closes G Φ nm t) : Closes G' Φ nm t := by
  obtain ⟨x, tt, h1, h2, h3⟩ := h; exact ⟨x, tt, h1, by rw [K.ghost.term]; exact h2, h3⟩

theorem Ap.direct {m : Mem} {G : Ghost} {w : Named B} {nm us} {as bs : List Nat} {s : Tree} {t k y a i v : Nat} {S : Name}
    (hI : Inv m G B) (hc : Closes G Φ nm t) (L : Lams m t k y) (hy : G.term y = some (.proj S i (.bvar 0)))
    (ha : G.name a = some S) (hk : (as ++ [v]).length = k) (hv : v ≠ 0)
    (h : Ap m G (fun _ => Inst G Φ nm t us) (as ++ [v] ++ bs) w s) : ∃ s', Ap m G (Proj B a i v m G) bs w s' ∧ w.Red s s' := by
  obtain ⟨_, rest, h0, h3, rfl⟩ := Ap.split.mp h
  obtain ⟨_, vs, ⟨_, xs, h1, h6, rfl⟩, h7, rfl⟩ := Ap.split.mp h0
  obtain ⟨x, tt, hx, ht, hr⟩ := hc
  obtain ⟨h4, h5⟩ := h1
  cases hx.symm.trans h4; cases ht.symm.trans h5; rename_i ps A
  obtain ⟨u, rfl⟩ : ∃ u, vs = [u] := by
    rcases h7 with _ | ⟨_, ⟨⟩⟩; exact ⟨_, rfl⟩
  have h7 := (List.forall₂_cons.mp h7).1
  obtain ⟨yy, g1, -, g3⟩ := L.spec hI ht
  cases hy.symm.trans g1
  have cl : ∀ z ∈ xs ++ [u], z.Closed := fun z hz => by
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      exact ((List.forall₂_iff_get.mp h6).2 j (by rw [h6.length_eq]; exact hj) hj).1
    · rw [List.mem_singleton.mp hz]; exact h7.1
  have r := g3 w.toWorld ps us (fun _ => .sort .zero) (xs ++ [u]) rest (fun _ _ h => h) cl (by rw [← hk, List.length_append, List.length_append, h6.length_eq]; rfl)
  rw [Tree.close_closed _ _ 0 fun j hj => absurd ((Tree.reads_instL _ _ _ _).mp hj) (hr j)] at r
  simp only [Tree.apps_append] at r
  have e : ((Tree.proj S i (.bvar 0)).instL ps us).close (pushT (xs ++ [u]) fun _ => .sort .zero) 0 = .proj S i u := by
    simp [Tree.instL, Tree.close, pushT, List.foldl_append, Tree.push]
  rw [e] at r
  exact ⟨_, ⟨_, rest, ⟨S, u, ha, h7.2.resolve_left hv, rfl⟩, h3, rfl⟩, r⟩

theorem unfold_ok [Forms B] (hf : ∀ j < n, FireSpec B (prog Y) j) (hd : ∀ j < n, FieldSpec B (prog Y) j)
    (ha : ∀ j < n, ApplySpec B (prog Y) j) (hY : prog Y .unfold = unfoldP) : StepSpec B (prog Y) n .unfold := by
  intro m G a l p c sp nm us hI hcon hl hp hcells hsp
  unfold Runs; rw [hY]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun ⟨h1, h2⟩ => ?_) fun _ => wp_set ?_))))
  rotate_left
  · exact ⟨G, .refl hI _, fun h => absurd rfl h⟩
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  locals
  obtain ⟨d1, d2⟩ := (Forms.get hI.tabs).defs a nm (hI.con _ _ _ _ hcon) h1 h2
  have e : (rd m .cp (rd m .ci a) + 2 ^ 64 - 1) % 2 ^ 64 = rd m .cp (rd m .ci a) - 1 := by
    have : rd m .cp (rd m .ci a) < 2 ^ 32 := rd_lt m .cp _
    omega
  rw [e]
  generalize rd m .cp (rd m .ci a) - 1 = t at *
  have red : ∀ {m' G' r}, Ok (B := B) m' G' (Ap m' G' (fun _ => Inst G Φ nm t us) (vec m p c)) r →
      Ok (B := B) m' G' (Ap m' G' (Con B nm us) (vec m p c)) r :=
    fun h => h.red fun w s hs hg => hs.con (fun r hr => d2 us r hr) d1 hg
  generalize hl₀ : set (set (set (set (args [a, l, p, c, sp]) 5 (rd m .ci a)) 6 (rd m .cp (rd m .ci a))) 6 t) 7 0 = l₀
  have g : l₀ 0 = a ∧ l₀ 1 = l ∧ l₀ 2 = p ∧ l₀ 3 = c ∧ l₀ 4 = sp ∧ l₀ 6 = t ∧ l₀ 7 = 0 := by
    rw [← hl₀]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hl₀
  obtain ⟨g0, g1, g2, g3, g4, g6, g7⟩ := g
  have hv := hI.vsp
  refine wp_seq (wp_mono (Q' := fun m' l' => ∃ G', Step m G B m' G' sp ∧ (∀ y < 7, l' y = l₀ y) ∧
    (l' 7 ≠ 0 → Ok (B := B) m' G' (Ap m' G' (Con B nm us) (vec m p c)) (l' 7))) ?_ ?_)
  · have no : ∀ {l' : Loc}, (∀ y < 8, l' y = l₀ y) → ∃ G', Step m G B m G' sp ∧ (∀ y < 7, l' y = l₀ y) ∧
        (l' 7 ≠ 0 → Ok (B := B) m G' (Ap m G' (Con B nm us) (vec m p c)) (l' 7)) := fun h =>
      ⟨G, .refl hI _, fun y hy => h y (by omega), fun h' => absurd ((h 7 (by decide)).trans g7) h'⟩
    refine wp_when (fun _ => ?_) fun _ => no fun _ _ => rfl
    refine wp_seq (wp_set (wp_seq (wp_chain (y := 8) (k := 9) (c := 3) (t := t) (by decide) (by decide) (by decide) g6 (by show l₀ 3 < _; rw [g3]; omega)
      fun l₂ La kc f => ?_)))
    replace f : ∀ y < 8, l₂ y = l₀ y := fun y hy => (f y (by omega) (by omega)).trans (ite_eq_right (by omega))
    have f' := fun (y) (h : y < 8) (v) => (show set l₂ 10 v y = l₂ y from ite_eq_right (by omega)).trans (f y h)
    refine wp_seq (wp_set (wp_when (fun ⟨h3, h4, h5, h6⟩ => ?_) fun _ => no fun y h => f' y h _))
    have kc : l₂ 9 ≤ c := by rw [← g3]; exact Nat.le_trans kc (Nat.le_of_eq rfl)
    generalize hy : l₂ 8 = y at *
    generalize hk' : l₂ 9 = k at *
    have h3 : rd m .nd y / 2 ^ 58 = 52 := by simpa only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_false, hy] using h3
    have h4 : y < 2 ^ 30 := by simpa only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_false, hy] using h4
    have h6 : k ≠ 0 := by simpa only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_false, hk'] using h6
    have i31 : idxOf (rd m .nd y) < 2 ^ 31 := Nat.mod_lt _ (by decide)
    have e10 : (Exp.mul (idxE (L .nd &8)) #3).eval m l₂ = idxOf (rd m .nd y) * 3 := by
      simp only [Exp.eval, idxE, hy]; unfold idxOf at *; omega
    rw [e10] at h5 ⊢
    have pc : ∀ i < 3, rd m .jt ((idxOf (rd m .nd y) * 3 + i) % 2 ^ 64) = pcell m y i := fun i hi => by
      rw [show (idxOf (rd m .nd y) * 3 + i) % 2 ^ 64 = idxOf (rd m .nd y) * 3 + i by omega, pcell, ite_eq_left h4]
    have h5 : rd m .nd (pcell m y 2) = 48 * 2 ^ 58 := by
      simp only [Cnd.holds, Exp.eval, set, ite_true] at h5; rwa [pc 2 (by decide)] at h5
    obtain ⟨x, tt, hx, ht, hr⟩ := id d1
    obtain ⟨yy, hyy, -, -⟩ := La.spec hI ht
    obtain ⟨S, i, u, rfl, n1, n2, n3⟩ : ∃ S i u, yy = .proj S i u ∧ G.name (pcell m y 0) = some S ∧ pcell m y 1 = i ∧
        G.term (pcell m y 2) = some u := by
      cases (hI.terms y yy hyy).node with
      | proj _ a b c => exact ⟨_, _, _, rfl, a, b, c⟩
      | _ => omega
    obtain rfl : u = .bvar 0 := by
      cases (hI.terms _ _ n3).node with
      | bvar _ => rw [h5]; rfl
      | _ => omega
    have hi32 : i < 2 ^ 32 := n2 ▸ by unfold pcell; split <;> exact rd_lt ..
    have hc := hcells (k - 1) (by omega)
    refine wp_seq (call_eq (vals := [pcell m y 0, i, rd m .st (p + (k - 1)), sp, 1]) (fun j hj => hd j hj 1 m G _ i _ sp S hI n1 hi32 hc hsp) ?_ ?_)
    · have := pc 0 (by decide); have q := pc 1 (by decide)
      simp only [List.map_cons, List.map_nil, Exp.eval, f 2 (by decide), f 4 (by decide), set, Nat.reduceEqDiff, ite_true, ite_false, hk', g2, g4]
      rw [show idxOf (rd m .nd y) * 3 = (idxOf (rd m .nd y) * 3 + 0) % 2 ^ 64 by omega, this,
        show ((idxOf (rd m .nd y) * 3 + 0) % 2 ^ 64 + 1) % 2 ^ 64 = (idxOf (rd m .nd y) * 3 + 1) % 2 ^ 64 by omega, q, n2,
        show ((p + k) % 2 ^ 64 + 2 ^ 64 - 1) % 2 ^ 64 = p + (k - 1) by omega]
    rintro m₁ r ⟨G₁, S₁, o₁⟩
    have fr : ∀ {v z}, ∀ y < 7, set (set l₂ 10 v) 7 z y = l₀ y := fun y hy => (ite_eq_right (by omega)).trans (f' y (by omega) _)
    refine wp_when (fun hz => ?_) fun hz => ⟨G₁, S₁, fr, fun h => absurd h (by simpa only [Cnd.holds, Exp.eval, Decidable.not_not] using hz)⟩
    have o₁ := o₁ hz
    refine call_eq (vals := [r, p + k, c - k, sp]) (fun j hj => ha j hj m₁ G₁ r (p + k) (c - k) sp _ S₁.inv o₁ (by rw [S₁.vsp]; omega)
      (fun i hi => by rw [Nat.add_assoc]; exact hcells.step S₁ hp (k + i) (by omega)) hsp) ?_ ?_
    · simp only [List.map_cons, List.map_nil, Exp.eval, fr 2 (by decide), fr 3 (by decide), fr 4 (by decide), g2, g3, g4]
      simp only [set, Nat.reduceEqDiff, ite_true, ite_false, hk', show (p + k) % 2 ^ 64 = p + k by omega,
        show (c + 2 ^ 64 - k) % 2 ^ 64 = c - k by omega]
    rintro m₂ r₂ ⟨G₂, S₂, o₂⟩
    have T := S₁.trans S₂ (Nat.le_refl _)
    refine ⟨G₂, T, fun y hy => (ite_eq_right (by omega)).trans (fr y hy), fun _ => red (o₂.red fun w s hs _ => ?_)⟩
    have K := T.grow
    have ec : vec m p c = vec m p (k - 1) ++ [rd m .st (p + (k - 1))] ++ vec m₁ (p + k) (c - k) := by
      rw [vec_step S₁ (by omega), ← vec_succ, Nat.sub_add_cancel (by omega), ← vec_append, Nat.add_sub_cancel' kc]
    rw [ec] at hs
    obtain ⟨s', q1, q2⟩ := Ap.direct (a := pcell m y 0) (i := i) (v := rd m .st (p + (k - 1))) T.inv (d1.grow K) (La.grow K)
      (by rw [K.ghost.term]; exact hyy) (K.ghost.name n1) (by simp only [List.length_append, length_vec, List.length_singleton]; omega)
      (Nat.pos_iff_ne_zero.mp hc.1) (hs.mono fun _ h => h.grow K)
    refine ⟨s', q1.mono fun _ ⟨S', e, h1, h2, h3⟩ => ⟨S', e, ?_, h2.back S₂.grow S₁.inv.vals (S₁.grow.is hc), h3⟩, q2⟩
    exact (S₁.grow.ghost.name n1).trans ((K.ghost.name n1).symm.trans h1)
  · rintro m₁ l₁ ⟨G₁, S₁, f, o⟩
    refine wp_ite (fun _ => ?_) fun h => wp_set ⟨G₁, S₁, o⟩
    refine call_eq (vals := [a, l, t, p, c, sp]) (fun j hj => hf j hj m₁ G₁ a l t p c sp nm us S₁.inv (S₁.grow.ghost.con hcon) hl (d1.grow S₁.grow)
      (by rw [S₁.vsp]; exact hp) (hcells.step S₁ hp)) ?_ ?_
    · simp only [List.map_cons, List.map_nil, Exp.eval, f _ (show 0 < 7 by decide), f _ (show 1 < 7 by decide), f _ (show 2 < 7 by decide),
        f _ (show 3 < 7 by decide), f _ (show 4 < 7 by decide), f _ (show 6 < 7 by decide), g0, g1, g2, g3, g4, g6]
    · rintro m' r ⟨G', S, h⟩
      refine ⟨G', S₁.trans S (Nat.le_refl _), fun _ => red ?_⟩
      rw [vec_step S₁ hp] at h
      exact h.mono fun w s hs => hs.mono fun _ h => h.grow S₁.grow

end Soulgem.R
