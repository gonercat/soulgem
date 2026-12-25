module

public import Soulgem.Checker.Evaluate.WalkMean

@[expose] public section

namespace Soulgem.R.Walk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {Y : Fn → Stmt} {n : Nat} {m₀ m m' : Mem} {G₀ G G' : Ghost} {sp : Nat}
  {l₀ l l' : Loc} {S : Named B → Tree → Prop} {Q : Mem → Loc → Prop} {R q q' t e s : Nat}

structure Base (m₀ : Mem) (G₀ : Ghost) (sp : Nat) (l₀ : Loc) (B : Blocks Φ) [Tabs B] (m : Mem) (G : Ghost) (l : Loc) :
    Prop where
  up : Up m₀ G₀ B m G sp room
  loc : ∀ i < 6, l i = l₀ i
  start : l₀ 5 = vsp m₀

structure Live (S : Named B → Tree → Prop) (m : Mem) (G : Ghost) (R q t e s : Nat) : Prop where
  recs : Recs m G R q
  head : Sus m G R q t e
  list : Lnk R q s
  tree : ∀ w a, S w a → w.Good a → ∃ u us, Den m G R q w t e u ∧ Lst m G R q w s us ∧ w.Red a (u.apps us)

def Walks (m₀ : Mem) (G₀ : Ghost) (sp : Nat) (l₀ : Loc) (S : Named B → Tree → Prop) (m : Mem) (l : Loc) : Prop :=
  ∃ G, Base m₀ G₀ sp l₀ B m G l ∧ (l 11 = 2 ∨ Live S m G (vsp m₀) (l 6) (l 7) (l 8) (l 9) ∧
    (l 11 = 0 ∧ l 8 ≠ 0 ∨ l 11 = 1 ∧ l 8 = 0))

theorem Base.put {x v : Nat} (h : Base m₀ G₀ sp l₀ B m G l) (hx : 6 ≤ x) : Base m₀ G₀ sp l₀ B m G (set l x v) :=
  ⟨h.up, fun i hi => by rw [set, ite_eq_right (by omega)]; exact h.loc i hi, h.start⟩

theorem Base.of (h : Base m₀ G₀ sp l₀ B m G l) (U : Up m₀ G₀ B m' G' sp room) (e : ∀ i < 6, l' i = l i) :
    Base m₀ G₀ sp l₀ B m' G' l' :=
  ⟨U, fun i hi => (e i hi).trans (h.loc i hi), h.start⟩

theorem Sus.lt (h : Sus m G R q t e) (H : Recs m G R q) (hI : Inv m G B) : t < 2 ^ 31 ∧ e < 2 ^ 31 := by
  have := H.high
  by_cases h0 : e = 0
  · exact ⟨hI.is_lt (h.1 h0), by omega⟩
  · obtain ⟨h1, tt, h2⟩ := h.2 h0
    exact ⟨(hI.terms t tt h2).id, by rcases h1 with h1 | h1 <;> [omega; (have := h1.2.1; omega)]⟩

theorem Lnk.lt (h : Lnk R q s) (H : Recs m G R q) : s < 2 ^ 31 := by
  have := H.high
  rcases h with h | h <;> [omega; (have := h.2.1; omega)]

theorem wp_recd {t e s x : Nat} (V : Base m₀ G₀ sp l₀ B m G l) (H : Recs m G (vsp m₀) (l 6)) (hx : x ≠ 6)
    (ht : Sus m G (vsp m₀) (l 6) (l t) (l e)) (hs : Lnk (vsp m₀) (l 6) (l s))
    (hQ : ∀ m', Up m₀ G₀ B m' G sp room → More m G (l 6) m' G (l 6 + 3) → Recs m' G (vsp m₀) (l 6 + 3) →
      At (vsp m₀) (l 6 + 3) (l 6) → rd m' .st (l 6) = l t → rd m' .st (l 6 + 1) = l e → rd m' .st (l 6 + 2) = l s →
      Q m' (set (set l x (l 6)) 6 (l 6 + 3))) : wp (prog Y) (fun _ => True) n (recd t e s x) Q m l := by
  have h5 : l 5 = vsp m₀ := (V.loc 5 (by decide)).trans V.start
  have hh := H.high
  have hl := H.low
  obtain ⟨t32, e32⟩ := ht.lt H V.up.inv
  have s32 := hs.lt H
  have r14 : room = 2 ^ 14 := rfl
  refine wp_seq (wp_need fun hn => ?_)
  evloc [h5] at hn
  have hn : l 6 + 3 < vsp m₀ + room := by omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show vsp m₀ ≤ l 6 by omega)
  refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_set (wp_set ?_))))))))
  evloc [ite_eq_right (Ne.symm hx)]
  rw [Nat.mod_eq_of_lt (show l 6 + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show l 6 + 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show l 6 + 3 < 2 ^ 64 by omega)]
  obtain ⟨U₁, K₁⟩ := V.up.store (j := j) (v := l t) (by omega)
  obtain ⟨U₂, K₂⟩ := U₁.store (j := j + 1) (v := l e) (by omega)
  obtain ⟨U₃, K₃⟩ := U₂.store (j := j + 2) (v := l s) (by omega)
  simp only [← Nat.add_assoc, ← hj] at U₃ K₁ K₂ K₃
  have hr : ∀ i < 2 ^ 32, rd (wr (wr (wr m .st (l 6) (l t)) .st (l 6 + 1) (l e)) .st (l 6 + 2) (l s)) .st i =
      if i = l 6 + 2 then l s else if i = l 6 + 1 then l e else if i = l 6 then l t else rd m .st i := by
    intro i hi
    simp only [rd_wr, true_and, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show l 6 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show l 6 + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show l 6 + 2 < 2 ^ 32 by omega),
      show Col.size .st = 2 ^ 32 from rfl, Nat.mod_eq_of_lt (show l t < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show l e < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show l s < 2 ^ 32 by omega)]
  generalize wr (wr (wr m .st (l 6) (l t)) .st (l 6 + 1) (l e)) .st (l 6 + 2) (l s) = m' at *
  have M : More m G (l 6) m' G (l 6 + 3) := ⟨(K₁.trans K₂).trans K₃, fun i hi => by
    rw [hr i (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)], by omega⟩
  have a0 : rd m' .st (l 6) = l t := by
    rw [hr _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have a1 : rd m' .st (l 6 + 1) = l e := by rw [hr _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have a2 : rd m' .st (l 6 + 2) = l s := by rw [hr _ (by omega), ite_eq_left rfl]
  have A : At (vsp m₀) (l 6 + 3) (l 6) := ⟨hl.1, Nat.le_refl _, hl.2⟩
  refine hQ m' U₃ M ⟨⟨by omega, by omega⟩, ⟨by omega, hh.2⟩, fun r hr' => ?_⟩ A a0 a1 a2
  by_cases h : r = l 6
  · subst h; rw [a0, a1, a2]; exact ⟨ht.more M, hs.mono M.le⟩
  · have o : At (vsp m₀) (l 6) r := by obtain ⟨b1, b2, b3⟩ := hr'; exact ⟨b1, by omega, b3⟩
    obtain ⟨b0, b1, b2⟩ := M.cells o
    rw [b0, b1, b2]; exact ⟨(H.recs r o).1.more M, (H.recs r o).2.mono M.le⟩

theorem wp_find {s i : Exp} {a : Nat} (H : Recs m G R q) (hs : Lnk R q (s.eval m l)) (hi : i.eval m (set l 12 (s.eval m l)) = a)
    (ha : a < 2 ^ 64) (hQ : ∀ l', (∀ j, j ≠ 12 → j ≠ 13 → l' j = l j) → Lnk R q (l' 12) →
      (1 < l' 12 → Nth m R q (s.eval m l) a (l' 12)) → Q m l') :
    wp (prog Y) (fun _ => True) n (find s i) Q m l := by
  have hh := H.high
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  rw [hi]
  refine wp_loop (fun m' l' => m' = m ∧ (∀ j, j ≠ 12 → j ≠ 13 → l' j = l j) ∧ Lnk R q (l' 12) ∧ l' 13 < 2 ^ 64 ∧
    ∀ r, Nth m R q (l' 12) (l' 13) r → Nth m R q (s.eval m l) a r) ?_ ?_ ?_
  · refine ⟨rfl, fun j h1 h2 => by simp only [set, h1, h2, ite_false], ?_⟩
    simp only [set, ite_true, Nat.reduceEqDiff, ite_false]
    exact ⟨hs, ha, fun _ h => h⟩
  · rintro k - m' l' ⟨rfl, h1, h2, h3, h4⟩ ⟨c1, c2⟩
    evloc at c1 c2
    have h2 := h2.resolve_left (by omega)
    have := h2.2.1
    refine wp_seq (wp_set (wp_set ?_))
    evloc [stE]
    rw [Nat.mod_eq_of_lt (show l' 12 + 2 < 2 ^ 64 by omega), sub_eval (by omega) h3]
    refine ⟨trivial, fun j a b => by simp only [a, b, ite_false]; exact h1 j a b, (H.recs _ h2).2, by omega, fun r hr => ?_⟩
    refine h4 r ?_
    rw [show l' 13 = l' 13 - 1 + 1 by omega]; exact .succ h2 hr
  · rintro m' l' ⟨rfl, h1, h2, h3, h4⟩ hc
    refine hQ l' h1 h2 fun h => ?_
    evloc [not_and] at hc
    have e : l' 13 = 0 := by_contra fun h' => hc h' h
    exact h4 _ (e ▸ .zero (h2.resolve_left (by omega)))

omit [Tabs B] in
theorem At.cells {r : Nat} (h : At R q r) (H : Recs m G R q) :
    (r + 0) % 2 ^ 64 = r ∧ (r + 1) % 2 ^ 64 = r + 1 ∧ (r + 2) % 2 ^ 64 = r + 2 := by
  have := H.high; have := h.2.1; omega

theorem wp_resolve {t e : Nat} (ht : t ∉ [12, 13, e]) (he : e ∉ [12, 13]) (hI : Inv m G B) (H : Recs m G R q)
    (hs : Sus m G R q (l t) (l e))
    (hQ : ∀ l', (∀ j, j ∉ [12, 13, t, e] → l' j = l j) → Sus m G R q (l' t) (l' e) →
      (∀ (w : Named B) v, Den m G R q w (l t) (l e) v → Den m G R q w (l' t) (l' e) v) → Q m l') :
    wp (prog Y) (fun _ => True) n (resolve t e) Q m l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht he
  obtain ⟨t1, t2, te⟩ := ht
  obtain ⟨e1, e2⟩ := he
  refine wp_loop (fun m' l' => m' = m ∧ (∀ j, j ∉ [12, 13, t, e] → l' j = l j) ∧ Sus m G R q (l' t) (l' e) ∧
    ∀ (w : Named B) v, Den m G R q w (l t) (l e) v → Den m G R q w (l' t) (l' e) v)
    ⟨rfl, fun _ _ => rfl, hs, fun _ _ h => h⟩ ?_ fun m' l' ⟨h, h1, h2, h3⟩ _ => h ▸ hQ l' h1 h2 h3
  rintro k - m' l' ⟨rfl, h1, h2, h3⟩ ⟨c1, c2⟩
  have c1 : l' e ≠ 0 := c1
  obtain ⟨he, tt, hn⟩ := h2.2 c1
  obtain rfl := node_bvar (hI.terms _ _ hn) c2
  refine wp_seq (wp_find (a := idxOf (rd m' .nd (l' t))) H he ?_ ?_ fun l₁ g1 _ g3 => wp_seq (wp_need fun h12 => ?_))
  · evloc [idxE, t1, idxOf]
  · unfold idxOf; omega
  have N : Nth m' R q (l' e) (idxOf (rd m' .nd (l' t))) (l₁ 12) := g3 h12
  obtain ⟨k0, k1, -⟩ := N.is.cells H
  refine wp_seq (wp_set (wp_set ?_))
  evloc [stE, Ne.symm t1, te, k0, k1]
  refine ⟨trivial, fun j hj => ?_, (H.recs _ N.is).1, fun w v hv => ?_⟩
  · have hj' := hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [hj, ite_false]
    exact (g1 j hj.1 hj.2.1).trans (h1 j hj')
  · obtain ⟨r, b1, b2⟩ := (h3 w v hv).var c1 hn
    rwa [b1.func N] at b2

theorem wp_app (V : Base m₀ G₀ sp l₀ B m G l) (L : Live S m G (vsp m₀) (l 6) (l 7) (l 8) (l 9)) (h8 : l 8 ≠ 0) (h11 : l 11 = 0)
    (h10 : l 10 = rd m .nd (l 7)) (h : rd m .nd (l 7) < 2 ^ 62) :
    wp (prog Y) (fun _ => True) n walkP.app (Walks m₀ G₀ sp l₀ S) m l := by
  have hI := V.up.inv
  obtain ⟨he, tt, ht⟩ := L.head.2 h8
  obtain ⟨f, a, rfl, hf, ha⟩ : ∃ f a, tt = .app f a ∧ G.term (fnOf (rd m .nd (l 7))) = some f ∧
      G.term (argOf (rd m .nd (l 7))) = some a := by
    cases (hI.terms _ _ ht).node with
    | app _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    | _ => omega
  have sa : Sus m G (vsp m₀) (l 6) (argOf (rd m .nd (l 7))) (l 8) := ⟨fun h => absurd h h8, fun _ => ⟨he, a, ha⟩⟩
  refine wp_seq (wp_set ?_)
  have e14 : (argE &10).eval m l = argOf (rd m .nd (l 7)) := by evloc [argE, h10, argOf]
  rw [e14]
  refine wp_seq (wp_recd (V.put (by decide)) L.recs (by decide) sa L.list fun m' U M H A a0 a1 a2 => wp_set ?_)
  refine ⟨G, V.of U fun i hi => ?_, .inr ?_⟩
  · simp only [set, show i ≠ 7 ∧ i ≠ 6 ∧ i ≠ 9 ∧ i ≠ 14 by omega, ite_false]
  evloc [fnE, h10] at M H A a0 a1 a2 ⊢
  refine ⟨⟨H, ⟨fun h => absurd h h8, fun _ => ⟨he.imp id (·.mono M.le), f, hf⟩⟩, .inr A, fun w b hb hg => ?_⟩, .inl ⟨h11, h8⟩⟩
  obtain ⟨u, us, c1, c2, c3⟩ := L.tree w b hb hg
  obtain ⟨u₁, v₁, rfl, c4, c5⟩ := c1.app h8 ht hf ha
  refine ⟨u₁, v₁ :: us, c4.more M L.recs hI.vals ⟨fun h => absurd h h8, fun _ => ⟨he, f, hf⟩⟩, .cons A ?_ ?_, c3⟩
  · rw [a0, a1]; exact c5.more M L.recs hI.vals sa
  · rw [a2]; exact c2.more M L.recs hI.vals

theorem wp_lam (V : Base m₀ G₀ sp l₀ B m G l) (L : Live S m G (vsp m₀) (l 6) (l 7) (l 8) (l 9)) (h8 : l 8 ≠ 0) (h11 : l 11 = 0)
    (h10 : l 10 = rd m .nd (l 7)) (h : rd m .nd (l 7) / 2 ^ 62 = 1) :
    wp (prog Y) (fun _ => True) n walkP.lam (Walks m₀ G₀ sp l₀ S) m l := by
  have hI := V.up.inv
  obtain ⟨he, tt, ht⟩ := L.head.2 h8
  obtain ⟨A, b, rfl, hb⟩ := lam_node hI ht h
  refine wp_ite (fun _ => wp_set ⟨G, V.put (by decide), .inl rfl⟩) fun h9 => ?_
  have a9 : At (vsp m₀) (l 6) (l 9) := L.list.resolve_left h9
  obtain ⟨s1, n1⟩ := L.recs.recs _ a9
  refine wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_set ?_)))))
  obtain ⟨k0, k1, k2⟩ := a9.cells L.recs
  generalize hl : set (set (set l 14 _) 15 _) 9 _ = l'
  have g : ∀ j < 12, j ≠ 9 → l' j = l j := fun j h1 h2 => by
    subst hl; simp only [set, show j ≠ 14 ∧ j ≠ 15 by omega, h2, ite_false]
  have g9 : l' 9 = rd m .st (l 9 + 2) := by
    subst hl; evloc [stE, k2]
  have g14 : l' 14 = rd m .st (l 9) := by
    subst hl; evloc [stE, k0]
  have g15 : l' 15 = rd m .st (l 9 + 1) := by
    subst hl; evloc [stE, k1]
  have g6 := g 6 (by decide) (by decide); have g8 := g 8 (by decide) (by decide)
  refine wp_seq (wp_recd (V.of V.up fun i hi => g i (by omega) (by omega)) (by rw [g6]; exact L.recs) (by decide)
    (by rw [g6, g14, g15]; exact s1) (by rw [g6, g8]; exact he) fun m' U M H A' a0 a1 a2 => wp_set ?_)
  rw [g6] at M H A' a0 a1 a2
  have hq : l 6 ≠ 0 := by have := A'.1; omega
  refine ⟨G, V.of U fun i hi => ?_, .inr ?_⟩
  · simp only [set, show i ≠ 7 ∧ i ≠ 6 ∧ i ≠ 8 by omega, ite_false]; exact g i (by omega) (by omega)
  evloc [argE, g9, g 10 (by decide) (by decide), g 11 (by decide) (by decide), g6, h10]
  refine ⟨⟨H, ⟨fun h => absurd h hq, fun _ => ⟨.inr A', b, hb⟩⟩, n1.mono M.le, fun w x hx hg => ?_⟩, .inl ⟨h11, hq⟩⟩
  obtain ⟨u, us, c1, c2, c3⟩ := L.tree w x hx hg
  obtain ⟨v, vs, rfl, c4, c5⟩ := c2.cut h9
  have dv := c4.more M L.recs hI.vals s1
  obtain ⟨u', d1, d2⟩ := (c1.more M L.recs hI.vals L.head).lam (n := l 6) h8 ht hb A' (by rw [a0, a1, g14, g15]; exact dv)
    (a2.trans g8)
  exact ⟨u', vs, d1, c5.more M L.recs hI.vals, c3.trans (d2 vs)⟩

theorem wp_var (V : Base m₀ G₀ sp l₀ B m G l) (L : Live S m G (vsp m₀) (l 6) (l 7) (l 8) (l 9)) (h11 : l 11 = 0) :
    wp (prog Y) (fun _ => True) n walkP.var (Walks m₀ G₀ sp l₀ S) m l := by
  refine wp_seq (wp_resolve (by decide) (by decide) V.up.inv L.recs L.head fun l' g s1 d1 => ?_)
  have V' : Base m₀ G₀ sp l₀ B m G l' := V.of V.up fun i hi => g i (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
  have L' : Live S m G (vsp m₀) (l' 6) (l' 7) (l' 8) (l' 9) := by
    rw [g 6 (by decide), g 9 (by decide)]
    refine ⟨L.recs, s1, L.list, fun w x hx hg => ?_⟩
    obtain ⟨u, us, c1, c2, c3⟩ := L.tree w x hx hg
    exact ⟨u, us, d1 w u c1, c2, c3⟩
  exact wp_when (fun h0 => wp_set ⟨G, V'.put (by decide), .inr ⟨L', .inr ⟨rfl, h0⟩⟩⟩) fun h0 =>
    ⟨G, V', .inr ⟨L', .inl ⟨(g 11 (by decide)).trans h11, h0⟩⟩⟩

theorem Live.unfold [Forms B] (hI : Inv m G B) (L : Live S m G R q t e s) (h0 : e ≠ 0) (h : rd m .nd t / 2 ^ 58 = 50) {k : Nat}
    (hk : k = idxOf (rd m .nd t)) (h1 : rd m .ck (rd m .ci k) = 4) (h2 : rd m .cp (rd m .ci k) ≠ 0) :
    Live S m G R q (rd m .cp (rd m .ci k) - 1) 1 s := by
  obtain ⟨he, tt, ht⟩ := L.head.2 h0
  obtain ⟨c, us, rfl, hc⟩ : ∃ c us, tt = .const c us ∧ G.name k = some c := by
    cases (hI.terms _ _ ht).node with
    | const _ h1 _ => exact ⟨_, _, rfl, hk ▸ h1⟩
    | _ => omega
  obtain ⟨d1, d2⟩ := (Forms.get hI.tabs).defs k c hc h1 h2
  obtain ⟨x, y, d3, d4, d5⟩ := id d1
  refine ⟨L.recs, ⟨fun h => absurd h (by decide), fun _ => ⟨.inl rfl, y, d4⟩⟩, L.list, fun w a ha hg => ?_⟩
  obtain ⟨u, vs, c1, c2, c3⟩ := L.tree w a ha hg
  obtain ⟨ls, rfl⟩ := c1.con h0 ht
  have i : Inst G Φ c (rd m .cp (rd m .ci k) - 1) ls (y.instL x.1 ls) := .intro (A := x.2) d3 d4
  exact ⟨_, vs, inst_den i d1, c2, c3.trans (red_head (d2 ls _ i w.toWorld (c3.good hg).head) vs)⟩

end Soulgem.R.Walk
