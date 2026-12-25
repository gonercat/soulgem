module

public import Soulgem.Checker.Evaluate.WalkOk

@[expose] public section

namespace Soulgem.R.Walk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {Y : Fn → Stmt} {n : Nat} {m₀ m m' : Mem} {G₀ G G' : Ghost} {sp : Nat}
  {l₀ l l' : Loc} {S : Named B → Tree → Prop} {Q : Mem → Loc → Prop} {R q q' t e s : Nat}

structure Went (m₀ : Mem) (G₀ : Ghost) (sp : Nat) (l₀ : Loc) (B : Blocks Φ) [Tabs B] (m : Mem) (G : Ghost) (l : Loc)
    (ys : List Nat) (m' : Mem) (l' : Loc) : Prop where
  base : Base m₀ G₀ sp l₀ B m' G l'
  more : More m G (l 6) m' G (l' 6)
  recs : Recs m' G (vsp m₀) (l' 6)
  loc : ∀ y, y ∉ ys → l' y = l y

theorem wp_under {t e : Nat} (V : Base m₀ G₀ sp l₀ B m G l) (H : Recs m G (vsp m₀) (l 6)) (h8 : l 8 ≠ 0)
    (hh : Sus m G (vsp m₀) (l 6) (l 7) (l 8)) (hl : rd m .nd (l 7) / 2 ^ 62 = 1) (hs : Sus m G (vsp m₀) (l 6) (l t) (l e))
    (hQ : ∀ m' l', Went m₀ G₀ sp l₀ B m G l [6, 7, 8] m' l' → l' 8 ≠ 0 → Sus m' G (vsp m₀) (l' 6) (l' 7) (l' 8) →
      (∀ (w : Named B) u x, Den m G (vsp m₀) (l 6) w (l 7) (l 8) u → Den m G (vsp m₀) (l 6) w (l t) (l e) x →
        ∃ u', Den m' G (vsp m₀) (l' 6) w (l' 7) (l' 8) u' ∧ ∀ us, w.Red (u.apps (x :: us)) (u'.apps us)) → Q m' l') :
    wp (prog Y) (fun _ => True) n (walkP.under t e) Q m l := by
  have hI := V.up.inv
  obtain ⟨he, tt, ht⟩ := hh.2 h8
  obtain ⟨A, b, rfl, hb⟩ := lam_node hI ht hl
  refine wp_seq (wp_recd V H (by decide) hs he fun m' U M H' A' a0 a1 a2 => wp_set ?_)
  have e7 : (argE (Soulgem.R.L .nd &7)).eval m' (set (set l 8 (l 6)) 6 (l 6 + 3)) = argOf (rd m .nd (l 7)) := by
    show rd m' .nd (l 7) % 2 ^ 31 = _; rw [← M.grow.fixed .nd (by simp)]; rfl
  rw [e7]
  have hq : l 6 ≠ 0 := by have := A'.1; omega
  refine hQ _ _ ⟨V.of U fun i hi => ?_, M, H', fun y hy => ?_⟩ hq ⟨fun h => absurd h hq, fun _ => ⟨.inr A', b, hb⟩⟩
    fun w u x hu hx => ?_
  · simp only [set, show i ≠ 7 ∧ i ≠ 6 ∧ i ≠ 8 by omega, ite_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy; simp only [set, hy, ite_false]
  · exact (hu.more M H hI.vals hh).lam (n := l 6) h8 ht hb A' (by rw [a0, a1]; exact hx.more M H hI.vals hs) a2

theorem wp_params (V : Base m₀ G₀ sp l₀ B m G l) (H : Recs m G (vsp m₀) (l 6)) (h8 : l 8 ≠ 0) (h11 : l 11 = 0)
    (hh : Sus m G (vsp m₀) (l 6) (l 7) (l 8)) (h9 : Lnk (vsp m₀) (l 6) (l 9)) (h24 : l 24 < 2 ^ 32)
    (hQ : ∀ m' l', Went m₀ G₀ sp l₀ B m G l [6, 7, 8, 9, 11, 20, 24, 25, 26] m' l' → (l' 11 = 2 ∧ l' 20 = 0 ∨
      l' 11 = 0 ∧ l' 20 = l 20 ∧ l' 8 ≠ 0 ∧ Sus m' G (vsp m₀) (l' 6) (l' 7) (l' 8) ∧
      ∀ (w : Named B) us u, Lst m G (vsp m₀) (l 6) w (l 9) us → Den m G (vsp m₀) (l 6) w (l 7) (l 8) u →
        ∃ a b u', us = a ++ b ∧ a.length = l 24 ∧ Den m' G (vsp m₀) (l' 6) w (l' 7) (l' 8) u' ∧
          ∀ zs, w.Red (u.apps (a ++ zs)) (u'.apps zs)) → Q m' l') :
    wp (prog Y) (fun _ => True) n (.loop (.not (&24 ≐ #0)) (.ite (isLam &7 ⋏ #1 ≺ &9)
      (24 ≔ &24 ⊟ #1 ;; take 9 25 26 ;; walkP.under 25 26) walkP.stop)) Q m l := by
  refine wp_loop (fun m' l' => Went m₀ G₀ sp l₀ B m G l [6, 7, 8, 9, 11, 20, 24, 25, 26] m' l' ∧ (l' 11 = 2 ∧ l' 20 = 0 ∧ l' 24 = 0 ∨
      l' 11 = 0 ∧ l' 20 = l 20 ∧ l' 8 ≠ 0 ∧ Sus m' G (vsp m₀) (l' 6) (l' 7) (l' 8) ∧ Lnk (vsp m₀) (l' 6) (l' 9) ∧ l' 24 ≤ l 24 ∧
      ∀ (w : Named B) us u, Lst m G (vsp m₀) (l 6) w (l 9) us → Den m G (vsp m₀) (l 6) w (l 7) (l 8) u →
        ∃ a b u', us = a ++ b ∧ a.length + l' 24 = l 24 ∧ Lst m' G (vsp m₀) (l' 6) w (l' 9) b ∧
          Den m' G (vsp m₀) (l' 6) w (l' 7) (l' 8) u' ∧ ∀ zs, w.Red (u.apps (a ++ zs)) (u'.apps zs))) ?_ ?_ ?_
  · exact ⟨⟨V, .refl m G _, H, fun _ _ => rfl⟩, .inr ⟨h11, rfl, h8, hh, h9, Nat.le_refl _, fun w us u h1 h2 =>
      ⟨[], us, u, rfl, by simp, h1, h2, fun _ => .refl _⟩⟩⟩
  · rintro n' - m₁ l₁ ⟨W, h⟩ hc
    have hc : l₁ 24 ≠ 0 := hc
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.resolve_left fun h => hc h.2.2
    refine wp_ite (fun ⟨c1, c2⟩ => ?_) fun _ => wp_seq (wp_set (wp_seq (wp_set (wp_set
      ⟨⟨((W.base.put (by decide)).put (by decide)).put (by decide), W.more, W.recs, fun y hy => ?_⟩, .inl ⟨rfl, rfl, rfl⟩⟩))))
    swap
    · have hy' := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp only [set, hy, ite_false]; exact W.loc y hy'
    have c1 : rd m₁ .nd (l₁ 7) / 2 ^ 62 = 1 := c1
    have c2 : 1 < l₁ 9 := c2
    have a9 : At (vsp m₀) (l₁ 6) (l₁ 9) := b5.resolve_left (by omega)
    obtain ⟨u1, n1⟩ := W.recs.recs _ a9
    obtain ⟨k0, k1, k2⟩ := a9.cells W.recs
    refine wp_seq (wp_set (wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_set ?_)))))))
    generalize hl : set (set (set (set l₁ 24 _) 25 _) 26 _) 9 _ = l₂
    have g : ∀ j, j ∉ [9, 24, 25, 26] → l₂ j = l₁ j := fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; subst hl; simp only [set, hj, ite_false]
    have g9 : l₂ 9 = rd m₁ .st (l₁ 9 + 2) := by
      subst hl; evloc [stE, k2]
    have g25 : l₂ 25 = rd m₁ .st (l₁ 9) := by
      subst hl; evloc [stE, k0]
    have g26 : l₂ 26 = rd m₁ .st (l₁ 9 + 1) := by
      subst hl; evloc [stE, k1]
    have g24 : l₂ 24 = l₁ 24 - 1 := by
      subst hl; evloc; omega
    have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide)
    have V₂ : Base m₀ G₀ sp l₀ B m₁ G l₂ := W.base.of W.base.up fun i hi => g i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
    refine wp_under V₂ (by rw [g6]; exact W.recs) (by rw [g8]; exact b3) (by rw [g6, g7, g8]; exact b4) (by rw [g7]; exact c1)
      (by rw [g6, g25, g26]; exact u1) fun m₂ l₃ W₃ q1 q2 q3 => ?_
    rw [g6, g7, g8, g25, g26] at q3
    have M : More m₁ G (l₁ 6) m₂ G (l₃ 6) := g6 ▸ W₃.more
    refine ⟨⟨W₃.base, W.more.trans M, W₃.recs, fun y hy => ?_⟩, .inr ⟨?_, ?_, q1, q2, ?_, ?_, fun w us u h1 h2 => ?_⟩⟩
    · have hy' := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [W₃.loc y (by simp; omega), g y (by simp; omega)]; exact W.loc y hy'
    · rw [W₃.loc 11 (by decide), g 11 (by decide)]; exact b1
    · rw [W₃.loc 20 (by decide), g 20 (by decide)]; exact b2
    · rw [W₃.loc 9 (by decide), g9]; exact n1.mono M.le
    · rw [W₃.loc 24 (by decide), g24]; omega
    · obtain ⟨a, b, u', rfl, d1, d2, d3, d4⟩ := b7 w us u h1 h2
      obtain ⟨x, b, rfl, d5, d6⟩ := d2.cut (by omega)
      obtain ⟨u₂, d7, d8⟩ := q3 w u' x d3 d5
      refine ⟨a ++ [x], b, u₂, by simp, ?_, ?_, d7, fun zs => ?_⟩
      · rw [List.length_append, List.length_singleton, W₃.loc 24 (by decide), g24]; omega
      · rw [W₃.loc 9 (by decide), g9]; exact d6.more M W.recs W.base.up.inv.vals
      · rw [List.append_assoc]; exact (d4 _).trans (d8 zs)
  · rintro m₁ l₁ ⟨W, h⟩ hc
    have hc : l₁ 24 = 0 := Classical.not_not.mp hc
    refine hQ m₁ l₁ W (h.imp (fun h => ⟨h.1, h.2.1⟩) fun ⟨b1, b2, b3, b4, _, _, b7⟩ => ⟨b1, b2, b3, b4, fun w us u h1 h2 => ?_⟩)
    obtain ⟨a, b, u', d0, d1, -, d3, d4⟩ := b7 w us u h1 h2
    exact ⟨a, b, u', d0, by omega, d3, d4⟩

theorem wp_fields {v nf : Nat} (V : Base m₀ G₀ sp l₀ B m G l) (H : Recs m G (vsp m₀) (l 6)) (hv : Is m v) (hn : nf ≤ cnt m v)
    (l22 : l 22 = cnt m v) (l23 : l 23 = rd m .vc v) (l24 : l 24 = nf) (l27 : l 27 = 0)
    (h : l 11 = 2 ∧ nf = 0 ∨ l 11 = 0 ∧ l 8 ≠ 0 ∧ Sus m G (vsp m₀) (l 6) (l 7) (l 8))
    (hQ : ∀ m' l', Went m₀ G₀ sp l₀ B m G l [6, 7, 8, 11, 20, 24, 25, 26] m' l' → (l' 11 = 2 ∨ l 11 = 0 ∧ l' 11 = 0 ∧ l' 8 ≠ 0 ∧
      Sus m' G (vsp m₀) (l' 6) (l' 7) (l' 8) ∧ ∀ (w : Named B) (as : List Tree) u, as.length = cnt m v →
        (∀ j (h : j < as.length), Fill m G w (arg m v j) as[j]) → Den m G (vsp m₀) (l 6) w (l 7) (l 8) u →
        ∃ u', Den m' G (vsp m₀) (l' 6) w (l' 7) (l' 8) u' ∧
          ∀ zs, w.Red (u.apps (as.drop (cnt m v - nf) ++ zs)) (u'.apps zs)) → Q m' l') :
    wp (prog Y) (fun _ => True) n (.loop (.not (&24 ≐ #0)) (.ite (isLam &7)
      (25 ≔ &22 ⊟ &24 ;; 24 ≔ &24 ⊟ #1 ;; ifArg &22 &23 &25 26 ;; walkP.under 26 27) walkP.stop)) Q m l := by
  have Vv := V.up.inv.vals v hv
  have c10 : cnt m v < 4096 := Nat.mod_lt _ (by decide)
  refine wp_loop (fun m' l' => Went m₀ G₀ sp l₀ B m G l [6, 7, 8, 11, 20, 24, 25, 26] m' l' ∧ (l' 11 = 2 ∧ l' 24 = 0 ∨ l 11 = 0 ∧ l' 11 = 0 ∧
      l' 8 ≠ 0 ∧ Sus m' G (vsp m₀) (l' 6) (l' 7) (l' 8) ∧ l' 24 ≤ nf ∧ ∀ (w : Named B) (as : List Tree) u, as.length = cnt m v →
        (∀ j (h : j < as.length), Fill m G w (arg m v j) as[j]) → Den m G (vsp m₀) (l 6) w (l 7) (l 8) u →
        ∃ u', Den m' G (vsp m₀) (l' 6) w (l' 7) (l' 8) u' ∧
          ∀ zs, w.Red (u.apps (as.drop (cnt m v - nf) ++ zs)) (u'.apps (as.drop (cnt m v - l' 24) ++ zs)))) ?_ ?_ ?_
  · refine ⟨⟨V, .refl m G _, H, fun _ _ => rfl⟩, h.imp (fun h => ⟨h.1, l24.trans h.2⟩) fun ⟨h1, h2, h3⟩ =>
      ⟨h1, h1, h2, h3, Nat.le_of_eq l24, fun w as u _ _ h => ⟨u, h, fun zs => by rw [l24]; exact .refl _⟩⟩⟩
  · rintro n' - m₁ l₁ ⟨W, h⟩ hc
    have hc : l₁ 24 ≠ 0 := hc
    obtain ⟨b0, b1, b3, b4, b6, b7⟩ := h.resolve_left fun h => hc h.2
    refine wp_ite (fun c1 => ?_) fun _ => wp_seq (wp_set (wp_seq (wp_set (wp_set
      ⟨⟨((W.base.put (by decide)).put (by decide)).put (by decide), W.more, W.recs, fun y hy => ?_⟩, .inl ⟨rfl, rfl⟩⟩))))
    swap
    · have hy' := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp only [set, hy, ite_false]; exact W.loc y hy'
    have c1 : rd m₁ .nd (l₁ 7) / 2 ^ 62 = 1 := c1
    have K := W.more.grow
    obtain ⟨i, hi⟩ : ∃ i, i = cnt m v - l₁ 24 := ⟨_, rfl⟩
    have ia := Vv.args i (by omega)
    have g22 : l₁ 22 = cnt m v := (W.loc 22 (by decide)).trans l22
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
    have e25 : (&22 ⊟ &24 : Exp).eval m₁ l₁ = i := by evloc [g22]; omega
    rw [e25]
    have e24 : (&24 ⊟ #1 : Exp).eval m₁ (set l₁ 25 i) = l₁ 24 - 1 := by
      evloc; omega
    rw [e24]
    have vc32 : rd m .vc v < 2 ^ 32 := rd_lt m .vc v
    refine arg_eval (v := v) (g22.trans (K.cnt hv).symm) (((W.loc 23 (by decide)).trans l23).trans (K.vc hv).symm) ?_ ?_
    · show rd m₁ .vc v + i < _; rw [K.vc hv]; omega
    have ea : arg m₁ v i = arg m v i := K.argOf hv Vv (by omega)
    show wp _ _ _ _ _ _ (set _ 26 (arg m₁ v i))
    rw [ea]
    generalize hl : set (set (set l₁ 25 _) 24 _) 26 _ = l₂
    have g : ∀ j, j ∉ [24, 25, 26] → l₂ j = l₁ j := fun j h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; subst hl; simp only [set, h, ite_false]
    have g24 : l₂ 24 = l₁ 24 - 1 := by subst hl; rfl
    have g26 : l₂ 26 = arg m v i := by subst hl; rfl
    have g27 : l₂ 27 = 0 := (g 27 (by decide)).trans ((W.loc 27 (by decide)).trans l27)
    have g6 := g 6 (by decide); have g7 := g 7 (by decide); have g8 := g 8 (by decide)
    have V₂ : Base m₀ G₀ sp l₀ B m₁ G l₂ := W.base.of W.base.up fun i hi => g i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
    refine wp_under V₂ (by rw [g6]; exact W.recs) (by rw [g8]; exact b3) (by rw [g6, g7, g8]; exact b4) (by rw [g7]; exact c1)
      (by rw [g26, g27]; exact ⟨fun _ => K.is ia.1, fun h => absurd rfl h⟩) fun m₂ l₃ W₃ q1 q2 q3 => ?_
    rw [g6, g7, g8, g26, g27] at q3
    have M : More m₁ G (l₁ 6) m₂ G (l₃ 6) := g6 ▸ W₃.more
    have f24 : l₃ 24 = l₁ 24 - 1 := (W₃.loc 24 (by decide)).trans g24
    refine ⟨⟨W₃.base, W.more.trans M, W₃.recs, fun y hy => ?_⟩, .inr ⟨b0, ?_, q1, q2, by omega, fun w as u h1 h2 h3 => ?_⟩⟩
    · have hy' := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [W₃.loc y (by simp; omega), g y (by simp; omega)]; exact W.loc y hy'
    · rw [W₃.loc 11 (by decide), g 11 (by decide)]; exact b1
    · obtain ⟨u', d3, d4⟩ := b7 w as u h1 h2 h3
      obtain ⟨u₂, d7, d8⟩ := q3 w u' as[i] d3 (.val ((h2 i (by omega)).fwd K V.up.inv.vals ia.1))
      refine ⟨u₂, d7, fun zs => (d4 zs).trans ?_⟩
      rw [← hi, List.drop_eq_getElem_cons (by omega), List.cons_append, f24, show cnt m v - (l₁ 24 - 1) = i + 1 by omega]
      exact d8 _
  · rintro m₁ l₁ ⟨W, h⟩ hc
    have hc : l₁ 24 = 0 := Classical.not_not.mp hc
    refine hQ m₁ l₁ W (h.imp (·.1) fun ⟨b0, b1, b3, b4, _, b7⟩ => ⟨b0, b1, b3, b4, fun w as u h1 h2 h3 => ?_⟩)
    obtain ⟨u', d3, d4⟩ := b7 w as u h1 h2 h3
    refine ⟨u', d3, fun zs => ?_⟩
    have := d4 zs
    rwa [hc, Nat.sub_zero, List.drop_eq_nil_of_le (as := as) (i := cnt m v) (by omega), List.nil_append] at this

structure Major (S : Named B → Tree → Prop) (m : Mem) (G : Ghost) (R q a v x s r : Nat) (c : Name) : Prop where
  is : Is m v
  kind : kind m v = 8
  name : G.name a = some c
  major : rr m a 0 ≠ 0
  small : x < 2 ^ 34
  own : ru m x 0 = a
  con : ru m x 1 = rd m .va v
  fields : ru m x 2 ≤ cnt m v
  side : ru m x 3 ≠ 0
  full : cnt m v = rr m (ru m x 1) 3 / 2
  tree : ∀ w b, S w b → w.Good b → ∃ ls xs e₀ e ys, xs.length = rr m a 0 - 1 ∧ Lst m G R q w s (xs ++ e₀ :: ys) ∧
    Lst m G R q w r ys ∧ Fill m G w v e ∧ w.Red b ((Tree.const c ls).apps (xs ++ e :: ys))

theorem wp_rule [Forms B] {a v x : Nat} {c : Name} (V : Base m₀ G₀ sp l₀ B m G l) (H : Recs m G (vsp m₀) (l 6))
    (s9 : Lnk (vsp m₀) (l 6) (l 9)) (s17 : Lnk (vsp m₀) (l 6) (l 17)) (h : Major S m G (vsp m₀) (l 6) a v x (l 9) (l 17) c)
    (l11 : l 11 = 0) (l14 : l 14 = a) (l18 : l 18 = v) (l20 : l 20 = ru m x 2) (l21 : l 21 = ru m x 3) :
    wp (prog Y) (fun _ => True) n walkP.rule (Walks m₀ G₀ sp l₀ S) m l := by
  have hI := V.up.inv
  have R := (Forms.get hI.tabs).rules x c (by rw [h.own]; exact h.name) (by rw [h.own]; exact h.major)
  have low := R.low; rw [h.own] at low
  have side := R.side; rw [ite_eq_right h.side] at side
  have r32 : ∀ i, rr m a i < 2 ^ 32 := fun i => rd_lt m .rr _
  have x32 : ru m x 3 < 2 ^ 32 := rd_lt m .ru _
  obtain ⟨y, tt, t1, t2, t3⟩ := id side
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))))))
  generalize hl : set (set (set (set (set (set l 22 _) 23 _) 27 _) 7 _) 8 _) 24 _ = l₁
  have g : ∀ y, y ∉ [7, 8, 22, 23, 24, 27] → l₁ y = l y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy; subst hl; simp only [set, hy, ite_false]
  have g7 : l₁ 7 = ru m x 3 - 1 := by
    subst hl; evloc [l21]; have := h.side; omega
  have g8 : l₁ 8 = 1 := by subst hl; rfl
  have g22 : l₁ 22 = cnt m v := by
    subst hl; evloc [rcntE, l18]; rfl
  have g23 : l₁ 23 = rd m .vc v := by subst hl; evloc [l18]
  have g27 : l₁ 27 = 0 := by subst hl; rfl
  have g24 : l₁ 24 = rr m a 1 := by
    rw [← hl]; show Exp.eval _ _ _ = _; exact row_eval (a := a) (by exact l14) (by decide)
  have g6 := g 6 (by decide); have g9 := g 9 (by decide)
  have V₁ : Base m₀ G₀ sp l₀ B m G l₁ := V.of V.up fun i hi => g i (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)
  have su : Sus m G (vsp m₀) (l₁ 6) (l₁ 7) (l₁ 8) := by
    rw [g7, g8]; exact ⟨fun h => absurd h (by decide), fun _ => ⟨.inl rfl, tt, t2⟩⟩
  refine wp_params V₁ (by rw [g6]; exact H) (by rw [g8]; decide) ((g 11 (by decide)).trans l11) su (by rw [g6, g9]; exact s9)
    (by rw [g24]; exact r32 1) fun m₂ l₂ W₂ q₂ => ?_
  have K₂ := W₂.more.grow
  have iv := K₂.is h.is
  have cn : cnt m₂ v = cnt m v := K₂.cnt h.is
  refine wp_seq (wp_set (wp_seq ?_))
  generalize hl₃ : set l₂ 24 _ = l₃
  have k : ∀ y, y ≠ 24 → l₃ y = l₂ y := fun y hy => by subst hl₃; simp only [set, hy, ite_false]
  have k24 : l₃ 24 = l₂ 20 := by subst hl₃; rfl
  have k6 := k 6 (by decide); have k7 := k 7 (by decide); have k8 := k 8 (by decide)
  have hf := h.fields
  have f20 : l₂ 20 ≤ cnt m v := by
    rcases q₂ with q | q
    · omega
    · rw [q.2.1, g 20 (by decide), l20]; exact hf
  refine wp_fields (v := v) (nf := l₂ 20) (W₂.base.of W₂.base.up fun i hi => k i (by omega)) (by rw [k6]; exact W₂.recs) iv
    (by rw [cn]; exact f20) (by rw [k 22 (by decide), W₂.loc 22 (by decide), g22, cn])
    (by rw [k 23 (by decide), W₂.loc 23 (by decide), g23, K₂.vc h.is]) k24
    (by rw [k 27 (by decide), W₂.loc 27 (by decide), g27])
    (by rw [k 11 (by decide), k6, k7, k8]; exact q₂.imp id fun q => ⟨q.1, q.2.2.1, q.2.2.2.1⟩) fun m₄ l₄ W₄ q₄ => ?_
  refine wp_set ⟨G, W₄.base.put (by decide), ?_⟩
  evloc
  rcases q₄ with q₄ | ⟨p0, p1, p2, p3, p4⟩
  · exact .inl q₄
  rcases q₂ with q₂ | ⟨-, r2, r3, r4, r5⟩
  · rw [k 11 (by decide), q₂.1] at p0; exact absurd p0 (by decide)
  have e17 : l₄ 17 = l 17 := by
    rw [W₄.loc 17 (by decide), k 17 (by decide), W₂.loc 17 (by decide), g 17 (by decide)]
  have M₂ : More m G (l 6) m₂ G (l₂ 6) := g6 ▸ W₂.more
  have M₄ : More m₂ G (l₂ 6) m₄ G (l₄ 6) := k6 ▸ W₄.more
  rw [e17]
  refine .inr ⟨⟨W₄.recs, p3, s17.mono (M₂.trans M₄).le, fun w b hb hg => ?_⟩, .inl ⟨p1, p2⟩⟩
  obtain ⟨ls, xs, e₀, e, ys, u1, u2, u3, u4, u5⟩ := h.tree w b hb hg
  have ce := u4.closed
  have cxs : ∀ t ∈ xs, t.Closed := fun t ht => u2.closed t (List.mem_append_left _ ht)
  cases id u4 with
  | @capp _ k' lk as c1 c2 c3 c4 =>
    have hk : G.name (ru m x 1) = some k' := by rw [h.con]; exact hI.con _ _ _ _ c2
    have cas : ∀ t ∈ as, t.Closed := fun t ht => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht; exact (c4 j hj).closed
    have i : Inst G Φ c (ru m x 3 - 1) ls (tt.instL y.1 ls) := .intro (A := y.2) t1 t2
    obtain ⟨a₁, b₁, u', z3, z4, z5, z6⟩ := r5 w _ _ (by rw [g6, g9]; exact u2) (by rw [g7, g8]; exact inst_den i side)
    rw [g24] at z4
    obtain ⟨u₂, z7, z8⟩ := p4 w as u' (by rw [cn]; exact c3) (fun j hj => by
      rw [K₂.argOf h.is (hI.vals v h.is) (by omega)]; exact (c4 j hj).fwd K₂ hI.vals ((hI.vals v h.is).args j (by omega)).1)
      (by rw [k6, k7, k8]; exact z5)
    rw [cn, r2, g 20 (by decide), l20] at z8
    obtain ⟨mid, rfl⟩ : ∃ mid, xs = a₁ ++ mid := by
      refine ⟨xs.drop a₁.length, ?_⟩
      have := congrArg (List.take a₁.length) z3
      rw [List.take_append_of_le_length (by omega), List.take_left' rfl] at this
      conv => lhs; rw [← List.take_append_drop a₁.length xs, this]
    rw [List.length_append] at u1
    have P : Places m a a₁ mid := ⟨z4, by rw [List.length_append]; have := h.major; omega, cxs⟩
    have r1 := R.rule k' hk ls lk a₁ mid (as.take (cnt m v - ru m x 2)) (as.drop (cnt m v - ru m x 2)) _ (h.own ▸ P)
      (by rw [List.take_append_drop]; exact cas) (by have := h.fields; rw [List.length_drop]; omega) (by rw [List.take_append_drop, c3]; exact h.full) (.term h.side i)
    rw [List.take_append_drop] at r1
    have ea : (Tree.const c ls).apps (a₁ ++ mid ++ (Tree.const k' lk).apps as :: ys) =
        ((Tree.const c ls).apps (a₁ ++ mid ++ [(Tree.const k' lk).apps as])).apps ys := by
      rw [← apps_append]; simp
    rw [ea] at u5
    have r2 := u5.trans (red_head (r1 w.toWorld (u5.good hg).head) ys)
    rw [← apps_append, List.append_assoc] at r2
    exact ⟨u₂, ys, z7, (u3.more M₂ H hI.vals).more M₄ W₂.recs W₂.base.up.inv.vals, (r2.trans (z6 _)).trans (z8 _)⟩
  | blank h' | leaf _ h' | var h' | clo _ h' | happ _ h' | proj h' => have := h.kind; omega

end Soulgem.R.Walk
