module

public import Soulgem.Checker.Blocks.BlkPart

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

theorem wp_end (N : Naming) [Tabs B] [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {f d k r q w : Nat} (h0 : l 0 = f) (h7 : l 7 = d)
    (h3 : l 3 = k) (h4 : l 4 = r) (h11 : l 11 = q) (h12 : l 12 = w) (h13 : l 13 = b (f + 4)) (hd : d = k + b f) (hw : w ≤ k)
    (hd32 : d < 2 ^ 32) (hf : f < 2 ^ 32) (hr : r < 2 ^ 32) (hq : q < 2 ^ 32) {u : Tree} (hu : G.term (b (f + 2)) = some u) {Q : Mem → Loc → Prop}
    (hQ : ∀ l', l' 2 = l 2 → l' 7 = l 7 → EndSays G.term b q (fun _ _ => True) w k r f → Q m l') :
    wp P (fun _ => True) n endP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have f1 : ∀ i < 16, (f + i) % 2 ^ 64 = f + i := fun i hi => by omega
  have hu' : tmAt G.term (b (f + 2)) = u := by simp [tmAt, hu]
  refine wp_ite (fun h => ?_) fun h => wp_seq (wp_set (wp_seq ?_))
  · simp only [Cnd.holds, Exp.eval, h13] at h
    refine wp_only N hI (t := b (f + 2)) (d := d) (k := k) (r := r) hu ?_ ?_ ?_ ?_ (by omega) hd32 (by omega) (by decide) fun a ha =>
      hQ _ (by simp [set]) (by simp [set]) ?_
    · intro a; simp [Exp.eval, set, h0, f1, hb]
    · intro a; simp [Exp.eval, set, h7]
    · intro a; simp [Exp.eval, set, h3]
    · intro a; simp [Exp.eval, set, h4]
    · simp only [EndSays, h, hu', ← hd]
      exact fun j hj hc => ha j hj (by rwa [hb])
  simp only [Cnd.holds, Exp.eval, h13] at h
  have hl : ∀ {l' : Loc}, (∀ y, y ∉ [9, 14, 8, 10] → l' y = set l 9 (b (f + 2)) y) → l' 0 = f ∧ l' 7 = d ∧ l' 3 = k ∧ l' 4 = r ∧ l' 11 = q ∧ l' 12 = w ∧
      l' 13 = b (f + 4) ∧ l' 2 = l 2 := fun hl' => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hl' _ (by decide)] <;> simp [set, *]
  have e2 : (at' (&0) 2).eval m l = b (f + 2) := by simp [Exp.eval, h0, f1, hb]
  rw [e2]
  refine wp_peel N hI (u := u) (d := d) (k := b (f + 7)) (kd := k) (r := r) (by simp [set, hu]) (by decide) ?_ ?_ ?_ ?_ (by have := b32 (f + 7); omega)
    (by omega) hd32 (by omega) ?_
  · intro l' h; obtain ⟨a0, -⟩ := hl h; simp [Exp.eval, a0, f1, hb]
  · intro l' h; obtain ⟨_, a7, -⟩ := hl h; simp [Exp.eval, a7]
  · intro l' h; obtain ⟨_, _, a3, -⟩ := hl h; simp [Exp.eval, a3]
  · intro l' h; obtain ⟨_, _, _, a4, -⟩ := hl h; simp [Exp.eval, a4]
  intro l₁ x xs h1 hx hxs hlen honly
  obtain ⟨a0, a7, a3, a4, a11, a12, a13, a2⟩ := hl h1
  clear h1 hl
  have hargs : argsOf (b (f + 7)) u = xs := by rw [hxs, ← hlen]; exact argsOf_apps xs x
  have honly' : ∀ a ∈ xs, OnlyAt b k r 2 d a := fun a ha j hj hc => honly a ha j hj (by rwa [hb])
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => m' = m ∧ l' 0 = f ∧ l' 2 = l 2 ∧ l' 7 = d ∧ l' 11 = q ∧ l' 8 < 2 ^ 40 ∧ l' 14 < 2 ^ 40 ∧
    ((ClassOk b q (l' 8, l' 14) ∧ b (f + 7) = b (typeCell b q (l' 8, l' 14) + 1)) → EndSays G.term b q (fun _ _ => True) w k r f)) ?_ ?_)))
  · refine wp_ite (fun h5 => ?_) fun h5 => ?_
    · simp only [Cnd.holds, Exp.eval, set, a13, show (13 : Nat) ≠ 8 by decide, ite_false] at h5
      refine wp_seq (wp_set (wp_seq (wp_need fun h6 => wp_seq (wp_set (wp_seq (wp_need fun h7 => wp_seq (wp_set (wp_seq (wp_set (wp_set ?_))))))))))
      simp only [Cnd.holds, Exp.eval, idxE, set, a0, a3, a7, a4, hb, f1 5 (by decide), Nat.reduceEqDiff, ite_true, ite_false, true_and] at h6 h7 ⊢
      obtain ⟨g1, g2, g3⟩ := h6
      have hv := (hI.terms _ _ hx).node
      obtain rfl : x = .bvar (d - 1 - b (f + 5)) := by
        cases hv <;> first | omega | skip
        rw [show idxOf (rd m .nd (l₁ 9)) = d - 1 - b (f + 5) from Eq.trans (by unfold idxOf; omega) (g3.trans (by omega))]
      have b5 := b32 (f + 5)
      rw [show (r + b (f + 5)) % 2 ^ 64 = r + b (f + 5) by omega] at h7 ⊢
      have bc := b32 (r + b (f + 5))
      have ec : classOf (b (r + b (f + 5))) = ((b (r + b (f + 5)) / 2 ^ 16 + 2 ^ 64 - 1) % 2 ^ 64, b (r + b (f + 5)) % 2 ^ 16) := by
        exact Prod.ext (by show b (r + b (f + 5)) / 2 ^ 16 - 1 = _; omega) rfl
      refine ⟨a2, a11, by omega, by omega, fun ⟨c1, c2⟩ => ?_⟩
      rw [← ec] at c1 c2
      simp only [EndSays, h5, hu', ← hd, hargs]
      exact ⟨g1, by omega, hxs, hlen, honly', c1, c2⟩
    · simp only [Cnd.holds, Exp.eval, set, a13, show (13 : Nat) ≠ 8 by decide, ite_false] at h5
      refine wp_seq (wp_need fun h6 => wp_seq (wp_set (wp_seq (wp_set ?_))))
      simp only [Cnd.holds, Exp.eval, set, a13, show (13 : Nat) ≠ 8 by decide, ite_false] at h6
      have b5 := b32 (f + 5); have b6 := b32 (f + 6); have b8 := b32 (f + 8)
      have b9 := b32 (b (f + 8) + 6)
      simp only [Exp.eval, set, a0, hb, f1 5 (by decide), f1 6 (by decide), Nat.reduceEqDiff, ite_true, ite_false]
      have e3 : ((b (f + 8) + 6) % 2 ^ 64) = b (f + 8) + 6 := by omega
      have e4 : (b (b (f + 8) + 6) + b (f + 6)) % 2 ^ 64 = b (b (f + 8) + 6) + b (f + 6) := by omega
      refine wp_lift N hI (s := d - w) (d := 0) ?_ ?_ ?_ rfl fun g t hg ht hg' => ?_
      · exact rd_lt _ _ _
      · have := (hI.terms _ _ hx).id
        simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false]; omega
      · simp only [Exp.eval, set, a7, a12, Nat.reduceEqDiff, ite_false]; omega
      simp only [Exp.eval, set, a0, hb, f1 8 (by decide), e3, e4, Nat.reduceEqDiff, ite_true, ite_false] at hg
      obtain rfl : x = t := by simpa [Exp.eval, set, hx] using ht
      simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
      have e5 : (b (f + 5) + 1) % 2 ^ 64 = b (f + 5) + 1 := by omega
      refine ⟨trivial, a0, a2, a7, a11, by omega, by omega, fun ⟨c1, c2⟩ => ?_⟩
      rw [e5] at c1 c2
      simp only [EndSays, h6, hu', ← hd, hargs]
      refine ⟨⟨?_, hlen, honly', c1, c2⟩, trivial⟩
      rw [hxs, hg', show d - w = k - w + b f by omega]
      simp [tmAt, hg]
  · rintro _ l₂ ⟨rfl, c0, c2, c7, c11, c8, c14, hE⟩
    refine wp_class hb (q := q) (g := l₂ 8) (s := l₂ 14) (k := b (f + 7)) ?_ ?_ ?_ ?_ c8 hq c14 fun a k1 k2 =>
      hQ _ (by simp [set, c2]) (by simp [set, c7, h7]) (hE ⟨k1, k2⟩)
    · intro l' h; simp [Exp.eval, h 11 (by decide), c11]
    · intro l' h; simp [Exp.eval, h 8 (by decide)]
    · intro l' h; simp [Exp.eval, h 14 (by decide)]
    · intro l' h; simp [Exp.eval, h 0 (by decide), c0, f1, hb]

variable [Stat B] [Need B] [Tabs B]

theorem FormSays.stays (T : Nat → Option Tree) (q w r f : Nat) (Γ : List Tree) (t : Tree) (p : Nat → Nat → Prop) :
    Stays B (FormSays B ps us I T b q p w r f Γ t) := fun hI X h =>
  ⟨fun j hj => PiOk.stays _ _ _ _ _ _ _ hI X (h.pis j hj), Meets.stays _ _ _ _ hI X h.last, h.kind⟩

theorem wp_back (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
    (hP : P .bstep = bstepP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {Γ Δ : List Tree} (h : In B ps us I b (Γ ++ Δ).reverse m G)
    {x : Nat} {d t s u : Exp} (hd : d.eval m l = (Γ ++ Δ).length) (ht : t.eval m l = Γ.length) {Q : Mem → Loc → Prop}
    (hQ : ∀ m', Ends B ps us I b m G Γ.reverse (fun _ _ => True) m' → Q m' (set l x Γ.length)) :
    wp P (fun _ => True) n (.call x .bstep ([#0, d, t, s, u])) Q m l := by
  refine wp_bstep T C hO hP hb hbS h (by rw [hd, List.length_reverse]) fun m' As' fs hd' E => ?_
  simp only [Exp.eval, ht] at hd'
  cases hd' with
  | eq _ _ _ _ _ h => omega
  | cut _ =>
    have ed : ((Γ ++ Δ).reverse).drop ((Γ ++ Δ).reverse.length - Γ.length) = Γ.reverse := by simp [Nat.add_comm]
    rw [ed] at E ⊢
    obtain ⟨G₃, S₃, i₃, -⟩ := E
    simpa using hQ m' ⟨G₃, S₃, i₃, trivial⟩

theorem wp_form (N : Naming) [CmpHost N B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
    (hP : P .bstep = bstepP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {Γ : List Tree} (h : In B ps us I b Γ.reverse m G)
    {f t r q w : Nat} (h0 : l 0 = f) (h1 : l 1 = t) (h2 : l 2 = Γ.length) (h4 : l 4 = r) (h5 : l 5 = q) (h6 : l 6 = w) (hw : w ≤ Γ.length)
    (hf : f < 2 ^ 32) (hr : r < 2 ^ 32) (hq : q < 2 ^ 32) :
    wp P (fun _ => True) n bformP (fun m' l' => l' 0 = Γ.length ∧ Ends B ps us I b m G Γ.reverse
      (FormSays B ps us I G.term b q (fun _ _ => True) w r f Γ (tmAt G.term t)) m') m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have hG : Γ.length < 2 ^ 24 := by
    obtain ⟨_, _, c, _⟩ := h.ctx
    have := c.lt; simp only [List.length_reverse, border] at this; omega
  have k1 := b32 (f + 1); have k0 := b32 f
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))
  refine wp_pis N T C hO hP hb hbS h (f := f) (t := t) (k := Γ.length) (r := r) ⟨by simp [set, h0], by simp [set, h1], by simp [set, h2],
    by simp [set, Exp.eval, h2], by simp [set, h4], fun _ _ => rfl⟩ (Nat.le_refl _) (by omega) (by omega) (by omega) ?_
  rintro m₁ l₁ ⟨G₁, S₁, i₁, c₁⟩ ⟨a0, a1, a2, a3, a4, hi⟩ a6 a7
  have a11 : l₁ 11 = q := by rw [hi 11 (by decide)]; simp [set, Exp.eval, h5]
  have a12 : l₁ 12 = w := by rw [hi 12 (by decide)]; simp [set, Exp.eval, h6]
  have T₁ := S₁.step.grow.ghost.term
  have f1 : ∀ i < 16, (f + i) % 2 ^ 64 = f + i := fun i hi => by omega
  refine wp_seq (wp_meet T C hO hP hb hbS i₁ (by simp [a7, domsAt_length]) ?_)
  rintro m₂ hs ⟨G₂, S₂, i₂, c₂⟩
  simp only [Exp.eval, a0, i₁.bs, f1 2 (by decide), f1 3 (by decide), T₁, a6] at hs c₂
  have T₂ := S₂.step.grow.ghost.term.trans T₁
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
  have hlt : Γ.length + b f < 2 ^ 24 := by
    obtain ⟨_, _, c, _⟩ := i₂.ctx
    have := c.lt; simp only [List.length_reverse, List.length_append, domsAt_length, border] at this; omega
  refine wp_seq (wp_set (wp_seq (wp_end N i₂.inv i₂.bs (f := f) (d := Γ.length + b f) (k := Γ.length) (r := r) (q := q) (w := w) (by simp [set, a0]) (by simp [set, a7])
    (by simp [set, a3]) (by simp [set, a4]) (by simp [set, a11]) (by simp [set, a12]) (by simp [set, Exp.eval, a0, f1, i₂.bs]) rfl hw (by omega) hf hr hq
    (T₂ ▸ hu) fun l₂ e2 e7 hE => ?_)))
  rw [T₂] at hE
  have e2 : l₂ 2 = Γ.length := by rw [e2]; simp [set, a2]
  have e7 : l₂ 7 = Γ.length + b f := by rw [e7]; simp [set, a7]
  refine wp_back T C hO hP hb hbS i₂ (by simp [Exp.eval, e7, domsAt_length]) (by simp [Exp.eval, e2]) ?_
  rintro m₃ ⟨G₃, S₃, i₃, -⟩
  refine ⟨by simp [set], G₃, (S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)).trans S₃ (Nat.le_refl _) (Nat.le_refl _), i₃, ?_⟩
  exact FormSays.stays _ _ _ _ _ _ _ _ i₂.inv S₃ ⟨fun j hj => PiOk.stays _ _ _ _ _ _ _ i₁.inv S₂ (c₁ j hj), c₂, hE⟩

end Soulgem.R.Blk
