module

public import Soulgem.Checker.Recursors.RuleKOk

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {Y : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}

def succs : Nat → Tree → Tree
  | 0, t => t
  | k + 1, t => succs k (.app (.const `Nat.succ []) t)

omit [Tabs B] in
theorem succs_red {w : World B} {a b : Tree} (h : w.Red a b) (k : Nat) : w.Red (succs k a) (succs k b) := by
  induction k generalizing a b with
  | zero => exact h
  | succ k ih => exact ih ((World.Red.refl _).app h)

omit [Tabs B] in
theorem succs_good {w : World B} {a : Tree} (k : Nat) (h : w.Good (succs k a)) : w.Good a := by
  induction k generalizing a with
  | zero => exact h
  | succ k ih => exact (World.Good.app (ih h)).2

def Peel (B : Judge Φ) (m : Mem) (G : Ghost) (v u k : Nat) : Prop :=
  Is m u ∧ ∀ (w : Named B) s, Fill m G w v s → w.Good s → ∃ t, Fill m G w u t ∧ w.Red s (succs k t)

omit [Tabs B] in
theorem Peel.fwd {v u k : Nat} (h : Peel B m G v u k) (V : Vals m G) (hv : Is m v) (K : Grow m G m' G') : Peel B m' G' v u k :=
  ⟨K.is h.1, fun w s hs hg => let ⟨t, ht, r⟩ := h.2 w s (hs.back K V hv) hg; ⟨t, ht.fwd K V h.1, r⟩⟩

theorem Peel.via {v u u' k : Nat} (h : Peel B m G v u k) (V : Vals m G) (hv : Is m v) (K : Grow m G m' G')
    (o : Ok (B := B) m' G' (Of m' G' u) u') : Peel B m' G' v u' k := by
  refine ⟨o.1, fun w s hs hg => ?_⟩
  obtain ⟨t, ht, r⟩ := (h.fwd V hv K).2 w s hs hg
  obtain ⟨t', ht', r'⟩ := o.2 w t ht (succs_good k (r.good hg))
  exact ⟨t', ht', r.trans (succs_red r' k)⟩

theorem numof_ok (hw : ∀ j < n, FormSpec B (prog Y) j .whnf (fun v sp => [v, sp]) True) (hm : ∀ j < n, ConSpec B (prog Y) j .mkcapp False)
    (hd : ∀ m G l, Inv m G B → l 1 ≤ 2 ^ 31 → wp (prog Y) (fun _ => True) n deep (fun m' l' => ∃ G', Step m G B m' G' (l 1) ∧ l' 0 = l 0 ∧ l' 1 = l 1) m l)
    (hY : prog Y .numof = numofP) : NumofSpec B (prog Y) n := by
  intro m G v sp hI hv hsp
  unfold Runs; rw [hY]
  refine wp_seq (wp_mono (Q' := fun m₀ l₀ => ∃ G₀, Step m G B m₀ G₀ sp ∧ l₀ 0 = v ∧ l₀ 1 = sp)
    (wp_when (fun _ => hd m G _ hI hsp) fun _ => ⟨G, .refl hI _, rfl, rfl⟩) ?_)
  rintro m₀ l₀ ⟨G₀, S₀, i0, i1⟩
  refine wp_seq (call_of (R := fun m' r => ∃ G', Step m₀ G₀ B m' G' sp ∧ Ok (B := B) m' G' (Of m' G' v) r) (fun j hj => ?_) ?_)
  · simp only [List.map_cons, List.map_nil, Exp.eval, i0, i1]
    exact wp_mono (hw j hj m₀ G₀ v sp S₀.inv (S₀.grow.is hv) trivial hsp) fun _ _ ⟨G', S, o⟩ => ⟨G', S, (o (.inl trivial)).1⟩
  rintro m₁ u ⟨G₁, S₁, o₁⟩
  replace S₁ := S₀.trans S₁ (Nat.le_refl _)
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₂ l₂ => ∃ G₂, Step m G B m₂ G₂ sp ∧ l₂ 0 = v ∧ l₂ 1 = sp ∧
    Peel B m₂ G₂ v (l₂ 2) (l₂ 3) ∧ (l₂ 3 ≠ 0 → l₂ 6 < 2 ^ 32 ∧ G₂.con (l₂ 6) 0 = some (`Nat.succ, [])) ∧ l₂ 3 ≤ 2 ^ 30) ?_ ?_)))
  · refine wp_loop (fun m₂ l₂ => ∃ G₂, Step m G B m₂ G₂ sp ∧ l₂ 0 = v ∧ l₂ 1 = sp ∧
      Peel B m₂ G₂ v (l₂ 2) (l₂ 3) ∧ (l₂ 3 ≠ 0 → l₂ 6 < 2 ^ 32 ∧ G₂.con (l₂ 6) 0 = some (`Nat.succ, [])) ∧ l₂ 3 ≤ 2 ^ 30) ?_ ?_ fun _ _ h _ => h
    · exact ⟨G₁, S₁, i0, i1, o₁, fun h => absurd rfl h, Nat.zero_le _⟩
    rintro k hk m₂ l₂ ⟨G₂, S₂, l0, l1, p, -, -⟩ ⟨h1, h2, h3, h4⟩
    generalize hu : l₂ 2 = u at *
    have h1 : kind m₂ u = 8 := by simp only [rkindE, Cnd.holds, Exp.eval, hu] at h1; exact h1
    have h2 : rd m₂ .va u = rd m₂ .gl 7 := by simpa only [Cnd.holds, Exp.eval, hu] using h2
    have h3 : rd m₂ .vb u = 0 := by simpa only [Cnd.holds, Exp.eval, hu] using h3
    have h4 : cnt m₂ u = 1 := by simp only [rcntE, Cnd.holds, Exp.eval, hu] at h4; exact h4
    refine wp_seq (wp_need fun h30 => wp_seq (wp_set (wp_seq ?_)))
    have h30 : l₂ 3 < 2 ^ 30 := h30.1
    rw [show (L .va &2 : Exp).eval m₂ l₂ = rd m₂ .va u by simp only [Exp.eval, hu]]
    have V := S₂.inv.vals u p.1
    have hcon : G₂.con (rd m₂ .va u) 0 = some (`Nat.succ, []) := by
      cases V.shape with
      | @capp x _ h =>
        rw [h3] at h
        obtain ⟨c, us⟩ := x
        obtain rfl := S₂.inv.lits.2.1 c (h2 ▸ S₂.inv.con _ _ _ _ h)
        obtain rfl := S₂.inv.lits.2.2 _ _ _ h
        exact h
      | _ => omega
    have ha : arg m₂ u 0 = rd m₂ .vc u := by rw [arg, ite_eq_left h4]
    have ia : Is m₂ (rd m₂ .vc u) := ha ▸ (V.args 0 (by omega)).1
    have p' : Peel B m₂ G₂ v (rd m₂ .vc u) (l₂ 3 + 1) := by
      refine ⟨ia, fun w s hs hg => ?_⟩
      obtain ⟨t, ht, r⟩ := p.2 w s hs hg
      cases ht with
      | @capp _ c us as d1 d2 d3 d4 =>
        rw [h3, hcon] at d2
        cases d2
        rw [h4] at d3
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp d3
        exact ⟨a, ha ▸ d4 0 (by simp), r⟩
      | blank h | leaf _ h | var h | clo _ h | happ _ h | proj h => omega
    refine call_of (R := fun m' r => ∃ G', Step m₂ G₂ B m' G' sp ∧ Ok (B := B) m' G' (Of m' G' (rd m₂ .vc u)) r) (fun j hj => ?_) ?_
    · simp only [List.map_cons, List.map_nil, Exp.eval, set, Nat.reduceEqDiff, ite_false, hu, l1]
      exact wp_mono (hw j (by omega) m₂ G₂ _ sp S₂.inv ia trivial hsp) fun _ _ ⟨G', S, o⟩ => ⟨G', S, (o (.inl trivial)).1⟩
    rintro m₃ r ⟨G₃, S₃, o₃⟩
    have e : (&3 ⊞ #1 : Exp).eval m₃ (set (set l₂ 6 (rd m₂ .va u)) 2 r) = l₂ 3 + 1 := by
      simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false]; omega
    refine wp_set ⟨G₃, S₂.trans S₃ (Nat.le_refl _), l0, l1, ?_, fun _ => ⟨rd_lt m₂ .va u, S₃.grow.ghost.con hcon⟩, ?_⟩
    on_goal 2 =>
      show (&3 ⊞ #1 : Exp).eval m₃ (set (set l₂ 6 (rd m₂ .va u)) 2 r) ≤ 2 ^ 30
      rw [e]; omega
    show Peel B m₃ G₃ v r ((&3 ⊞ #1 : Exp).eval m₃ (set (set l₂ 6 (rd m₂ .va u)) 2 r))
    rw [e]
    exact p'.via S₂.inv.vals (S₂.grow.is hv) S₃.grow o₃
  rintro m₂ l₂ ⟨G₂, S₂, l0, l1, p, hc, h30⟩
  refine wp_ite (fun _ => ?_) fun _ => wp_set ⟨G₂, S₂, fun h => absurd rfl h⟩
  have fin : ∀ {m₃ : Mem} {l₃ : Loc} {G₃}, Step m G B m₃ G₃ sp → Peel B m₃ G₃ v (l₃ 2) 0 →
      wp (prog Y) (fun _ => True) n (0 ≔ &2) (fun m' l => ∃ G', Step m G B m' G' sp ∧ (l 0 ≠ 0 → Ok (B := B) m' G' (Of m' G' v) (l 0))) m₃ l₃ :=
    fun S p => wp_set ⟨_, S, fun _ => p⟩
  refine wp_seq (wp_when (fun h0 => ?_) fun h0 => fin S₂ (by
    have h0 : l₂ 3 = 0 := Decidable.not_not.mp h0
    rwa [h0] at p))
  obtain ⟨h6, hcon⟩ := hc h0
  have hvsp := S₂.inv.vsp
  refine wp_seq (wp_set (wp_seq (wp_need fun h31 => wp_seq (wp_store (wp_seq ?_)))))
  have h31 : (vsp m₂ + 1) % 2 ^ 64 < 2 ^ 31 := h31
  have h31' : vsp m₂ + 1 < 2 ^ 31 := by omega
  have e : (&4 ⊞ #1 : Exp).eval m₂ (set l₂ 4 ((C 3).eval m₂ l₂)) = vsp m₂ + 1 := by
    show (vsp m₂ + 1) % 2 ^ 64 = _; omega
  rw [e]
  have U := up_start (F := sp) S₂.inv h31'
  have p := p.fwd S₂.inv.vals (S₂.grow.is hv) U.grow
  show wp _ _ _ _ _ (wr m₂ .gl 3 (vsp m₂ + 1)) _
  generalize wr m₂ .gl 3 (vsp m₂ + 1) = m₃ at *
  refine wp_mono (Q' := fun m₄ l₄ => ∃ G₄, Up m₂ G₂ B m₄ G₄ sp 1 ∧ l₄ 4 = vsp m₂ ∧ Peel B m₄ G₄ v (l₄ 2) 0) (wp_loop
    (fun m₄ l₄ => ∃ G₄, Up m₂ G₂ B m₄ G₄ sp 1 ∧ l₄ 4 = vsp m₂ ∧ Peel B m₄ G₄ v (l₄ 2) (l₄ 3) ∧ l₄ 6 = l₂ 6 ∧ l₄ 3 < 2 ^ 64)
    ⟨G₂, U, rfl, p, rfl, ?_⟩ ?_ ?_) ?_
  · show l₂ 3 < 2 ^ 64
    omega
  · rintro k hk m₄ l₄ ⟨G₄, U₄, l4, p, l6, h64⟩ h0
    have h0 : l₄ 3 ≠ 0 := h0
    have iv₄ := U₄.grow.is (S₂.grow.is hv)
    refine wp_seq (wp_store ?_)
    simp only [Exp.eval, l4]
    obtain ⟨U₅, K₅⟩ := U₄.store (j := 0) (v := l₄ 2) (by omega)
    rw [Nat.add_zero] at U₅ K₅
    have p := p.fwd U₄.inv.vals iv₄ K₅
    have st : rd (wr m₄ .st (vsp m₂) (l₄ 2)) .st (vsp m₂) = l₄ 2 := by
      rw [rd_wr_same]; exact Nat.mod_eq_of_lt (Nat.lt_trans (U₅.inv.is_lt p.1) (by decide))
    have iv₅ := K₅.is iv₄
    generalize wr m₄ .st (vsp m₂) (l₄ 2) = m₅ at *
    have cell : ∀ j < 1, Is m₅ (rd m₅ .st (vsp m₂ + j)) ∨
        rd m₅ .st (vsp m₂ + j) = 0 ∧ rd m₅ .pr (rd m₅ .ci (l₂ 6)) ≠ 0 ∧ marked m₅ (l₂ 6) j := fun j hj => .inl <| by
      obtain rfl : j = 0 := by omega
      rw [Nat.add_zero, st]; exact p.1
    refine wp_seq (call_of (R := fun m' r => ∃ G', (∀ F, StepBut B m₅ G₄ (vsp m₂) 1 m' G' F) ∧
      Ok (B := B) m' G' (Ap m' G' (fun _ f => f = .const `Nat.succ []) (vec m₅ (vsp m₂) 1)) r) (fun j hj => ?_) ?_)
    · simp only [List.map_cons, List.map_nil, Exp.eval, l4, l6]
      exact wp_mono (hm j (by omega) m₅ G₄ (l₂ 6) 0 (vsp m₂) 1 `Nat.succ [] U₅.inv (U₅.grow.ghost.con hcon) h6 (by decide) (by omega)
        (.inl (by rw [U₅.vsp])) cell)
        fun _ _ ⟨G', S, h⟩ => ⟨G', S, (h.resolve_left fun h => h.2.1).2⟩
    rintro m₆ r ⟨G₆, S₆, o⟩
    have K₆ := (S₆ sp).grow
    have p := p.fwd U₅.inv.vals iv₅ K₆
    obtain ⟨q, hq, e3⟩ : ∃ q, (&3 ⊟ #1 : Exp).eval m₆ (set l₄ 2 r) = q ∧ q + 1 = l₄ 3 :=
      ⟨_, rfl, by simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false]; omega⟩
    have iu : l₄ 2 ≠ 0 := Nat.pos_iff_ne_zero.mp p.1.1
    refine wp_set ?_
    rw [hq]
    refine ⟨G₆, U₅.but (S₆ sp) (Nat.le_refl _), l4, ?_, l6, show q < 2 ^ 64 by omega⟩
    show Peel B m₆ G₆ v r q
    refine ⟨o.1, fun w s hs hg => ?_⟩
    obtain ⟨t, ht, r₁⟩ := p.2 w s hs hg
    rw [← e3] at r₁
    obtain ⟨t', ht', r₂⟩ := o.2 w (.app (.const `Nat.succ []) t) ⟨_, [t], rfl, .cons ⟨ht.closed, .inr (by
      show Fill m₆ G₆ w (rd m₅ .st (vsp m₂)) t; rw [st]; exact ht)⟩ .nil, rfl⟩ (succs_good q (r₁.good hg))
    exact ⟨t', ht', r₁.trans (succs_red r₂ q)⟩
  · rintro m₄ l₄ ⟨G₄, U₄, l4, p, -, -⟩ h0
    have h0 : l₄ 3 = 0 := Decidable.not_not.mp h0
    rw [h0] at p
    exact ⟨G₄, U₄, l4, p⟩
  rintro m₄ l₄ ⟨G₄, U₄, l4, p⟩
  refine wp_store ?_
  simp only [Exp.eval, l4]
  obtain ⟨S₄, K₄⟩ := U₄.end S₂.inv
  exact fin (S₂.trans S₄ (Nat.le_refl _)) (p.fwd U₄.inv.vals (U₄.grow.is (S₂.grow.is hv)) K₄)

end Soulgem.R
