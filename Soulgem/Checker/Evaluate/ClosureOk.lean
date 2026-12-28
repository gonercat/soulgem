module

public import Soulgem.Checker.Evaluate.FrameOk
public import Soulgem.Checker.Evaluate.WsetOk
public import Soulgem.Checker.Evaluate.VarsOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}

theorem span_ge (t : Nat) : 32 ≤ span m t := by unfold span; split <;> omega

theorem span_lt {t s : Nat} (h : span m t = s) : s < 2 ^ 17 := by
  rw [← h]; unfold span; split <;> [(rw [rng_wide ‹_›]; omega); omega]

theorem closure_make (hi : InternSpec B (prog X) n) {k t c I I' : Nat} {tt : Tree} {E : Nat → Nat}
    (hI : Inv m G B) (ht : G.term t = some tt) (hk : k = 6 ∨ k = 7) (hc : c < 4096)
    (rb : ∀ i, tt.reads i → varsBelow tt i < c ∧ rd m .st (vsp m + varsBelow tt i) = E i)
    (is : ∀ j < c, Is m (rd m .st (vsp m + j)))
    (h32 : I' < 2 ^ 32) (lev : ∃ x x', G.inst I = some x ∧ G.inst I' = some x' ∧
      tt.instL x.1 x.2 = tt.instL x'.1 x'.2) :
    Runs (prog X) n .intern [k * 2 ^ 28 + c * 2 ^ 16, t, I', vsp m, c] m fun m' r => ∃ G',
      (∀ F, Step m G B m' G' F) ∧ Ok (B := B) m' G' (Cl m' G' tt E I) r ∧ kind m' r = k ∧
        ∀ (w : Named B) s, Fill m' G' w r s → Cl m' G' tt E I w s := by
  obtain ⟨x, x', h1, h2, h3⟩ := lev
  have hd : (k * 2 ^ 28 + c * 2 ^ 16) / 2 ^ 28 = k := by omega
  have T := (hI.terms t tt ht).id
  refine wp_mono (hi m G _ t I' (vsp m) c hI (by omega) (by omega) (by omega) (by omega) h32 hI.vsp
    is fun m' v K a1 a2 a3 a4 _ a5 => ?_) ?_
  · refine .clo (by omega) (by rw [a3]; exact ht) (by rw [a4]; exact h2) fun i h => ?_
    rw [a2]; exact (rb i h).1
  · rintro m' l' ⟨G', S, b1, b2, b3, b4, b5, b6, -⟩
    have K := (S 0).grow
    refine ⟨G', S, ⟨b1, fun w s hs _ => ⟨s, ?_, .refl s⟩⟩, b2.trans hd, fun w s hs => ?_⟩
    rotate_left
    · cases hs with
      | clo ρ _ c1 c2 c3 c4 =>
        rw [b4, K.ghost.term, ht] at c1; cases c1
        rw [b5, K.ghost.inst h2] at c2; cases c2
        refine ⟨x.1, x.2, ρ, K.ghost.inst h1, c3, fun i h => ?_, by rw [h3]⟩
        have := c4 i h
        rwa [cap, b6 _ (rb i h).1, (rb i h).2] at this
      | _ => omega
    obtain ⟨ps, us, ρ, c1, c2, c3, rfl⟩ := hs
    cases (K.ghost.inst h1).symm.trans c1
    rw [h3]
    refine .clo ρ (by omega) (by rw [b4, K.ghost.term]; exact ht) (by rw [b5]; exact K.ghost.inst h2) c2
      fun i h => ?_
    rw [cap, b6 _ (rb i h).1, (rb i h).2]; exact c3 i h

def Collected (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (tt : Tree) (E : Nat → Nat) (l₀ : Loc) (p : Nat) (m' : Mem) (l : Loc) :
    Prop :=
  (∀ F, Step m G B m' G F) ∧ (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) ∧
    (∀ y, y ≠ 5 → y ≠ 6 → y ≠ 10 → y ≠ 11 → l y = l₀ y) ∧ l 6 = varsBelow tt p ∧
    ∀ i < p, tt.reads i → rd m' .st (vsp m + varsBelow tt i) = E i

theorem Collected.gap {tt : Tree} {E : Nat → Nat} {l₀ : Loc} (p q : Nat) (m' : Mem) (l : Loc) (h : p ≤ q)
    (hn : ∀ i, p ≤ i → i < q → ¬ tt.reads i) (c : Collected B m G tt E l₀ p m' l) : Collected B m G tt E l₀ q m' l :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1.trans (varsBelow_gap h hn).symm, fun i hi hr =>
    c.2.2.2.2 i (by by_contra h'; exact hn i (by omega) hi hr) hr⟩

theorem Collected.free {tt : Tree} {E : Nat → Nat} {l₀ : Loc} (p : Nat) (m' : Mem) (l : Loc) (y v : Nat)
    (hy : y = 5 ∨ y = 10 ∨ y = 11) (c : Collected B m G tt E l₀ p m' l) : Collected B m G tt E l₀ p m' (set l y v) :=
  ⟨c.1, c.2.1, fun x h1 h2 h3 h4 => by rw [set, ite_eq_right (by omega)]; exact c.2.2.1 x h1 h2 h3 h4,
    by rw [set, ite_eq_right (by omega)]; exact c.2.2.2.1, c.2.2.2.2⟩

theorem closure_put (hI : Inv m G B) {tt : Tree} {F I c : Nat} {E : Nat → Nat} (hf : Frame m G F tt.reads E I) (hF : F ≤ 2 ^ 31)
    {l₀ l : Loc} (h2 : l₀ 2 = F) (h7 : l₀ 7 = vsp m) {e : Exp} (he : e.eval m' l = c) (hc : c < 2 ^ 20) (hr : tt.reads c)
    (h : Collected B m G tt E l₀ c m' l) : wp (prog X) (fun _ => True) n (closureP.put e)
      (fun m₂ l₂ => Collected B m G tt E l₀ (c + 1) m₂ l₂ ∧ l₂ 5 = l 5 ∧ l₂ 11 = l 11 ∧ l₂ 10 = l 10) m' l := by
  obtain ⟨S, q, hl, h6, hst⟩ := h
  obtain ⟨b1, b2, b3, -⟩ := hf.var _ hr
  have hv := hI.vsp
  have pc := varsBelow_le tt c
  have eF : ((F + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - c) % 2 ^ 64 = F - 1 - c := by omega
  have eS : (vsp m + varsBelow tt c) % 2 ^ 64 = vsp m + varsBelow tt c := by omega
  have e6 : (varsBelow tt c + 1) % 2 ^ 64 = varsBelow tt c + 1 := by omega
  refine wp_seq (wp_store (wp_set ?_))
  evloc [he, hl 2 (by decide) (by decide) (by decide) (by decide), h2,
    hl 7 (by decide) (by decide) (by decide) (by decide), h7, h6, eF, eS, e6, q .cx (by decide), b2]
  refine ⟨⟨fun F => (S F).trans (st_step (S 0).inv (by rw [(S 0).vsp]; omega) (by omega)) (Nat.le_refl _),
    fun x hx i => by rw [rd_wr, ite_eq_right (by simp [hx])]; exact q x hx i,
    fun y h1 h2 h3 h4 => by rw [set, ite_eq_right h2]; exact hl y h1 h2 h3 h4, ((varsBelow_succ tt c).1 hr).symm,
    fun i hi h => ?_⟩, trivial, trivial, trivial⟩
  by_cases e : i = c
  · subst e; rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (hI.is_lt b3) (by decide))
  · have := varsBelow_lt (show i < c by omega) h
    rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact hst i (by omega) h

theorem closure_ok (hi : ∀ j < n, InternSpec B (prog X) j) :
    ClosureSpec B (prog X) n := by
  intro m G k t tt F I E hI ht hk hf hF hI32
  have T := hI.terms t tt ht
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => l' 6 < 4096 ∧
    l' 7 = vsp m ∧ l' 0 = k ∧ l' 1 = t ∧ l' 3 = I ∧ l' 4 = rd m .mk t ∧ (∀ F, Step m G B m' G F) ∧
    (∀ i, tt.reads i → varsBelow tt i < l' 6 ∧ rd m' .st (vsp m + varsBelow tt i) = E i) ∧
    ∀ j < l' 6, Is m' (rd m' .st (vsp m + j))) ?_ ?_)))))))
  · generalize hl : set (set (set _ 4 _) 6 _) 7 _ = l
    obtain ⟨l0, l1, l2, l3, l4, l6, l7⟩ : l 0 = k ∧ l 1 = t ∧ l 2 = F ∧ l 3 = I ∧ l 4 = rd m .mk t ∧ l 6 = 0 ∧
        l 7 = vsp m := by subst hl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have fin : ∀ {m₁ m' l₀ l' p}, (∀ F, Step m G B m₁ G F) → Collected B m₁ G tt E l₀ p m' l' → (∀ i, tt.reads i → i < p) →
        (∀ y < 8, l₀ y = l y) → l' 6 < 4096 → l' 6 < 4096 ∧ l' 7 = vsp m ∧ l' 0 = k ∧ l' 1 = t ∧ l' 3 = I ∧
          l' 4 = rd m .mk t ∧ (∀ F, Step m G B m' G F) ∧
          (∀ i, tt.reads i → varsBelow tt i < l' 6 ∧ rd m' .st (vsp m + varsBelow tt i) = E i) ∧
          ∀ j < l' 6, Is m' (rd m' .st (vsp m + j)) := by
      rintro m₁ m' l₀ l' p S₁ ⟨S, -, e, e6, hst⟩ hp h0 h6
      have g := fun y (h : y < 8) (h5 : y ≠ 5) (h6 : y ≠ 6) => (e y h5 h6 (by omega) (by omega)).trans (h0 y h)
      rw [(S₁ 0).vsp] at hst
      refine ⟨h6, (g 7 (by decide) (by decide) (by decide)).trans l7, (g 0 (by decide) (by decide) (by decide)).trans l0,
        (g 1 (by decide) (by decide) (by decide)).trans l1, (g 3 (by decide) (by decide) (by decide)).trans l3,
        (g 4 (by decide) (by decide) (by decide)).trans l4, fun F => (S₁ F).trans (S F) (Nat.le_refl _),
        fun i hr => ⟨e6 ▸ varsBelow_lt (hp i hr) hr, hst i (hp i hr) hr⟩, fun j hj => ?_⟩
      obtain ⟨i, h1, h2, h3⟩ := varsBelow_onto tt (e6 ▸ hj)
      rw [← h3, hst i h1 h2]; exact (S 0).grow.is ((S₁ 0).grow.is (hf.is i h2))
    refine wp_ite (fun hw => ?_) fun hw => ?_ <;> evloc [wideE, l4] at hw
    · have hw := wide_iff.mp hw
      refine wp_seq (call_eq (fun j _ => wset_ok m G t tt hI ht) (by evloc [l1]) ?_)
      rintro m₁ a ⟨I₁, S₁, hp⟩
      have K₁ := S₁.step hI I₁
      have emk : ∀ {i}, rd m₁ .mk i = rd m .mk i := S₁.same .mk (by decide) _
      have hs := fun j (hj : j < setLen m₁ t) => (hp (by rw [emk]; exact hw)).word hj
      have hfr := (hp (by rw [emk]; exact hw)).1
      have ff := setEnd_lt m₁
      refine wp_seq (wp_set ?_)
      generalize hl₁ : set (set l 8 a) 9 _ = l₁
      have h9 : l₁ 9 = setLen m₁ t := by
        subst hl₁; simp only [set, ite_true]
        exact lenE_eval (by evloc [l4, emk]) (by rw [emk]; exact hw)
      have h8 : l₁ 8 = a := by subst hl₁; rfl
      have hy : ∀ y < 8, l₁ y = l y := fun y h => by subst hl₁; simp only [set, show y ≠ 8 ∧ y ≠ 9 by omega, ite_false]
      refine wp_seq (wp_words (tt := tt) (J := Collected B m₁ G tt E l₁) (A := a) (N := setLen m₁ t) (by decide) (by omega)
        (setLen_le t) (fun p m' l' c => ⟨(c.2.2.1 8 (by decide) (by decide) (by decide) (by decide)).trans h8,
          (c.2.2.1 9 (by decide) (by decide) (by decide) (by decide)).trans h9, fun i hi => by
            rw [wordAt_congr (c.2.1 .xw (by decide))]; exact hs i hi⟩) Collected.gap
        (fun p m' l' v c => ⟨c.free _ _ _ _ _ (.inl rfl), c.free _ _ _ _ _ (.inr (.inr rfl)), c.free _ _ _ _ _ (.inr (.inl rfl))⟩)
        (fun k _ y c m' l' h1 h2 h3 h4 h5 h6 h7 => ?_) ?_ fun m' l' c => ?_)
      · have := setLen_le (m := m₁) t
        exact closure_put I₁ (hf.step (K₁ F)) hF ((hy 2 (by decide)).trans l2)
          (((hy 7 (by decide)).trans l7).trans (K₁ 0).vsp.symm) (by evloc [h2, h4]; omega) (by omega) h6 h7
      · exact ⟨.refl I₁, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ((hy 6 (by decide)).trans l6).trans (by simp [varsBelow]),
          fun i h => absurd h (Nat.not_lt_zero _)⟩
      · refine wp_need fun h => fin K₁ c (fun i hr => ?_) hy h
        have := (T.wide hw i hr).1
        have : setLen m₁ t = rng m t / 64 + 1 := S₁.len t
        omega
    · have hm := T.mask (by simpa using mt wide_iff.mpr hw)
      refine wp_seq (wp_set (wp_bits (V := tt.reads) (J := Collected B m G tt E l) (b := 0) (W := rd m .mk t % 2 ^ 30)
        ⟨by omega, fun i _ => ?_⟩ Collected.gap (fun p m' l' v c => c.free _ _ _ _ _ (.inl rfl))
        (fun k _ c m' l' h1 h2 h3 h4 h5 => ?_) (Collected.free _ _ _ _ _ (.inl rfl) ⟨.refl hI, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
          l6.trans (by simp [varsBelow]), fun i h => absurd h (Nat.not_lt_zero _)⟩) ?_ fun m' l' c => ?_))
      · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff, Nat.zero_add, hm]
      · exact wp_mono (closure_put hI hf hF l2 l7 (by evloc [h2, Nat.zero_add]) (by omega) h4 h5)
          fun _ _ h => ⟨h.1, h.2.1⟩
      · evloc [l4]
      · refine fin (.refl hI) c (fun i hr => by have := ((hm i).mp hr).1; omega) (fun _ _ => rfl) ?_
        rw [c.2.2.2.1, varsBelow_gap (i := 30) (by decide) fun i h1 _ hr => by have := ((hm i).mp hr).1; omega]
        exact Nat.lt_of_le_of_lt (varsBelow_le _ _) (by decide)
  rintro m' l' ⟨c10, e7, e0, e1, e3, e4, S, rb, is⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hf.inst hI)
  have K := (S 0).grow
  have go : ∀ l'' I', l'' 0 = k → l'' 1 = t → l'' 3 = I' → l'' 6 = l' 6 → l'' 7 = vsp m → I' < 2 ^ 32 →
      (∃ x', G.inst I' = some x' ∧ tt.instL x.1 x.2 = tt.instL x'.1 x'.2) →
      wp (prog X) (fun _ => True) n (.call 0 .intern [.shl 28 &0 ⊞ .shl 16 &6, &1, &3, &7, &6])
        (fun m₂ l => ∃ G', (∀ F, Step m G B m₂ G' F) ∧ Ok (B := B) m₂ G' (Cl m₂ G' tt E I) (l 0) ∧
          kind m₂ (l 0) = k ∧ ∀ (w : Named B) s, Fill m₂ G' w (l 0) s → Cl m₂ G' tt E I w s) m' l'' := by
    intro l'' I' g0 g1 g3 g6 g7 h32 ⟨x', hx', he⟩
    refine call_of (R := fun m₂ r => ∃ G', (∀ F, Step m' G B m₂ G' F) ∧
      Ok (B := B) m₂ G' (Cl m₂ G' tt E I) r ∧ kind m₂ r = k ∧ ∀ (w : Named B) s, Fill m₂ G' w r s → Cl m₂ G' tt E I w s) (fun j hj => ?_) fun m₂ r ⟨G', S', h⟩ =>
        ⟨G', fun F => (S F).trans (S' F) (Nat.le_refl _), by simpa only [set, ite_true] using h⟩
    have hd : (k * 2 ^ 28 % 2 ^ 64 + l' 6 * 2 ^ 16 % 2 ^ 64) % 2 ^ 64 = k * 2 ^ 28 + l' 6 * 2 ^ 16 := by
      omega
    have := closure_make (hi j hj) (S 0).inv ht hk c10 (by rw [(S 0).vsp]; exact rb)
      (by rw [(S 0).vsp]; exact is) h32 ⟨x, x', hx, hx', he⟩
    rw [(S 0).vsp] at this
    evloc [g0, g1, g3, g6, g7, hd]
    exact this
  refine wp_seq (wp_when (fun h => wp_set ?_) fun h => ?_)
  · evloc [e4] at h
    obtain ⟨E₁, h1⟩ := hI.epoch
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (hI.hist _ _ h1).2.2
    exact go (set l' 3 1) 1 e0 e1 rfl rfl e7 (by decide) ⟨x', hx', by rw [T.plain h, T.plain h]⟩
  · exact go _ I e0 e1 e3 rfl e7 hI32 ⟨x, hx, rfl⟩

theorem arg_eval {l : Loc} {n c i x v : Nat} {Q : Mem → Loc → Prop} {k : Nat} (h1 : l n = cnt m v)
    (h2 : l c = rd m .vc v) (hs : rd m .vc v + l i < 2 ^ 64) (hQ : Q m (set l x (arg m v (l i)))) :
    wp (prog X) (fun _ => True) k (ifArg (.var n) (.var c) (.var i) x) Q m l := by
  refine wp_ite (fun h => wp_set ?_) fun h => wp_set ?_ <;>
    evloc [h1] at h
  · rw [arg, ite_eq_left h] at hQ; simpa only [Exp.eval, h2] using hQ
  · rw [arg, ite_eq_right h] at hQ; simpa only [Exp.eval, h2, Nat.mod_eq_of_lt hs] using hQ

theorem arg_lt (v j : Nat) : arg m v j < 2 ^ 32 := by unfold arg; split <;> exact rd_lt m _ _

theorem arg_congr {u : Nat} (h1 : rd m' .vh u = rd m .vh u) (h2 : rd m' .vc u = rd m .vc u)
    (h3 : ∀ i, rd m' .av i = rd m .av i) (j : Nat) : arg m' u j = arg m u j := by
  unfold arg cnt; rw [h1, h2, h3]

theorem core_step (hI : Inv m G B) {v : Nat} (hv : Is m v) (hk : kind m v ≠ 2) {r : Nat}
    (hr : r = span m (rd m .va v)) (hs : ser m + r < 2 ^ 32)
    (hi : (G.inst (rd m .vb v)).isSome) (hm' : m' = wr (wr m .gl 2 (ser m + r)) .vm v (ser m + 1)) :
    ∃ G', (∀ F, Step m G B m' G' F) ∧ epoch m < rd m' .vm v := by
  have hs : rd m .gl 2 + r < 2 ^ 32 := hs
  have v31 := hI.is_lt hv
  have r32 : 32 ≤ r := hr ▸ span_ge _
  have q : ∀ c, c ∉ [Col.gl, .vm] → ∀ i, rd m' c i = rd m c i := by
    subst hm'; intro c hc j; simp only [List.mem_cons, not_or] at hc; simp [rd_wr, hc]
  have g : ∀ i < 2 ^ 32, i ≠ 2 → rd m' .gl i = rd m .gl i := by
    subst hm'; intro i h1 h2; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and]
    rw [ite_eq_right (by omega)]
  have g2 : rd m' .gl 2 = rd m .gl 2 + r := by
    subst hm'; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and, ite_true, Col.size]
    exact Nat.mod_eq_of_lt (by omega)
  have gv : rd m' .vm v = ser m + 1 := by
    subst hm'; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and, ite_true, Col.size]
    exact Nat.mod_eq_of_lt (by omega)
  have go : ∀ u, Is m u → u ≠ v → rd m' .vm u = rd m .vm u := fun u hu hn => by
    have := hI.is_lt hu
    subst hm'; simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and]
    rw [ite_eq_right (by omega)]
  have t : ∀ {j x}, G.hist j = some x →
      G.add (ser m + 1) r (fun i j => cap m ((G.term (rd m .va v)).getD (.sort .zero)) v (i + j)) (rd m .vb v) j = some x :=
    fun h => Ghost.add_old h (by have := (hI.hist _ _ h).2.1; omega)
  have S := table_step hI (m' := m') t (fun c hc => q c (by cols)) g
    (fun j x h => ?_) (by simp only [ser]; omega) (fun j => .inl fun c hc => q c (by cols) j)
    (fun u hu => ?_)
    (fun j => .inl fun c hc => q c (by cols) j) (fun u hu k2 => go u hu fun e => hk (e ▸ k2))
  · refine ⟨_, fun F => ⟨S.1, S.2, fun _ _ => q _ (by decide) _, fun _ _ => q _ (by decide) _,
      g 3 (by decide) (by decide), g 4 (by decide) (by decide)⟩, ?_⟩
    obtain ⟨E, he⟩ := hI.epoch
    have := (hI.hist _ _ he).2.1; omega
  · unfold Ghost.add at h
    split at h
    · next hj => cases h; simp only [ser] at hj ⊢; exact .inr ⟨by omega, by omega, hi⟩
    · exact .inl h
  · by_cases e : u = v
    · subst e
      refine .inr fun _ _ i hi => ?_
      have K : ∀ c, c ∉ [Col.gl, .vm] → ∀ i, rd m' c i = rd m c i := q
      have eb := q .vb (by decide) u; have ea := q .va (by decide) u
      have hi : i < r := by
        have := q .va (by decide) u; have em := q .mk (by decide) (rd m .va u)
        rw [this] at hi; unfold span rng at hi hr; rw [em] at hi; exact hr ▸ hi
      have new := Ghost.add_new (G := G) (k := ser m + 1) (E := fun i j => cap m ((G.term (rd m .va u)).getD (.sort .zero)) u (i + j))
        (I := rd m .vb u) hi
      refine ⟨_, by rw [gv, eb]; exact new, fun t' ht' j _ => ?_⟩
      have ha := arg_congr (q .vh (by decide) u) (q .vc (by decide) u) (q .av (by decide))
      rw [ea] at ht'; have ht' : G.term (rd m .va u) = some t' := ht'
      simp only [cap, ht', Option.getD_some]; rw [ha]
    · exact .inl (go u hu e)

theorem enter_frame {f s N : Nat} {M : Nat → Prop} {E : Nat → Nat} {I : Nat} (h0 : 0 < f) (hN : 0 < N)
    (hM : ∀ i, M i → i < f ∧ i < N ∧ Is m' (E i)) (slt : ∀ i < N, s + i < 2 ^ 32) (he : ∀ i, M i → E i < 2 ^ 32)
    (cor : ∀ i < N, ∃ E', G.hist (s + i) = some (E', I) ∧ ∀ j, M (i + j) → E' j = E (i + j))
    (top : rd m' .cx (f - 1) / 2 ^ 32 = s) (hc : ∀ i, M i → rd m' .cx (f - 1 - i) = (s + i) * 2 ^ 32 + E i) :
    Frame m' G f M E I where
  pos := h0
  var i hi := by
    obtain ⟨h1, h2, h3⟩ := hM i hi
    obtain ⟨-, d2, d3, -⟩ := cell_eval (slt i h2) (he i hi)
    rw [hc i hi]
    exact ⟨h1, d3, h3, by rw [show ((s + i) * 2 ^ 32 + E i) / 2 ^ 32 = s + i from d2]; exact cor i h2⟩
  top := by
    rw [top]
    obtain ⟨E', h1, h2⟩ := cor 0 hN
    exact ⟨E', h1, fun j hj => by have := h2 j (by rwa [Nat.zero_add]); rwa [Nat.zero_add] at this⟩

theorem wp_numbers (hI : Inv m G B) {v : Nat} (hv : Is m v) (hk : kind m v ≠ 2) (hin : (G.inst (rd m .vb v)).isSome)
    {Q : Mem → Loc → Prop} {l : Loc} (h0 : l 0 = v) (h3 : l 3 = rd m .mk (rd m .va v)) (h4 : l 4 = rd m .vm v)
    (h : ∀ m' G' s l', (∀ F, Step m G B m' G' F) → rd m' .vm v = s → epoch m' < s → l' 4 = s →
      (∀ y < 4, l' y = l y) → Q m' l') : wp (prog X) (fun _ => True) n enterP.numbers Q m l := by
  generalize hsn : span m (rd m .va v) = sn
  have sn32 : 32 ≤ sn := hsn ▸ span_ge _
  have sn15 : sn < 2 ^ 17 := span_lt hsn
  refine wp_ite (fun hc => wp_skip ?_) fun hc => ?_
  · exact h m G _ l (fun F => .refl hI F) rfl (by simpa only [Cnd.holds, Exp.eval, h4] using hc) h4 fun _ _ => rfl
  have go : ∀ l₁ : Loc, l₁ 5 = sn → (∀ y < 4, l₁ y = l y) → wp (prog X) (fun _ => True) n (4 ≔ C 2 ⊞ #1 ;;
      need (&4 ⊞ &5 ≺ #(2 ^ 32)) ;; .store .gl #2 (C 2 ⊞ &5) ;; .store .vm &0 &4) Q m l₁ := by
    intro l₁ h5 hl
    refine wp_seq (wp_set (wp_seq (wp_need fun hs => wp_seq (wp_store (wp_store ?_)))))
    have hlt : rd m .gl 2 < 2 ^ 32 := hI.ser
    evloc [h5] at hs
    have e1 : (rd m .gl 2 + 1) % 2 ^ 64 = ser m + 1 := by simp only [ser] at *; omega
    rw [e1] at hs
    obtain ⟨G', S, he⟩ := core_step hI hv hk hsn.symm (by simp only [ser] at *; omega) hin rfl
    have vn : rd (wr (wr m .gl 2 (ser m + sn)) .vm v (ser m + 1)) .vm v = ser m + 1 := by
      rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]
      exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by simp only [ser] at *; omega)
    have e2 : (rd m .gl 2 + sn) % 2 ^ 64 = ser m + sn := by simp only [ser] at *; omega
    have := h _ G' _ (set l₁ 4 (ser m + 1)) S vn (by rw [(S 0).epoch, ← vn]; exact he) rfl fun y hy => by
      rw [← hl y hy]; simp only [set, show y ≠ 4 by omega, ite_false]
    simpa only [Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, e1, e2, h5, hl 0 (by decide), h0,
      Nat.succ_ne_zero] using this
  refine wp_seq (wp_set (wp_seq (wp_when (fun hw => wp_set (go _ ?_ fun y hy => by
    simp [set, show y ≠ 5 by omega])) fun hw => go _ ?_ fun y hy => ite_eq_right (by omega))))
  all_goals evloc [wideE, h3] at hw
  · have hw := wide_iff.mp hw
    evloc [rangeE, h3]
    rw [← hsn, span, ite_eq_left hw, rng_wide hw]; omega
  · evloc
    rw [← hsn, span, ite_eq_right (mt wide_iff.mpr hw)]

structure Filled (B : Judge Φ) [Tabs B] (m m₁ : Mem) (G₁ : Ghost) (tt : Tree) (v s sp f : Nat) (D : Nat → Prop)
    (m' : Mem) : Prop where
  step : Step m₁ G₁ B m' G₁ sp
  top : rd m' .cx (f - 1) / 2 ^ 32 = s
  cell : ∀ i, tt.reads i → D i → rd m' .cx (f - 1 - i) = (s + i) * 2 ^ 32 + cap m tt v i

theorem Filled.put {m₁ : Mem} {G₁ : Ghost} {tt : Tree} {v s sp f c g : Nat} {D : Nat → Prop}
    (h : Filled B m m₁ G₁ tt v s sp f D m') (hf : f < 2 ^ 30) (hc : s + c < 2 ^ 32) (hs : sp + c < f)
    (hg : g < 2 ^ 32) (hr : tt.reads c → g = cap m tt v c) (hD : ∀ i, tt.reads i → D i → i < f) :
    Filled B m m₁ G₁ tt v s sp f (fun i => D i ∨ i = c) (wr m' .cx (f - 1 - c) ((s + c) * 2 ^ 32 + g)) := by
  obtain ⟨S, a, b⟩ := h
  obtain ⟨-, d2, -, d4⟩ := cell_eval hc hg
  refine ⟨S.trans (cx_step S.inv (by omega) (by omega)) (Nat.le_refl _), ?_, fun i hi hd => ?_⟩
  · by_cases hz : c = 0
    · subst hz
      rw [Nat.sub_zero, rd_wr, ite_eq_left ⟨rfl, rfl⟩]
      exact (congrArg (· / 2 ^ 32) (Nat.mod_eq_of_lt d4)).trans d2
    · rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact a
  · by_cases h : i = c
    · subst h; rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩, ← hr hi]; exact Nat.mod_eq_of_lt d4
    · have hd := hd.resolve_right h
      have := hD i hi hd
      rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]; exact b i hi hd

def Entered (B : Judge Φ) [Tabs B] (m m₁ : Mem) (G₁ : Ghost) (tt : Tree) (v s sp f : Nat) (l₀ : Loc) (p : Nat) (m' : Mem)
    (l : Loc) : Prop :=
  Filled B m m₁ G₁ tt v s sp f (· < p) m' ∧ (∀ i, rd m' .xw i = rd m₁ .xw i) ∧
    (∀ y, y ≠ 5 → y ≠ 7 → y ≠ 10 → y ≠ 11 → y ≠ 14 → y ≠ 15 → l y = l₀ y) ∧ l 7 = varsBelow tt p

section
variable {m₁ : Mem} {G₁ : Ghost} {tt : Tree} {v s sp f : Nat} {l₀ : Loc}

theorem Entered.gap (p q : Nat) (m' : Mem) (l : Loc) (h : p ≤ q) (hn : ∀ i, p ≤ i → i < q → ¬ tt.reads i)
    (c : Entered B m m₁ G₁ tt v s sp f l₀ p m' l) : Entered B m m₁ G₁ tt v s sp f l₀ q m' l :=
  ⟨⟨c.1.1, c.1.2, fun i hr hi => c.1.3 i hr (by by_contra h'; exact hn i (Nat.not_lt.mp h') hi hr)⟩, c.2.1, c.2.2.1,
    c.2.2.2.trans (varsBelow_gap h hn).symm⟩

theorem Entered.free (p : Nat) (m' : Mem) (l : Loc) (y x : Nat) (hy : y = 5 ∨ y = 14 ∨ y = 15)
    (c : Entered B m m₁ G₁ tt v s sp f l₀ p m' l) : Entered B m m₁ G₁ tt v s sp f l₀ p m' (set l y x) :=
  ⟨c.1, c.2.1, fun z h1 h2 h3 h4 h5 h6 => by rw [set, ite_eq_right (by omega)]; exact c.2.2.1 z h1 h2 h3 h4 h5 h6,
    by rw [set, ite_eq_right (by omega)]; exact c.2.2.2⟩

theorem Entered.put (hv : Is m v) (V : ValOk m G v) (hk : kind m v = 6 ∨ kind m v = 7) (ht : G.term (rd m .va v) = some tt)
    (K₁ : Grow m G m₁ G₁) {l : Loc} {c : Nat} {e : Exp} (h4 : l₀ 4 = s) (h6 : l₀ 6 = f) (h8 : l₀ 8 = cnt m v)
    (h9 : l₀ 9 = rd m .vc v) (hf : f < 2 ^ 30) (hb : ∀ i, tt.reads i → sp + i < f) (hs : ∀ i, tt.reads i → s + i < 2 ^ 32)
    (he : e.eval m' l = c) (hr : tt.reads c) (h : Entered B m m₁ G₁ tt v s sp f l₀ c m' l) :
    wp (prog X) (fun _ => True) n (enterP.put e) (fun m₂ l₂ => Entered B m m₁ G₁ tt v s sp f l₀ (c + 1) m₂ l₂ ∧
      l₂ 5 = l 5 ∧ l₂ 15 = l 15 ∧ l₂ 14 = l 14) m' l := by
  obtain ⟨F', w, hl, h7⟩ := h
  have K := K₁.trans F'.1.grow
  have g := fun y (h : y < 10) (h5 : y ≠ 5) (h7 : y ≠ 7) => hl y h5 h7 (by omega) (by omega) (by omega) (by omega)
  have g4 := (g 4 (by decide) (by decide) (by decide)).trans h4
  have g6 := (g 6 (by decide) (by decide) (by decide)).trans h6
  have g8 := (g 8 (by decide) (by decide) (by decide)).trans h8
  have g9 := (g 9 (by decide) (by decide) (by decide)).trans h9
  have cp := V.cap hk ht hr
  have hcc : cnt m v < 4096 := Nat.mod_lt _ (by decide)
  have hvc : rd m .vc v < 2 ^ 32 := rd_lt m .vc v
  have bc := hb c hr
  have sc := hs c hr
  refine wp_seq (wp_set (wp_seq (arg_eval (v := v) (g8.trans (K.cnt hv).symm) (g9.trans (K.vc hv).symm)
    (by simp only [set, Nat.reduceEqDiff, ite_false, h7, K.vc hv]; omega) (wp_seq (wp_store (wp_set ?_))))))
  have ga := arg_lt (m := m') v (varsBelow tt c)
  obtain ⟨d1, -, -, -⟩ := cell_eval sc ga
  have ei : ((f + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - c) % 2 ^ 64 = f - 1 - c := by omega
  have es : (s + c) % 2 ^ 64 = s + c := by omega
  have e7 : (varsBelow tt c + 1) % 2 ^ 64 = varsBelow tt c + 1 := by omega
  evloc [cell, he, h7, g4, g6, ei, es, d1, e7]
  have P := F'.put hf sc bc ga (fun h => K.argOf hv V cp) fun i h _ => by have := hb i h; omega
  refine ⟨⟨⟨P.1, P.2, fun i hi h => P.3 i hi (by omega)⟩, fun i => by rw [rd_wr, ite_eq_right (by simp)]; exact w i,
    fun y h1 h2 h3 h4 h5 h6 => by simp only [set, h2, h3, h4, ite_false]; exact hl y h1 h2 h3 h4 h5 h6,
    ((varsBelow_succ tt c).1 hr).symm⟩, trivial, trivial, trivial⟩

theorem enter_from (hI : Inv m G B) (hv : Is m v) (hk : kind m v = 6 ∨ kind m v = 7) (ht : G.term (rd m .va v) = some tt)
    (hsp : sp ≤ 2 ^ 31) (S₁ : ∀ F, Step m G B m₁ G₁ F) (hs1 : rd m₁ .vm v = s) (hs2 : epoch m₁ < s) (hf : sp < f)
    (hb : ∀ i, tt.reads i → sp + i < f ∧ i < span m (rd m .va v)) {l : Loc} (h0 : l 0 = v) (h4 : l 4 = s) (h6 : l 6 = f)
    {loop : Stmt} {Q : Mem → Loc → Prop}
    (hL : ∀ m₂ l₂ (Q' : Mem → Loc → Prop), (∀ y, y < 7 ∨ 9 < y → l₂ y = l y) → Entered B m m₁ G₁ tt v s sp f l₂ 0 m₂ l₂ →
      (∀ {m' l c} {e : Exp} {n : Nat}, e.eval m' l = c → tt.reads c → Entered B m m₁ G₁ tt v s sp f l₂ c m' l →
        wp (prog X) (fun _ => True) n (enterP.put e) (fun m₃ l₃ => Entered B m m₁ G₁ tt v s sp f l₂ (c + 1) m₃ l₃ ∧
          l₃ 5 = l 5 ∧ l₃ 15 = l 15 ∧ l₃ 14 = l 14) m' l) →
      (∀ m' l' p, Entered B m m₁ G₁ tt v s sp f l₂ p m' l' → (∀ i, tt.reads i → i < p) → Q' m' l') →
      wp (prog X) (fun _ => True) n loop Q' m₂ l₂)
    (hQ : ∀ m' l' G', l' 6 = f → Step m G B m' G' sp → f < 2 ^ 30 → Frame m' G' f tt.reads (cap m tt v) (rd m .vb v) →
      Q m' l') : wp (prog X) (fun _ => True) n (enterP.start ;; loop) Q m₁ l := by
  have V := hI.vals v hv
  have sn32 := span_ge (m := m) (rd m .va v)
  have sn15 := span_lt (m := m) (t := rd m .va v) rfl
  have K₁ := (S₁ 0).grow
  have I₁ := (S₁ 0).inv
  have hv₁ := K₁.is hv
  have core := I₁.cores v hv₁ (by rw [K₁.kind hv]; exact hk) (by rw [hs1]; exact hs2)
  rw [hs1, K₁.vb hv, K₁.va hv, K₁.ghost.term, K₁.span] at core
  have slt : ∀ i < span m (rd m .va v), s + i < 2 ^ 32 := fun i h => by
    obtain ⟨E, h1, -⟩ := core i h
    have := (I₁.hist _ _ h1).2.1; have := I₁.ser; omega
  have cor : ∀ i < span m (rd m .va v), ∃ E', G₁.hist (s + i) = some (E', rd m .vb v) ∧
      ∀ j, tt.reads (i + j) → E' j = cap m tt v (i + j) := fun i h => by
    obtain ⟨E', h1, h2⟩ := core i h
    exact ⟨E', h1, fun j hj => (h2 tt ht j hj).trans (by rw [cap, cap, K₁.argOf hv V (V.cap hk ht hj)])⟩
  have s0 : s < 2 ^ 32 := slt 0 (by omega)
  refine wp_seq (wp_seq (wp_need fun hf' => wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_set (wp_set ?_))))))))
  evloc [h6] at hf'
  have ef : (f + 2 ^ 64 - 1) % 2 ^ 64 = f - 1 := by omega
  obtain ⟨c1, c2, -, c4⟩ := cell_eval s0 (show 0 < 2 ^ 32 by decide)
  have em : wr m₁ .cx ((&6 ⊟ #1).eval m₁ l) ((cell &4 #0).eval m₁ l) = wr m₁ .cx (f - 1) (s * 2 ^ 32 + 0) := by
    evloc [cell, h4, h6, ef, c1]
  rw [em]
  generalize hl : set (set (set l 7 _) 8 _) 9 _ = l₂
  have hy : ∀ y, y < 7 ∨ 9 < y → l₂ y = l y := fun y h => by
    subst hl; simp only [set, show y ≠ 7 ∧ y ≠ 8 ∧ y ≠ 9 by omega, ite_false]
  have F₀ : Entered B m m₁ G₁ tt v s sp f l₂ 0 (wr m₁ .cx (f - 1) (s * 2 ^ 32 + 0)) l₂ := by
    refine ⟨⟨cx_step I₁ (by omega) (by omega), ?_, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩,
      fun i => by rw [rd_wr, ite_eq_right (by simp)], fun _ _ _ _ _ _ _ => rfl, by subst hl; simp [set, Exp.eval, varsBelow]⟩
    rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]
    exact (congrArg (· / 2 ^ 32) (Nat.mod_eq_of_lt c4)).trans c2
  have h8 : l₂ 8 = cnt m v := by
    subst hl; evloc [h0]
    rw [rd_wr, ite_eq_right (by simp)]; exact K₁.cnt hv
  have h9 : l₂ 9 = rd m .vc v := by
    subst hl; evloc [h0]
    rw [rd_wr, ite_eq_right (by simp)]; exact K₁.vc hv
  refine hL _ l₂ Q hy F₀ (fun he hr h => h.put hv V hk ht K₁ ((hy 4 (by decide)).trans h4) ((hy 6 (by decide)).trans h6) h8 h9
    hf' (fun i hi => (hb i hi).1) (fun i hi => slt i (hb i hi).2) he hr) fun m' l' p ⟨⟨S, a, b⟩, _, hl', _⟩ hp => ?_
  have K := K₁.trans S.grow
  have his : ∀ i, tt.reads i → Is m (cap m tt v i) := fun i hi => (V.args _ (V.cap hk ht hi)).1
  refine hQ m' l' G₁ (((hl' 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (hy 6 (by decide))).trans h6) ((S₁ sp).trans S (Nat.le_refl _)) hf'
    (enter_frame (N := span m (rd m .va v)) (by omega) (by omega) (fun i hi => ?_) slt
      (fun i hi => Nat.lt_trans (hI.is_lt (his i hi)) (by decide)) cor a fun i hi => b i hi (hp i hi))
  exact ⟨by have := (hb i hi).1; omega, (hb i hi).2, K.is (his i hi)⟩

end

theorem enter_ok : EnterSpec B (prog X) n := by
  intro m G v tt sp hI hv hk ht hsp
  have T := hI.terms _ tt ht
  have hin : (G.inst (rd m .vb v)).isSome := by
    cases (hI.vals v hv).shape with
    | clo _ _ h => rw [h]; rfl
    | _ => omega
  have k2 : kind m v ≠ 2 := by omega
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_numbers hI hv k2 hin rfl rfl rfl fun m₁ G₁ s l₁ S₁
    hs1 hs2 g4 gl => ?_)))))))
  have g0 : l₁ 0 = v := gl 0 (by decide)
  have g1 : l₁ 1 = sp := gl 1 (by decide)
  have g2 : l₁ 2 = rd m .va v := gl 2 (by decide)
  have g3 : l₁ 3 = rd m .mk (rd m .va v) := gl 3 (by decide)
  clear gl
  have K₁ := (S₁ 0).grow
  have emk : ∀ {i}, rd m₁ .mk i = rd m .mk i := K₁.fixed .mk (by simp) _
  refine wp_seq (wp_ite (fun hw => ?_) fun hw => ?_) <;> evloc [wideE, g3] at hw
  · have hw := wide_iff.mp hw
    have r14 : rng m (rd m .va v) < 2 ^ 16 := by rw [rng_wide hw]; exact Nat.mod_lt _ (by decide)
    refine wp_seq (call_eq (fun j _ => wset_ok m₁ G₁ (rd m .va v) tt (S₁ 0).inv (by rw [K₁.ghost.term]; exact ht))
      (by evloc [g2]) ?_)
    rintro m₂ a ⟨I₂, S₂, hp⟩
    have St := S₂.step (S₁ 0).inv I₂
    have emk₂ : ∀ {i}, rd m₂ .mk i = rd m .mk i := (S₂.same .mk (by decide) _).trans emk
    have hs := fun j (hj : j < setLen m₂ (rd m .va v)) => (hp (by rw [emk₂]; exact hw)).word hj
    have hfr := (hp (by rw [emk₂]; exact hw)).1
    have ff := setEnd_lt m₂
    have eln : setLen m₂ (rd m .va v) = rng m (rd m .va v) / 64 + 1 := by unfold setLen rng; rw [emk₂]
    refine wp_seq (wp_set (wp_seq (wp_set ?_)))
    generalize hl₂ : set (set (set l₁ 12 a) 13 _) 6 _ = l₂
    have h13 : l₂ 13 = setLen m₂ (rd m .va v) := by
      subst hl₂; simp only [set, Nat.reduceEqDiff, ite_true, ite_false]
      exact lenE_eval (by evloc [g3, emk₂]) (by rw [emk₂]; exact hw)
    have h12 : l₂ 12 = a := by subst hl₂; rfl
    have h6 : l₂ 6 = sp + 1 + rng m (rd m .va v) := by
      subst hl₂; evloc [rangeE, g1, g3, ← rng_wide hw]; omega
    refine enter_from hI hv hk ht hsp (fun F => (S₁ F).trans (St F) (Nat.le_refl _))
      ((S₂.same .vm (by decide) _).trans hs1) (by rw [(St 0).epoch]; exact hs2) (f := sp + 1 + rng m (rd m .va v)) (by omega)
      (fun i hi => ?_) (by subst hl₂; exact g0) (by subst hl₂; exact g4) h6 (fun m₃ l₃ Q' hy h0 put hQ => ?_)
      fun m' l' G' e6 S hf f => wp_set ⟨G', S, ?_⟩
    · have := (T.wide hw i hi).1; rw [span, ite_eq_left hw]; omega
    · refine wp_words (tt := tt) (J := Entered B m m₂ G₁ tt v s sp _ l₃) (A := a) (N := setLen m₂ (rd m .va v)) (by decide) (by omega)
        (setLen_le _) (fun p m' l' c => ?_) Entered.gap
        (fun p m' l' v c => ⟨c.free _ _ _ _ _ (.inl rfl), c.free _ _ _ _ _ (.inr (.inr rfl)), c.free _ _ _ _ _ (.inr (.inl rfl))⟩)
        (fun k _ y c m' l' h1 h2 h3 h4 h5 h6 h7 => ?_) h0 fun m' l' c => hQ m' l' _ c fun i hi => ?_
      · have g := fun y (h : 11 < y) (h' : y < 14) =>
          (c.2.2.1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hy y (by omega))
        exact ⟨(g 12 (by decide) (by decide)).trans h12, (g 13 (by decide) (by decide)).trans h13,
          fun i hi => by rw [wordAt_congr c.2.1]; exact hs i hi⟩
      · have := setLen_le (m := m₂) (rd m .va v)
        exact put (by evloc [h2, h4]; omega) h6 h7
      · have := (T.wide hw i hi).1; omega
    · evloc [e6]
      exact ⟨by omega, hf, f, fun i hi => by have := (T.wide hw i hi).1; omega⟩
  · have hm := T.mask (by simpa using mt wide_iff.mpr hw)
    refine wp_seq (wp_set (wp_seq (wp_set ?_)))
    generalize hl₂ : set (set l₁ 5 _) 6 _ = l₂
    have h6 : l₂ 6 = sp + 30 := by
      subst hl₂; evloc [g1]; omega
    have h5 : l₂ 5 = rd m .mk (rd m .va v) % 2 ^ 30 := by
      subst hl₂; evloc [g3]
    refine enter_from hI hv hk ht hsp S₁ hs1 hs2 (f := sp + 30) (by omega) (fun i hi => ?_) (by subst hl₂; exact g0)
      (by subst hl₂; exact g4) h6 (fun m₃ l₃ Q' hy h0 put hQ => ?_) fun m' l' G' e6 S hf f => wp_set ⟨G', S, ?_⟩
    · have := ((hm i).mp hi).1; have := span_ge (m := m) (rd m .va v); omega
    · refine wp_bits (V := tt.reads) (J := Entered B m m₁ G₁ tt v s sp _ l₃) (b := 0) (W := rd m .mk (rd m .va v) % 2 ^ 30)
        ⟨by omega, fun i _ => ?_⟩ Entered.gap (fun p m' l' v c => c.free _ _ _ _ _ (.inl rfl))
        (fun k _ c m' l' h1 h2 h3 h4 h5 => ?_) h0 ((hy 5 (by decide)).trans h5) fun m' l' c => hQ m' l' _ c fun i hi => ?_
      · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff, Nat.zero_add, hm]
      · exact wp_mono (put (by evloc [h2, Nat.zero_add]) h4 h5) fun _ _ h => ⟨h.1, h.2.1⟩
      · have := ((hm i).mp hi).1; omega
    · evloc [e6]
      exact ⟨by omega, hf, f, fun i hi => by have := ((hm i).mp hi).1; omega⟩

end Soulgem.R
