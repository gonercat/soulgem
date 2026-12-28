module

public import Soulgem.Checker.Blocks.BlkHere

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

theorem GroupSays.targets {T : Nat → Option Tree} {q K r u : Nat} {Γ : List Tree} (h : GroupSays B ps us I T b q (b (K + 3)) (b (K + 4)) r u Γ m G) :
    Targets T b K := fun s hs c hc => (h s hs c hc).target.1

def GroupCalls (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (b : Nat → Nat) (q : Nat) (T : Nat → Option Tree)
    (P : Fn → Stmt) (n : Nat) : Prop :=
  ∀ m G Γ nt p r u, In B ps us I b Γ.reverse m G → G.term = T → nt < 2 ^ 32 → p < 2 ^ 32 → r < 2 ^ 32 →
    Runs P n .bgroup ([nt, p, r, u, Γ.length, q]) m fun m' x => x = Γ.length ∧ Ends B ps us I b m G Γ.reverse (GroupSays B ps us I T b q nt p r u Γ) m'

abbrev Occurs (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat)
    (r : Nat) (Γ : List Tree) (K g : Nat) (m : Mem) (G : Ghost) : Prop := OccSays B ps us I T b q r Γ m G K g

def Conts (Φ : Table) (ps : List Name) (us : List RawLevel) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) : Prop :=
  ∀ g < b (q + 6), ∃ c ls r, ContOk Φ ps us T b (b (q + 7) + 16 * g) (lvAt T (b (q + 5))) c ls r

section
variable (N : Naming) [CmpHost N B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
  (hP : P .bstep = bstepP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {Γ : List Tree} {q K g r : Nat}
  (hR : Conts Φ ps us G.term b q) (h : In B ps us I b Γ.reverse m G) (h0 : l 0 = K) (h1 : l 1 = g) (h2 : l 2 = Γ.length) (h3 : l 3 = r) (h4 : l 4 = q)
  (hK : K < 2 ^ 32) (hg : g < 2 ^ 32) (hr : r < 2 ^ 32) (hq : q < 2 ^ 32)
include N T C hO hP hb hbS hR h h0 h1 h2 h3 h4 hK hg hr hq

theorem wp_place :
    wp P (fun _ => True) n bplaceP (fun m' l' => l' 0 = Γ.length ∧ Ends B ps us I b m G Γ.reverse (Occurs B ps us I G.term b q r Γ K g) m') m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have hG : Γ.length < 2 ^ 24 := by
    obtain ⟨_, _, c, _⟩ := h.ctx
    have := c.lt; simp only [List.length_reverse, border] at this; omega
  have ad : ∀ x i, x < 2 ^ 41 → i < 16 → (x + i) % 2 ^ 64 = x + i := fun x i _ _ => by omega
  have q1 := b32 (q + 1); have q3 := b32 (q + 3); have q7 := b32 (q + 7)
  obtain ⟨J, hJ⟩ : ∃ J, J = b (q + 7) + 16 * g := ⟨_, rfl⟩
  have e5 : (nth (at' (&4) 7) (&1)).eval m l = J := by
    simp only [Exp.eval, h4, h1, h.bs, ad q 7 (by omega) (by decide)]; omega
  have e6 : (at' (&4) 1 ⊞ at' (&4) 3).eval m (set l 5 J) = b (q + 1) + b (q + 3) := by
    simp only [Exp.eval, set, h4, h.bs, ad q 1 (by omega) (by decide), ad q 3 (by omega) (by decide), Nat.reduceEqDiff, ite_false]; omega
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun hc => wp_seq (wp_set (wp_seq ?_)))))))
  rw [e5, e6] at hc ⊢
  obtain ⟨c1, c2, c3, c4, c5, c7, c8⟩ := hc
  have aK := fun i hi => ad K i (by omega) hi
  have aJ := fun i hi => ad J i (by omega) hi
  simp only [Cnd.holds, Exp.eval, set, h0, h1, h2, h4, h.bs, aK, aJ, ad q 6 (by omega) (by decide), Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at c1 c2 c3 c4 c5 c7 c8
  have e7 : (&2 ⊟ &6 : Exp).eval m (set (set l 5 J) 6 (b (q + 1) + b (q + 3))) = Γ.length - (b (q + 1) + b (q + 3)) := by
    simp only [Exp.eval, set, h2, Nat.reduceEqDiff, ite_true, ite_false]; omega
  rw [e7]
  generalize hl₀ : set (set (set l 5 J) 6 (b (q + 1) + b (q + 3))) 7 (Γ.length - (b (q + 1) + b (q + 3))) = l₀
  have L : l₀ 0 = K ∧ l₀ 1 = g ∧ l₀ 2 = Γ.length ∧ l₀ 3 = r ∧ l₀ 4 = q ∧ l₀ 5 = J ∧ l₀ 6 = b (q + 1) + b (q + 3) ∧
      l₀ 7 = Γ.length - (b (q + 1) + b (q + 3)) := by
    subst hl₀; simp [set, h0, h1, h2, h3, h4]
  clear hl₀ h0 h1 h2 h3 h4 e5 e6 e7
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := L
  refine wp_close N h.inv h.bs h.me h.inst a0 a2 a3 a4 a5 a6 a7 (by omega) (by omega) (by omega) hK hr hq (by omega) fun l₁ V₁ hparams => wp_seq ?_
  refine wp_mono (headsP_ok (P := P) N h.inv h.bs (K := K) (J := J) hK (by omega) ((V₁ 0 (by decide)).trans a0) ((V₁ 5 (by decide)).trans a5) n) ?_
  rintro _ l₂ ⟨rfl, L₂, hh⟩
  have k6 := b32 (K + 6)
  have W₂ : ∀ y < 8, l₂ y = l₀ y := fun y hy => (L₂ y (by omega)).trans (V₁ y hy)
  refine wp_bstep T C hO hP hb hbS h (by simp [Exp.eval, W₂, a2]) fun m₁ As' fs hd' E => ?_
  simp only [Exp.eval, h.bs, W₂ 0 (by decide), a0, aK, Nat.reduceLT] at hd'
  have e0 : b (K + 6) % 2 ^ 64 = b (K + 6) := by omega
  cases hd' with
  | eq _ _ _ _ _ h => omega
  | @typed _ _ _ _ A t1 t2 =>
  obtain ⟨G₁, S₁, i₁, f₁⟩ := E
  have f₁ := f₁ _ List.mem_cons_self
  have typed : Lies (tmAt G.term (b (b (K + 6)))) Γ.length ∧ (Due B m₁ G₁ I → TypedIn (Need.worlds B) ps us Γ (tmAt G.term (b (b (K + 6))))) ∧
      Sees B m₁ G₁ I (tmAt G.term (b (b (K + 6)))) := by
    rw [show tmAt G.term (b (b (K + 6))) = A by simp [tmAt, t1]]
    exact ⟨by simpa using t2, fun o => by simpa [Found1.Holds] using f₁.1 o, f₁.2 A (by simp [Found1.terms])⟩
  subst hJ
  obtain ⟨c, ls, r', hC⟩ := hR g c1
  exact ⟨by simp [set], G₁, S₁, i₁, ⟨c1, c2, c3, c4⟩, heads_here hC c2 c4 hh, ⟨Nat.pos_of_ne_zero c5, typed⟩, hparams, by omega⟩

theorem wp_cont [NameHost N B] (hKg : K = b (q + 7) + 16 * g) (hg' : g < b (q + 6)) (hL : P .bplace = bplaceP) (hbb : ∀ k < n, GroupCalls B ps us I b q G.term P k) :
    wp P (fun _ => True) n bcontP (fun m' l' => l' 0 = Γ.length ∧ Ends B ps us I b m G Γ.reverse (fun m G' => PlaceSays B ps us I G.term b q r Γ m G' K g) m') m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have hG : Γ.length < 2 ^ 24 := by
    obtain ⟨_, _, c, _⟩ := h.ctx
    have := c.lt; simp only [List.length_reverse, border] at this; omega
  have aK : ∀ i < 16, (K + i) % 2 ^ 64 = K + i := fun i hi => by omega
  refine wp_seq (wp_need fun c6 => wp_seq ?_)
  simp only [Cnd.holds, Exp.eval, h0, h.bs, aK, Nat.reduceLT] at c6
  refine call_of (R := fun m' x => x = Γ.length ∧ Ends B ps us I b m G Γ.reverse (Occurs B ps us I G.term b q r Γ K g) m') (fun k hk => ?_) ?_
  · unfold Runs
    rw [hL]
    exact wp_place N T (fun i hi => C i (by omega)) hO hP hb hbS hR h h0 h1 h2 h3 h4 hK hg hr hq
  rintro m₁ _ ⟨rfl, G₁, S₁, i₁, occ⟩
  have T₁ := S₁.step.grow.ghost.term
  obtain ⟨c, ls, r', hC⟩ := hR g hg'
  rw [← hKg] at hC
  refine wp_seq (wp_mono (recP_ok (P := P) N i₁.inv i₁.bs i₁.me i₁.inst (T₁ ▸ hC.head) hC.stated hK (by simp [set, h0]) n) ?_)
  rintro m₁ l₁ ⟨rfl, L₁, f, f', F, F', H⟩
  rw [T₁] at F F' H
  have hrec := record_here hC occ.heads F F' H
  have W : ∀ y < 8, l₁ y = l y := fun y hy => (L₁ y hy).trans (by simp [set, show y ≠ 13 by omega])
  have a0 := (W 0 (by decide)).trans h0; have a1 := (W 1 (by decide)).trans h1; have a2 := (W 2 (by decide)).trans h2
  have a3 := (W 3 (by decide)).trans h3; have a4 := (W 4 (by decide)).trans h4
  have k5 := b32 (K + 5); have k3 := b32 (K + 3); have k4 := b32 (K + 4)
  refine wp_seq (wp_same (k := Γ.length) (r := r) (r' := b (K + 5)) i₁.bs ?_ ?_ ?_ (by omega) hr k5 fun v houter => wp_seq ?_)
  · intro l' h'; simp [Exp.eval, h' 2 (by decide), a2]
  · intro l' h'; simp [Exp.eval, h' 0 (by decide), a0, aK, i₁.bs]
  · intro l' h'; simp [Exp.eval, h' 3 (by decide), a3]
  refine wp_upto (k := b (K + 3)) (fun j l' => (∀ y < 8, l' y = l₁ y) ∧ ∀ s < j, b (b (K + 5) + Γ.length + s) = codeOf (g + 1) s)
    ⟨fun y hy => by simp only [set, show y ≠ 8 by omega, ite_false], by simp⟩ (by omega) ?_ ?_ ?_
  · rintro j l' ⟨V, _⟩ _; simp [Exp.eval, V, a0, aK, i₁.bs]
  · rintro k _ j hj l' ⟨V, hh⟩ ij
    refine wp_need fun h' => ⟨rfl, ij, fun y hy => by simp [set, show y ≠ 8 by omega, V y hy], fun s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · exact hh s hs
    simp only [Cnd.holds, Exp.eval, V 0 (by decide), V 1 (by decide), V 2 (by decide), a0, a1, a2, aK, ij, i₁.bs, Nat.reduceLT] at h'
    rw [show ((b (K + 5) + Γ.length) % 2 ^ 64 + s) % 2 ^ 64 = b (K + 5) + Γ.length + s by omega] at h'
    rw [h', codeOf]; omega
  rintro l₄ ⟨V₄, hinner⟩ -
  refine wp_seq (wp_set (wp_seq ?_))
  have e13 : (&2 : Exp).eval m₁ l₄ = Γ.length := by simp [Exp.eval, V₄, a2]
  rw [e13]
  have still : ∀ {i x v}, x < 8 → l₁ x = K → i < 16 → b (K + i) = v → Holds3 b (set l₄ 13 Γ.length) ([8, 9, 10, 13]) (at' (&x) i) v := by
    intro i x v hx hxK hi hv m' l' hb' h'
    have : x ∉ [8, 9, 10, 13] := by simp; omega
    simp only [Exp.eval, h' x this, set, show x ≠ 13 by omega, ite_false, V₄ x hx, hxK, aK i hi, hb', hv]
  refine wp_types N T C hO hP hb hbS i₁ (nt := b (K + 3)) (p := b (K + 4)) (r := r) (still (by decide) a0 (by decide) rfl)
    (still (by decide) a0 (by decide) rfl) (fun m' l' _ h' => by simp [Exp.eval, h' 3 (by decide), set, V₄, a3])
    (by simp [set, V₄, a2]) (by simp [set]) k3 k4 hr fun m₂ l₅ V₅ a13 E₂ => ?_
  rw [T₁] at E₂
  obtain ⟨G₂, S₂, i₂, htypes⟩ := E₂
  have T₂ := S₂.step.grow.ghost.term.trans T₁
  have W₆ : ∀ y < 8, l₅ y = l₁ y := fun y hy => by
    rw [V₅ y (by simp; omega)]; simp [set, show y ≠ 13 by omega, V₄ y hy]
  have hlen : (Γ ++ boundAt G.term b (b (K + 3)) (b (K + 4))).length = Γ.length + b (K + 3) := by simp [boundAt_length]
  refine wp_seq (call_of (R := fun m' x => x = Γ.length + b (K + 3) ∧ Ends B ps us I b m₂ G₂ (Γ ++ boundAt G.term b (b (K + 3)) (b (K + 4))).reverse
    (GroupSays B ps us I G.term b q (b (K + 3)) (b (K + 4)) (b (K + 5)) noBound (Γ ++ boundAt G.term b (b (K + 3)) (b (K + 4)))) m') (fun k hk => ?_) ?_)
  · have := hbb k hk m₂ G₂ _ (b (K + 3)) (b (K + 4)) (b (K + 5)) noBound i₂ T₂ k3 k4 k5
    rw [hlen] at this
    simpa [Exp.eval, W₆, a0, a4, a13, i₂.bs, aK] using this
  rintro m₃ x ⟨rfl, G₃, S₃, i₃, hgroup⟩
  refine wp_back T C hO hP hb hbS i₃ (by simp [Exp.eval, set, boundAt_length]) (by simp [Exp.eval, set, W₆, a2]) ?_
  rintro m₄ ⟨G₄, S₄, i₄, -⟩
  have S₂₃ := S₂.trans S₃ (Nat.le_refl _) (Nat.le_refl _)
  have S₃₄ := S₃.trans S₄ (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨by simp [set], G₄, (S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)).trans S₃₄ (Nat.le_refl _) (Nat.le_refl _), i₄, ?_⟩
  have occ' := OccSays.stays _ _ _ _ i₁.inv (S₂.trans S₃₄ (Nat.le_refl _) (Nat.le_refl _)) occ
  have types' := fun s hs => TypeOk.stays _ _ _ _ _ i₂.inv S₃₄ (htypes s hs)
  exact { occ' with
    record := hrec hgroup.targets
    own := fun s hs => ⟨(types' s hs).1, (types' s hs).2.1, by rw [boundAt_take (Nat.le_of_lt hs)]; exact (types' s hs).2.2⟩
    small := c6
    outer := houter
    inner := hinner
    group := GroupSays.stays _ _ _ _ _ i₃.inv S₄ hgroup }

end

theorem place_calls (N : Naming) [CmpHost N B] (T : Terms B) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP)
    (hL : P .bplace = bplaceP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {q : Nat} (hq : q < 2 ^ 32) {T₀ : Nat → Option Tree}
    (hR : Conts Φ ps us T₀ b q) {n : Nat} (C : ∀ k < n, StepCalls B P k) : PlaceCalls B ps us I b q T₀ (Occurs B ps us I T₀ b q) P n :=
  fun m G Γ K g r h ht hK hg hr => by
    subst ht; unfold Runs; rw [hL]
    exact wp_place N T C hO hP hb hbS hR h rfl rfl rfl rfl rfl hK hg hr hq

theorem group_calls (N : Naming) [CmpHost N B] (T : Terms B) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP)
    (hF : P .bform = bformP) (hG : P .bgroup = bgroupP) (hL : P .bplace = bplaceP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {q : Nat}
    (hq : q < 2 ^ 32) {T₀ : Nat → Option Tree} (hR : Conts Φ ps us T₀ b q) {n : Nat} (C : ∀ k < n, StepCalls B P k) : GroupCalls B ps us I b q T₀ P n :=
  fun m G Γ nt p r u h ht hnt hp hr => by
    subst ht; unfold Runs; rw [hG]
    exact wp_group N T C hO hP hF hb hbS (fun k hk => place_calls N T hO hP hL hb hbS hq hR fun i hi => C i (by omega)) h rfl rfl rfl rfl rfl rfl hnt hp hq hr

end Soulgem.R.Blk
