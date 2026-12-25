module

public import Soulgem.Checker.Blocks.BlkBlock
public import Soulgem.Checker.Blocks.BlkLev
public import Soulgem.Checker.Blocks.RecHead

/-! Cell 18 of the block holds a number for each own constructor: 0 if every field is a proof, else a table with a
number for each field (0 if a proof), followed by the place of a field that is not. -/

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table}

section contracts
variable (B : Blocks Φ) [Tabs B] (P : Fn → Stmt) (n : Nat)

def ZeroSpec : Prop := ∀ m G a x u, Inv m G B → G.leaf 1 a x = some (.sort u) →
  Runs P n .lle ([a, 0]) m fun m' r => m' = m ∧ (r = 1 ↔ LevelEq u .zero)

def OneSpec : Prop := ∀ m G a x u, Inv m G B → G.leaf 1 a x = some (.sort u) → rd m .lh a ≠ 0 → LevelLe (.succ .zero) u

end contracts

theorem LevelEq.zero_congr {a c : RawLevel} (h : LevelEq a c) : LevelEq c .zero ↔ LevelEq a .zero :=
  ⟨fun e {_} lv => (h lv).trans (e lv), fun e {_} lv => (h lv).symm.trans (e lv)⟩

theorem LevelEq.le_zero {l : RawLevel} (h : LevelEq l .zero) : LevelLe l .zero := fun lv ν => by rw [h lv]

section
open Levels

variable {nm pn : Nat → Name} {P : Fn → Stmt} {n : Nat} {C : Fixed Φ} [Tabs C.B]

theorem zero_spec (H : RecHost nm C) (hP : ∀ f ∈ ops, P f = Levels.prog f) (hT : Levels.Fits nm pn C.B) (inj : Function.Injective pn) : ZeroSpec C.B P n := by
  intro m G a x u h ha
  obtain ⟨h1, h2⟩ := sort_some (hT.has h.tabs) ha
  cases h2
  have h0 := (hT.has h.tabs).lists.lev.pos.1
  have h3 : G.leaf 1 0 0 = some (.sort ((lev m 0).raw pn)) := by rw [(hT.has h.tabs).sort, sorts, ite_eq_left h0]
  have h4 := H.zero h.tabs h3
  injection h4 with h4
  refine wp_mono (runs_in hP (by decide) (lle_level (hT.has h.tabs).lists.lev inj h1 h0)) fun _ _ ⟨h5, _, h6⟩ => ⟨h5, ?_⟩
  rw [h4] at h6
  exact h6.trans ⟨LevelLe.zero, LevelEq.le_zero⟩

theorem one_spec {B : Blocks Φ} [Tabs B] (hT : Levels.Fits nm pn B) : OneSpec B := by
  intro m G a x u h ha h0 ℓ lv ν
  obtain ⟨h1, h2⟩ := sort_some (hT.has h.tabs) ha
  cases h2
  rw [((hT.has h.tabs).lists.lev.good a h1).floor] at h0
  rw [Lv.eval_raw]
  have := Lv.val_mono (ν := fun _ => 0) (μ := fun i => (lv (pn i)).eval ν) (fun _ => Nat.zero_le _) (lev m a)
  show Nat.succ 0 ≤ _
  omega

end

def zeroP (x : Nat) (t : Exp) : Stmt := sortP t ;; .call x .linst ([idxE (L .nd t), me]) ;; .call (x + 1) .lle ([&x, #0])

variable {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

def IsZero (ps : List Name) (us : List RawLevel) (T : Nat → Option Tree) (t : Nat) : Prop := LevelEq ((lvAt T t).subst ps us) .zero

section
variable (T : Terms B) (C : ∀ k < n, StepCalls B P k) (Z : ∀ k < n, ZeroSpec B P k) (O : OneSpec B) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
  (hb : Spares P S ([.bs]) ([])) (hS : Fn.linst ∈ S) {As : List Tree} (h : In B ps us I b As m G) {Q : Mem → Loc → Prop}
include T C Z O hO hb hS h

theorem wp_zero {x t : Nat} {e : Exp} (he : e.eval m l = t) (hQ : ∀ m' l', Ends B ps us I b m G As (fun _ _ => True) m' →
      (∀ y, y ≠ x → y ≠ x + 1 → l' y = l y) → (l' (x + 1) = 1 ↔ IsZero ps us G.term t) →
      (rd m' .lh (l' x) ≠ 0 → LevelLe (.succ .zero) ((lvAt G.term t).subst ps us)) → Q m' l') :
    wp P (fun _ => True) n (zeroP x e) Q m l := by
  refine wp_seq (wp_sortP T h.inv fun v t1 t2 => wp_seq ?_)
  rw [he] at t1 t2
  have e1 : lvAt G.term t = v := by simp [lvAt, t1]
  refine wp_linst C hO hb hS h he t1 t2 fun m₁ G₁ r w S₁ i₁ _ t3 t4 => ?_
  refine call_of (R := fun m' r' => m' = m₁ ∧ (r' = 1 ↔ LevelEq w .zero)) (fun k hk => ?_) ?_
  · simpa [Exp.eval, set] using Z k hk m₁ G₁ r 0 w i₁.inv (t3 0)
  rintro _ r' ⟨rfl, hr⟩
  refine hQ _ _ ⟨G₁, S₁, i₁, trivial⟩ (fun y h1 h2 => by simp [set, h1, h2]) ?_ fun h0 => ?_
  · simp only [set, ite_true, IsZero, e1]
    exact hr.trans (LevelEq.zero_congr t4)
  · rw [e1]
    exact LevelLe.congr (O _ G₁ r 0 w i₁.inv (t3 0) (by simpa [set] using h0)) (fun _ => rfl) t4

end

structure Marks (ps : List Name) (us : List RawLevel) (T : Nat → Option Tree) (b : Nat → Nat) (w c : Nat) : Prop where
  proof : ∀ j < b c, w = 0 ∨ b (w + j) = 0 → IsZero ps us T (b (b (c + 1) + 2 * j + 1))
  data : w ≠ 0 → b (w + b c) < b c ∧ ¬ IsZero ps us T (b (b (c + 1) + 2 * b (w + b c) + 1))

def marksP : Stmt :=
  upto 8 (L .bs (&6)) (when ((&7 ≐ #0).or (L .bs (&7 ⊞ &8) ≐ #0)) (zeroP 9 (L .bs (at_ (&6) 1 ⊞ .shl 1 (&8) ⊞ #1)) ;; need (&10 ≐ #1))) ;;
  when (.not (&7 ≐ #0)) (8 ≔ L .bs (&7 ⊞ L .bs (&6)) ;; need (&8 ≺ L .bs (&6)) ;; zeroP 9 (L .bs (at_ (&6) 1 ⊞ .shl 1 (&8) ⊞ #1)) ;; need (.not (&10 ≐ #1)))

theorem shl1 (v : Nat) : v * 2 ^ 1 = 2 * v := Nat.mul_comm ..

theorem Ends.claim {As : List Tree} {C : Prop} {m' : Mem} (h : Ends B ps us I b m G As (fun _ _ => True) m') (hC : C) :
    Ends B ps us I b m G As (fun _ _ => C) m' := have ⟨G', S, i, _⟩ := h; ⟨G', S, i, hC⟩

theorem Ends.here {As : List Tree} {C : Prop} (h : In B ps us I b As m G) (hC : C) : Ends B ps us I b m G As (fun _ _ => C) m :=
  ⟨G, SI.refl h.inv _ _, h, hC⟩

section
variable (T : Terms B) (C : ∀ k < n, StepCalls B P k) (Z : ∀ k < n, ZeroSpec B P k) (O : OneSpec B) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
  (hb : Spares P S ([.bs]) ([])) (hS : Fn.linst ∈ S) {As : List Tree} (h : In B ps us I b As m G) {Q : Mem → Loc → Prop}
include T C Z O hO hb hS h

theorem wp_marks {c w : Nat} (h6 : l 6 = c) (h7 : l 7 = w)
    (hQ : ∀ m' l', Ends B ps us I b m G As (fun _ _ => Marks ps us G.term b w c) m' → (∀ y < 8, l' y = l y) → Q m' l') :
    wp P (fun _ => True) n marksP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have low : ∀ {l' : Loc} {y v : Nat}, 8 ≤ y → (∀ y < 8, l' y = l y) → ∀ z < 8, set l' y v z = l z := fun {l' y v} hy h z hz => by
    simp only [set, show z ≠ y by omega, ite_false]; exact h z hz
  refine wp_seq (wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G) (i := 8) (N := b c) (As := fun _ => As)
    (V := fun l' => ∀ y < 8, l' y = l y) (C := fun j _ _ => w = 0 ∨ b (w + j) = 0 → IsZero ps us G.term (b (b (c + 1) + 2 * j + 1)))
    (fun _ => Stays.pure _) h (by simp [set, Exp.eval]) (low (Nat.le_refl _) fun _ _ => rfl) ?_ ?_ fun m₁ l₁ E V _ => ?_)))
  · intro m' G' l' j i' V e8 _
    have a6 := (V 6 (by decide)).trans h6
    simp only [Cnd.holds]
    ev [a6, e8]; simp only [i'.bs]
  · intro k hk m₁ G₁ l₁ j hj i₁ T₁ V e8
    have a6 := (V 6 (by decide)).trans h6
    have a7 := (V 7 (by decide)).trans h7
    have bc := b32 c
    refine wp_seq (wp_when (fun _ => wp_seq (wp_zero T (fun k hk => C k (by omega)) (fun k hk => Z k (by omega)) O hO hb hS i₁
      (t := b (b (c + 1) + 2 * j + 1)) ?_ fun m₂ l₂ E V₂ z _ => wp_need fun hz => wp_set ⟨E.claim fun _ => ?_, low (Nat.le_refl _) fun y hy => ?_, ?_⟩))
      fun hc => wp_set ⟨.here i₁ fun h' => absurd ?_ hc, low (Nat.le_refl _) V, ?_⟩)
    · ev [at_, a6, e8, shl1]; simp only [i₁.bs]
    · rw [← T₁]; exact z.mp hz
    · exact (V₂ y (by omega) (by omega)).trans (V y hy)
    · simp only [set, Exp.eval, ite_true, V₂ 8 (by decide) (by decide), e8]; omega
    · simp only [Cnd.holds]
      ev [a7, e8]; simp only [i₁.bs]; exact h'
    · simp only [set, Exp.eval, ite_true, e8]; omega
  · obtain ⟨G₁, S₁, i₁, proof⟩ := E
    have a6 := (V 6 (by decide)).trans h6
    have a7 := (V 7 (by decide)).trans h7
    have T₁ : G₁.term = G.term := S₁.step.grow.ghost.term
    refine wp_when (fun _ => wp_seq (wp_set (wp_seq (wp_need fun hj => wp_seq ?_)))) fun hc => ?_
    · obtain ⟨l₂, e₂⟩ : ∃ l₂, l₂ = set l₁ 8 (Exp.eval m₁ l₁ (L .bs (&7 ⊞ L .bs (&6)))) := ⟨_, rfl⟩
      rw [← e₂] at hj ⊢
      have V₂ : ∀ y < 8, l₂ y = l y := by rw [e₂]; exact low (Nat.le_refl _) V
      have a8 : l₂ 8 = b (w + b c) := by
        rw [e₂]; simp only [set, ite_true]; ev [a6, a7]; simp only [i₁.bs]
      have a6 := (V₂ 6 (by decide)).trans h6
      simp only [Cnd.holds] at hj
      ev [a6, a8] at hj; simp only [i₁.bs] at hj
      refine wp_zero T C Z O hO hb hS i₁ (t := b (b (c + 1) + 2 * b (w + b c) + 1)) ?_ fun m₃ l₃ E V₃ z _ => wp_need fun hz => hQ _ _ ?_ fun y hy => ?_
      · ev [at_, a6, a8, shl1]; simp only [i₁.bs]
      · obtain ⟨G₃, S₃, i₃, -⟩ := E
        exact ⟨G₃, S₁.trans S₃ (Nat.le_refl _) (Nat.le_refl _), i₃, proof, fun _ => ⟨hj, fun hh => hz (z.mpr (T₁ ▸ hh))⟩⟩
      · exact (V₃ y (by omega) (by omega)).trans (V₂ y hy)
    · refine hQ _ _ ⟨G₁, S₁, i₁, proof, fun hw => absurd (show ¬ l₁ 7 = 0 by rwa [a7]) hc⟩ V

end

def markAt (b : Nat → Nat) (q s c : Nat) : Nat := b (b (q + 18) + moAt b q s + c)

structure LevSays (ps : List Name) (us : List RawLevel) (T : Nat → Option Tree) (b : Nat → Nat) (q z p : Nat) : Prop where
  zero : z = 1 ↔ IsZero ps us T (b (q + 5))
  one : p ≠ 0 → LevelLe (.succ .zero) ((lvAt T (b (q + 5))).subst ps us)
  marks : z = 1 → ∀ s < b (q + 3), ∀ c < b (b (q + 4) + 16 * s + 3), Marks ps us T b (markAt b q s c) (b (b (q + 4) + 16 * s + 4) + 16 * c)

/-- Locals: 0 block. Leaves 2 as `z` and 1 as `p` of `LevSays`. -/
def levP : Stmt :=
  zeroP 1 (at_ (&0) 5) ;; 1 ≔ L .lh (&1) ;; when (&2 ≐ #1) (upto 3 (at_ (&0) 3) (4 ≔ at_ (&0) 4 ⊞ .shl 4 (&3) ;;
    upto 5 (at_ (&4) 3) (6 ≔ at_ (&4) 4 ⊞ .shl 4 (&5) ;; 7 ≔ L .bs (at_ (&0) 18 ⊞ L .bs (at_ (&0) 16 ⊞ &3) ⊞ &5) ;; marksP)))

section
variable (T : Terms B) (C : ∀ k < n, StepCalls B P k) (Z : ∀ k < n, ZeroSpec B P k) (O : OneSpec B) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
  (hb : Spares P S ([.bs]) ([])) (hS : Fn.linst ∈ S) {As : List Tree} (h : In B ps us I b As m G) {Q : Mem → Loc → Prop}
include T C Z O hO hb hS h

theorem wp_lev {q : Nat} (h0 : l 0 = q)
    (hQ : ∀ m' l', Ends B ps us I b m G As (fun _ _ => LevSays ps us G.term b q (l' 2) (l' 1)) m' → l' 0 = q → Q m' l') :
    wp P (fun _ => True) n levP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  refine wp_seq (wp_zero T C Z O hO hb hS h (t := b (q + 5)) (by ev [at_, h0]; simp only [h.bs]) fun m₁ l₁ E V z one => wp_seq (wp_set ?_))
  obtain ⟨G₁, S₁, i₁, -⟩ := E
  have T₁ : G₁.term = G.term := S₁.step.grow.ghost.term
  obtain ⟨l₂, e₂⟩ : ∃ l₂, l₂ = set l₁ 1 (Exp.eval m₁ l₁ (L .lh (&1))) := ⟨_, rfl⟩
  rw [← e₂]
  have a0 : l₂ 0 = q := by rw [e₂]; simp [set, V 0 (by decide) (by decide), h0]
  have a1 : l₂ 1 = rd m₁ .lh (l₁ 1) := by rw [e₂]; simp [set, Exp.eval]
  have a2 : l₂ 2 = l₁ 2 := by rw [e₂]; simp [set]
  rw [← a1] at one; rw [← a2] at z
  have low : ∀ {l' : Loc} {y v : Nat}, 3 ≤ y → (∀ y < 3, l' y = l₂ y) → ∀ x < 3, set l' y v x = l₂ x := fun {l' y v} hy h x hx => by
    simp only [set, show x ≠ y by omega, ite_false]; exact h x hx
  refine wp_when (fun _ => wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G₁) (i := 3) (N := b (q + 3)) (As := fun _ => As)
    (V := fun l' => ∀ y < 3, l' y = l₂ y)
    (C := fun s _ _ => ∀ c < b (b (q + 4) + 16 * s + 3), Marks ps us G.term b (markAt b q s c) (b (b (q + 4) + 16 * s + 4) + 16 * c))
    (fun _ => Stays.pure _) i₁ (by simp [set, Exp.eval]) (low (Nat.le_refl _) fun _ _ => rfl) ?_ ?_ fun m₃ l₃ E V₃ _ => ?_)))
    fun hc => hQ _ _ ⟨G₁, S₁, i₁, z, one, fun e => absurd e hc⟩ a0
  · intro m' G' l' s i' V' e3 _
    simp only [Cnd.holds]
    ev [at_, (V' 0 (by decide)).trans a0, e3]; simp only [i'.bs]
  · intro k hk m₃ G₃ l₃ s hs i₃ T₃ V₃ e3
    have q0 := (V₃ 0 (by decide)).trans a0
    have q4 := b32 (q + 4); have q3 := b32 (q + 3)
    have e4 : Exp.eval m₃ l₃ (at_ (&0) 4 ⊞ .shl 4 (&3)) = b (q + 4) + 16 * s := by
      have : Exp.eval m₃ l₃ (at_ (&0) 4) = b (q + 4) := by ev [at_, q0]; simp only [i₃.bs]
      simp only [Exp.eval, e3, this]; omega
    refine wp_seq (wp_seq (wp_set ?_))
    rw [e4]
    obtain ⟨p, hp⟩ : ∃ p, p = b (q + 4) + 16 * s := ⟨_, rfl⟩
    rw [← hp]
    obtain ⟨l₄, e₄⟩ : ∃ l₄, l₄ = set l₃ 4 p := ⟨_, rfl⟩
    rw [← e₄]
    have V₄ : ∀ y < 4, l₄ y = l₃ y := fun y hy => by rw [e₄]; simp [set, show y ≠ 4 by omega]
    have p4 : l₄ 4 = p := by rw [e₄]; simp [set]
    have low5 : ∀ {l' : Loc} {y v : Nat}, 5 ≤ y → (∀ y < 5, l' y = l₄ y) → ∀ x < 5, set l' y v x = l₄ x := fun {l' y v} hy h x hx => by
      simp only [set, show x ≠ y by omega, ite_false]; exact h x hx
    refine wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G₃) (i := 5) (N := b (p + 3)) (As := fun _ => As)
      (V := fun l' => ∀ y < 5, l' y = l₄ y) (C := fun c _ _ => Marks ps us G.term b (markAt b q s c) (b (p + 4) + 16 * c))
      (fun _ => Stays.pure _) i₃ (by simp [set, Exp.eval]) (low5 (Nat.le_refl _) fun _ _ => rfl) ?_ ?_ fun m₅ l₅ E V₅ _ => ?_))
    · intro m' G' l' c i' V' e5 _
      simp only [Cnd.holds]
      ev [at_, (V' 4 (by decide)).trans p4, e5]; simp only [i'.bs]
    · intro k' hk' m₅ G₅ l₅ c hc i₅ T₅ V₅ e5
      have p4 := (V₅ 4 (by decide)).trans p4
      have q0 := ((V₅ 0 (by decide)).trans (V₄ 0 (by decide))).trans q0
      have e3 := ((V₅ 3 (by decide)).trans (V₄ 3 (by decide))).trans e3
      have c4 := b32 (p + 4); have c3 := b32 (p + 3)
      have e6 : Exp.eval m₅ l₅ (at_ (&4) 4 ⊞ .shl 4 (&5)) = b (p + 4) + 16 * c := by
        have : Exp.eval m₅ l₅ (at_ (&4) 4) = b (p + 4) := by ev [at_, p4]; simp only [i₅.bs]
        simp only [Exp.eval, e5, this]; omega
      refine wp_seq (wp_seq (wp_set (wp_seq (wp_set ?_))))
      rw [e6]
      have e7 : Exp.eval m₅ (set l₅ 6 (b (p + 4) + 16 * c)) (L .bs (at_ (&0) 18 ⊞ L .bs (at_ (&0) 16 ⊞ &3) ⊞ &5)) = markAt b q s c := by
        have h0 : set l₅ 6 (b (p + 4) + 16 * c) 0 = q := by simp [set, q0]
        have h3 : set l₅ 6 (b (p + 4) + 16 * c) 3 = s := by simp [set, e3]
        have h5 : set l₅ 6 (b (p + 4) + 16 * c) 5 = c := by simp [set, e5]
        ev [at_, h0, h3, h5]; simp only [i₅.bs]; rfl
      rw [e7]
      refine wp_marks T (fun i hi => C i (by omega)) (fun i hi => Z i (by omega)) O hO hb hS i₅ (c := b (p + 4) + 16 * c) (w := markAt b q s c)
        (by simp [set]) (by simp [set]) fun m₆ l₆ E V₆ => wp_set ⟨?_, low5 (Nat.le_refl _) fun y hy => ?_, ?_⟩
      · rwa [T₅, T₃, T₁] at E
      · rw [V₆ y (by omega)]
        simp only [set, show y ≠ 7 by omega, show y ≠ 6 by omega, ite_false]; exact V₅ y hy
      · simp only [set, Exp.eval, ite_true, V₆ 5 (by decide)]; simp [e5]; omega
    · refine wp_set ⟨hp ▸ E, low (Nat.le_refl _) fun y hy => (V₅ y (by omega)).trans ((V₄ y (by omega)).trans (V₃ y hy)), ?_⟩
      simp only [set, Exp.eval, ite_true, V₅ 3 (by decide), V₄ 3 (by decide), e3]; omega
  · obtain ⟨G₃, S₃, i₃, H⟩ := E
    have b1 := V₃ 1 (by decide); have b2 := V₃ 2 (by decide)
    refine hQ _ _ ⟨G₃, S₁.trans S₃ (Nat.le_refl _) (Nat.le_refl _), i₃, ?_⟩ ((V₃ 0 (by decide)).trans a0)
    rw [b1, b2]
    exact ⟨z, one, fun _ => H⟩

end

end Soulgem.R.Blk
