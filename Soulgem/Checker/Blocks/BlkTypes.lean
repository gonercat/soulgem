module

public import Soulgem.Checker.Blocks.BlkClose

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

theorem boundAt_length {T : Nat → Option Tree} {n p : Nat} : (boundAt T b n p).length = n := by simp [boundAt]

theorem boundAt_take {T : Nat → Option Tree} {n p s : Nat} (h : s ≤ n) : (boundAt T b n p).take s = boundAt T b s p := by
  simp [boundAt, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem boundAt_succ {T : Nat → Option Tree} {p s : Nat} : boundAt T b (s + 1) p = boundAt T b s p ++ [tmAt T (b (p + 16 * s + 6))] := by
  simp [boundAt, List.range_succ]

def Holds3 (b : Nat → Nat) (l : Loc) (ys : List Nat) (e : Exp) (v : Nat) : Prop :=
  ∀ (m : Mem) (l' : Loc), (∀ i, rd m .bs i = b i) → (∀ y, y ∉ ys → l' y = l y) → e.eval m l' = v

def TypeOk (B : Blocks Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (Γ : List Tree)
    (r p s : Nat) (m : Mem) (G : Ghost) : Prop :=
  tmAt T (b (p + 16 * s + 6)) = (tmAt T (b (p + 16 * s))).lift s 0 ∧ OnlyAt b Γ.length r 2 Γ.length (tmAt T (b (p + 16 * s))) ∧
    SortedAt B ps us I (Γ ++ boundAt T b s p) (tmAt T (b (p + 16 * s + 6))) (lvAt T (b (p + 16 * s + 8))) m G

theorem TypeOk.stays (T : Nat → Option Tree) (Γ : List Tree) (r p s : Nat) : Stays B (TypeOk B ps us I T b Γ r p s) :=
  Stays.and (Stays.pure _) (Stays.and (Stays.pure _) (SortedAt.stays _ _ _))

theorem wp_types (N : Naming) [CmpHost N B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
    (hP : P .bstep = bstepP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {Γ : List Tree} (h : In B ps us I b Γ.reverse m G)
    {nt p r : Nat} {en ep er : Exp} (h1 : Holds3 b l ([8, 9, 10, 13]) en nt) (h2 : Holds3 b l ([8, 9, 10, 13]) ep p) (h3 : Holds3 b l ([8, 9, 10, 13]) er r)
    (hk : l 2 = Γ.length) (hd : l 13 = Γ.length) (hn : nt < 2 ^ 32) (hp : p < 2 ^ 32) (hr : r < 2 ^ 32) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', (∀ y, y ∉ [8, 9, 10, 13] → l' y = l y) → l' 13 = Γ.length + nt →
      Ends B ps us I b m G (Γ ++ boundAt G.term b nt p).reverse (fun m' G' => ∀ s < nt, TypeOk B ps us I G.term b Γ r p s m' G') m' → Q m' l') :
    wp P (fun _ => True) n (typesP en ep er) Q m l := by
  have hG : ∀ {s : Nat} {m' G'}, In B ps us I b (Γ ++ boundAt G.term b s p).reverse m' G' → Γ.length + s < 2 ^ 24 := fun h => by
    obtain ⟨_, _, c, _⟩ := h.ctx
    have := c.lt; simp only [List.length_reverse, List.length_append, boundAt_length, border] at this; omega
  have key : ∀ l' v y, (∀ z, z ∉ [8, 9, 10, 13] → l' z = l z) → y ∈ [8, 9, 10, 13] → ∀ z, z ∉ [8, 9, 10, 13] → set l' y v z = l z := by
    intro l' v y h hy z hz
    have e : z ≠ y := by rintro rfl; exact hz hy
    simp only [set, e, ite_false]; exact h z hz
  refine wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G) (i := 8) (N := nt)
    (As := fun s => (Γ ++ boundAt G.term b s p).reverse) (V := fun l' => (∀ y, y ∉ [8, 9, 10, 13] → l' y = l y) ∧ l' 13 = Γ.length + l' 8)
    (C := TypeOk B ps us I G.term b Γ r p) (TypeOk.stays _ _ _ _) (by simpa [boundAt] using h) (by simp [set, Exp.eval])
    ⟨key l _ 8 (fun _ _ => rfl) (by decide), by simp [set, Exp.eval, hd]⟩ ?_ ?_ ?_))
  · intro m' G' l' s h' V hi _
    simp [Cnd.holds, h1 m' l' h'.bs V.1, Exp.eval, hi]
  · rintro k hk' m₁ G₁ l₁ s hs i₁ T₁ ⟨V, a13⟩ hi
    rw [hi] at a13
    have b32 : ∀ i, b i < 2 ^ 32 := fun i => i₁.bs i ▸ rd_lt m₁ .bs i
    have e9 : (nth ep (&8)).eval m₁ l₁ = p + 16 * s := by
      simp only [Exp.eval, h2 m₁ l₁ i₁.bs V, hi]; omega
    have ad : ∀ i < 16, (p + 16 * s + i) % 2 ^ 64 = p + 16 * s + i := fun i hi => by omega
    refine wp_seq (wp_seq (wp_set (wp_seq ?_)))
    rw [e9]
    refine wp_bstep T (fun i hi => C i (by omega)) hO hP hb hbS i₁ (by simp [Exp.eval, set, a13, boundAt_length]; omega) fun m₂ As' fs hd' E => ?_
    simp only [Exp.eval, set, i₁.bs, ad, T₁, Nat.reduceEqDiff, Nat.reduceLT, ite_true, ite_false] at hd'
    have fin : ∀ {A v} gs, As' = A :: (Γ ++ boundAt G.term b s p).reverse → G.term (b (p + 16 * s + 6)) = some A →
        G.term (b (p + 16 * s + 8)) = some (.sort v) → Lies A (Γ ++ boundAt G.term b s p).reverse.length →
        fs = .sort (Γ ++ boundAt G.term b s p).reverse A v :: gs →
        wp P (fun _ => True) k (liftP (at' (&9) 7) (at' (&9) 0) (at' (&9) 6) #0 (&8) ;; onlyP 10 (at' (&9) 0) (&2) (&2) er (at' (&9) 10) 2)
          (fun m' l' => wp P (fun _ => True) k (8 ≔ &8 ⊞ #1) (fun m' l' => Ends B ps us I b m₁ G₁ (Γ ++ boundAt G.term b (s + 1) p).reverse
            (TypeOk B ps us I G.term b Γ r p s) m' ∧ ((∀ y, y ∉ [8, 9, 10, 13] → l' y = l y) ∧ l' 13 = Γ.length + l' 8) ∧ l' 8 = s + 1) m' l') m₂
          (set (set l₁ 9 (p + 16 * s)) 13 As'.length) := by
      rintro A v gs rfl t1 t2 t3 rfl
      obtain ⟨G₂, S₂, h5, h6⟩ := E
      have T₂ := S₂.step.grow.ghost.term.trans T₁
      have a1 : tmAt G.term (b (p + 16 * s + 6)) = A := by simp [tmAt, t1]
      have a2 : lvAt G.term (b (p + 16 * s + 8)) = v := by simp [lvAt, t2]
      have h7 := h6 _ List.mem_cons_self
      have i₂ : In B ps us I b (Γ ++ boundAt G.term b (s + 1) p).reverse m₂ G₂ := by
        rw [boundAt_succ, a1, ← List.append_assoc, List.reverse_append]; exact h5
      have sorted : SortedAt B ps us I (Γ ++ boundAt G.term b s p) (tmAt G.term (b (p + 16 * s + 6))) (lvAt G.term (b (p + 16 * s + 8))) m₂ G₂ := by
        rw [a1, a2]
        exact ⟨by rwa [List.length_reverse] at t3, fun o => by simpa [Found1.Holds] using h7.1 o, h7.2 A (by simp [Found1.terms])⟩
      have hlt := hG i₂
      have ad0 : (p + 16 * s) % 2 ^ 64 = p + 16 * s := by omega
      have V₂ := key _ (A :: (Γ ++ boundAt G.term b s p).reverse).length 13 (key l₁ (p + 16 * s) 9 V (by decide)) (by decide)
      refine wp_seq (wp_lift N i₂.inv (s := s) (d := 0) (by exact rd_lt _ _ _) (by exact rd_lt _ _ _) (by simp [Exp.eval, set, hi]) rfl fun g t hg ht hgt => ?_)
      rw [show (at' (&9) 0).eval m₂ (set (set l₁ 9 (p + 16 * s)) 13 (A :: (Γ ++ boundAt G.term b s p).reverse).length) = b (p + 16 * s) by
        simp [Exp.eval, set, i₂.bs, ad0]] at hg
      simp only [Exp.eval, set, i₂.bs, ad, T₂, Nat.reduceEqDiff, Nat.reduceLT, ite_true, ite_false, ad0] at hg ht
      have hg' : tmAt G.term (b (p + 16 * s)) = g := by simp [tmAt, hg]
      refine wp_only N i₂.inv (t := b (p + 16 * s)) (d := Γ.length) (k := Γ.length) (r := r) (T₂ ▸ hg) ?_ ?_ ?_ ?_ (Nat.le_refl _) (by omega) (by omega) (by decide)
        fun a honly => wp_set ⟨⟨G₂, S₂, i₂, ?_, ?_, sorted⟩, ⟨?_, ?_⟩, ?_⟩
      · intro a; simp [Exp.eval, set, i₂.bs, ad0]
      · intro a; simp [Exp.eval, set, V 2 (by decide), hk]
      · intro a; simp [Exp.eval, set, V 2 (by decide), hk]
      · intro a; exact h3 _ _ i₂.bs (key _ a 10 V₂ (by decide))
      · rw [hg', ← hgt]; simp [tmAt, ht]
      · rw [hg']; exact fun j hj hc => honly j hj (by rwa [i₂.bs])
      · exact key _ _ 8 (key _ a 10 V₂ (by decide)) (by decide)
      · simp [set, Exp.eval, hi, boundAt_length]; omega
      · simp [set, Exp.eval, hi]; omega
    cases hd' with
    | bind t1 t2 t3 => exact fin _ rfl t1 t3 t2 rfl
    | bound t1 t2 t3 t4 => exact fin _ rfl t1 t3 t2 rfl
    | eq _ _ _ _ _ h => omega
  · rintro m' l' E ⟨V, a13⟩ hi
    exact hQ m' l' V (by rw [a13, hi]) E

end Soulgem.R.Blk
