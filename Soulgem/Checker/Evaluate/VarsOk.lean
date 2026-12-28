module

public import Soulgem.Checker.Evaluate.SetsOk

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost}

theorem wp_bits {V : Nat → Prop} {J : Nat → Mem → Loc → Prop} {x b W : Nat} {s : Stmt} {l : Loc} {Q : Mem → Loc → Prop}
    (hW : W < 2 ^ 64 ∧ ∀ i < 64, W.testBit i ↔ V (b + i))
    (gap : ∀ p q m l, p ≤ q → (∀ i, p ≤ i → i < q → ¬ V i) → J p m l → J q m l)
    (free : ∀ p m l v, J p m l → J p m (set l x v))
    (body : ∀ k ≤ n, ∀ c m l, l x < 2 ^ 64 → ctz (l x) = c → c < 64 → V (b + c) → J (b + c) m l →
      wp (prog X) (fun _ => True) k s (fun m' l' => J (b + c + 1) m' l' ∧ l' x = l x) m l)
    (h0 : J b m l) (hx : l x = W) (hQ : ∀ m' l', J (b + 64) m' l' → Q m' l') :
    wp (prog X) (fun _ => True) n (eachBit x s) Q m l := by
  refine wp_loop (fun m' l' => ∃ p, b ≤ p ∧ p ≤ b + 64 ∧ J p m' l' ∧ l' x < 2 ^ 64 ∧
    ∀ i, (l' x).testBit i ↔ p ≤ b + i ∧ i < 64 ∧ W.testBit i) ?_ ?_ ?_
  · refine ⟨b, Nat.le_refl _, by omega, h0, hx ▸ hW.1, fun i => ⟨fun h => ⟨by omega, ?_, hx ▸ h⟩, fun h => hx ▸ h.2.2⟩⟩
    by_contra h'
    rw [hx, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hW.1 (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp h')))] at h
    simp at h
  · rintro k hk m' l' ⟨p, p1, p2, j, x1, x2⟩ hc
    have hc : l' x ≠ 0 := hc
    have h64 : l' x % 2 ^ 64 ≠ 0 := by rwa [Nat.mod_eq_of_lt x1]
    obtain ⟨c1, c2, c3⟩ := ctz_spec h64
    obtain ⟨a1, -, a3⟩ := (x2 _).mp c1
    have j' := gap p (b + ctz (l' x)) m' l' a1 (fun i h1 h2 hr => c3 (i - b) (by omega) ((x2 _).mpr
      ⟨by omega, by omega, (hW.2 _ (by omega)).mpr (by rwa [Nat.add_sub_cancel' (by omega)])⟩)) j
    refine wp_seq (wp_mono (body k hk _ m' l' x1 rfl c2 ((hW.2 _ c2).mp a3) j') fun m₂ l₂ ⟨j₂, e⟩ => wp_set ?_)
    evloc [e]
    refine ⟨_, by omega, by omega, free _ _ _ _ j₂, ?_, fun i => ?_⟩
    · exact Nat.xor_lt_two_pow x1 (Nat.mod_lt _ (by decide))
    · rw [drop_testBit h64, x2]
      refine ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨?_, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨by omega, h2, h3⟩, by omega⟩⟩
      have : ¬ i < ctz (l' x) := fun h5 => c3 i h5 ((x2 i).mpr ⟨h1, h2, h3⟩)
      omega
  · rintro m' l' ⟨p, p1, p2, j, -, x2⟩ hc
    have hc : l' x = 0 := by simpa [Cnd.holds, Exp.eval] using hc
    refine hQ _ _ (gap p _ m' l' p2 (fun i h1 h2 hr => ?_) j)
    have := (x2 (i - b)).mpr ⟨by omega, by omega, (hW.2 _ (by omega)).mpr (by rwa [Nat.add_sub_cancel' (by omega)])⟩
    rw [hc] at this; simp at this

theorem wp_words {tt : Tree} {J : Nat → Mem → Loc → Prop} {a n' j b x A N : Nat} {s : Stmt} {l : Loc}
    {Q : Mem → Loc → Prop} (hd : a ≠ j ∧ a ≠ x ∧ a ≠ b ∧ n' ≠ j ∧ n' ≠ x ∧ n' ≠ b ∧ j ≠ x ∧ j ≠ b ∧ b ≠ x)
    (hA : A < 2 ^ 32) (hN : N ≤ 1024)
    (hJ : ∀ p m l, J p m l → l a = A ∧ l n' = N ∧ ∀ i < N, SetWord tt.reads i (wordAt m A i))
    (gap : ∀ p q m l, p ≤ q → (∀ i, p ≤ i → i < q → ¬ tt.reads i) → J p m l → J q m l)
    (free : ∀ p m l v, J p m l → J p m (set l x v) ∧ J p m (set l b v) ∧ J p m (set l j v))
    (body : ∀ k ≤ n, ∀ y c m l, y < N → l b = 64 * y → l x < 2 ^ 64 → ctz (l x) = c → c < 64 → tt.reads (64 * y + c) →
      J (64 * y + c) m l → wp (prog X) (fun _ => True) k s
        (fun m' l' => J (64 * y + c + 1) m' l' ∧ l' x = l x ∧ l' b = l b ∧ l' j = l j) m l)
    (h0 : J 0 m l) (hQ : ∀ m' l', J (64 * N) m' l' → Q m' l') :
    wp (prog X) (fun _ => True) n (eachWord a n' j b x s) Q m l := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hd
  refine wp_seq (wp_set (wp_loop (fun m' l' => l' j ≤ N ∧ J (64 * l' j) m' l') ?_ ?_ ?_))
  · evloc; exact ⟨Nat.zero_le _, (free 0 _ _ _ h0).2.2⟩
  · rintro k hk m' l' ⟨h1, h2⟩ hc
    obtain ⟨e1, e2, hs⟩ := hJ _ _ _ h2
    have hc : l' j < N := by simpa only [Cnd.holds, Exp.eval, e2] using hc
    have eb : l' j * 2 ^ 6 % 2 ^ 64 = 64 * l' j := by omega
    have ej : (l' j + 1) % 2 ^ 64 = l' j + 1 := by omega
    refine wp_seq (readWord_ok (j := l' j) e1 rfl (fun _ => by simp only [Exp.eval, set, d7, ite_false]) hA (by omega)
      (wp_seq (wp_set (wp_seq (wp_bits (V := tt.reads) (b := 64 * l' j) (W := wordAt m' A (l' j))
      (J := fun p m₂ l₂ => J p m₂ l₂ ∧ l₂ b = 64 * l' j ∧ l₂ j = l' j) (hs _ hc)
      (fun p q m l h3 h4 h5 => ⟨gap p q m l h3 h4 h5.1, h5.2⟩)
      (fun p m l v h => ⟨(free p m l v h.1).1, by simp only [set, d9, d7, ite_false]; exact h.2⟩)
      (fun k' hk' c m₂ l₂ x1 x2 x3 x4 h => ?_) ?_ ?_ fun m₂ l₂ h => wp_set ?_)))))
    · refine wp_mono (body k' (by omega) (l' j) c m₂ l₂ hc h.2.1 x1 x2 x3 x4 h.1) fun m₃ l₃ ⟨h3, h4, h5, h6⟩ =>
        ⟨⟨h3, h5.trans h.2.1, h6.trans h.2.2⟩, h4⟩
    · evloc [d7, d8, eb]
      exact ⟨(free _ _ _ _ (free _ _ _ _ h2).1).2.1, trivial, trivial⟩
    · evloc [Ne.symm d9]
    · evloc [h.2.2, ej]
      exact ⟨hc, by rw [Nat.mul_succ]; exact (free _ _ _ _ h.1).2.2⟩
  · rintro m' l' ⟨h1, h2⟩ hc
    obtain ⟨e1, e2, hs⟩ := hJ _ _ _ h2
    have hc : ¬ l' j < N := by simpa only [Cnd.holds, Exp.eval, e2] using hc
    exact hQ _ _ (by rwa [show l' j = N by omega] at h2)

end Soulgem.R
