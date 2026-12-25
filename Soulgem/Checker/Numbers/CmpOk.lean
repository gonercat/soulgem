module

public import Soulgem.Checker.Numbers.RecipeOk

/-! Comparison of two numbers, from the lowest digit up: a later difference overrides. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {X : Fn → Stmt} {n : Nat} {m m₀ m₁ m' : Mem} {G : Ghost}

/-- 0 1 the numbers; 3 5 their cells, 4 6 the lengths; 9 answer: 0 equal, 1 less, 2 greater; 10 the
greater length, 11 digit, 12 13 its values, 16 first free cell. -/
def ncmpP : Stmt :=
  .ite (&0 ≐ &1) (0 ≔ #0) (both ;; 16 ≔ C 1 ;; need (&16 ⊞ #3 ≺ #TOP) ;; getNum 0 3 4 &16 ;; getNum 1 5 6 (&16 ⊞ #1) ;;
  10 ≔ &4 ;; when (&10 ≺ &6) (10 ≔ &6) ;; 9 ≔ #0 ;; 11 ≔ #0 ;;
  .loop (&11 ≺ &10)
    (getDigit 12 3 4 ;; getDigit 13 5 6 ;;
      .ite (&12 ≐ &13) .skip (.ite (&12 ≺ &13) (9 ≔ #1) (9 ≔ #2)) ;; 11 ≔ &11 ⊞ #1) ;;
  0 ≔ &9)

def Cmp (r x y : Nat) : Prop := r = 0 ∧ x = y ∨ r = 1 ∧ x < y ∨ r = 2 ∧ y < x

theorem digits_less {f g : Nat → Nat} (hf : ∀ i, f i < β) {i : Nat} (h : f i < g i) :
    digits f (i + 1) < digits g (i + 1) := by
  have h1 := digits_lt hf i
  have h2 := Nat.mul_le_mul_right (β ^ i) h
  rw [Nat.succ_mul] at h2; simp only [digits]; omega

def CmpSpec (B : Blocks Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G a b x y, Inv m G B →
  IsNum m G a x → IsNum m G b y →
  Runs P n .ncmp [a, b] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ Cmp r x y

theorem ncmp_ok (hX : X .ncmp = ncmpP) (h : LongFns X) (hi : ∀ j < n, InternSpec B (prog X) j) : CmpSpec B (prog X) n := by
  intro m₀ G₀ a b x y hI hx hy
  show wp (prog X) _ n (X .ncmp) _ _ _
  rw [hX]
  refine wp_ite (fun e => wp_set ?_) fun _ => ?_
  · have e : a = b := e
    subst e
    exact ⟨G₀, fun F => .refl hI F, .inl ⟨rfl, hx.only hy⟩⟩
  refine wp_seq (wp_both h.place (fun j hj => (digs_ok h fun k hk => hi k (by omega)).1) (fun F => .refl hI F) hx hy
    fun m G l S K f => ?_)
  replace hx := hx.grow K; replace hy := hy.grow K
  replace hI := (S 0).inv
  refine wp_seq (wp_set (wp_seq (wp_need fun hc => ?_)))
  have hc : (nav m + 3) % 2 ^ 64 < TOP := hc
  have hn := hI.nav
  have ht : nav m + 3 ≤ TOP := by omega
  refine wp_seq (wp_getNum hI (x := x) (s := nav m) (by rw [set, ite_eq_right (by decide), f 0 (by decide)]; exact hx) (.refl _ _ _)
    (by omega) ht (fun _ l' h => h 16 (by decide) (by decide)) (by decide) (by decide) (by decide) fun m₁ l₁ u₁ f₁ o₁ w₁ => ?_)
  have r₁ : l₁ 16 = nav m := f₁ 16 (by decide) (by decide)
  have v₁ : Upto (nav m) 3 m m₁ := u₁.wide (Nat.le_refl _) (by omega)
  refine wp_seq (wp_getNum hI (x := y) (s := nav m + 1)
    (by rw [f₁ 1 (by decide) (by decide), set, ite_eq_right (by decide), f 1 (by decide)]; exact hy) v₁
    (by omega) ht (fun _ l' h => by
      evloc; rw [h 16 (by decide) (by decide), r₁]; omega) (by decide) (by decide) (by decide) fun m₂ l₂ u₂ f₂ o₂ w₂ => ?_)
  have u₂' : Upto (nav m) 3 m m₂ := v₁.trans (u₂.wide (by omega) (by omega))
  have o₁ := o₁.upto u₂ (by omega)
  rw [← f₂ 3 (by decide) (by decide), ← f₂ 4 (by decide) (by decide)] at o₁
  have k1 := o₁.le; have k2 := o₂.le
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₃ l₃ => m₃ = m₂ ∧ (∀ y, y ≠ 10 → l₃ y = l₂ y) ∧
    l₂ 4 ≤ l₃ 10 ∧ l₂ 6 ≤ l₃ 10 ∧ l₃ 10 < 2 ^ 33) ?_ ?_)))
  · refine wp_when (fun h => wp_set ⟨rfl, fun y h1 => by simp only [set, h1, ite_false], ?_⟩) fun h =>
      ⟨rfl, fun y h1 => by simp only [set, h1, ite_false], ?_⟩ <;>
      evloc at h ⊢ <;> omega
  rintro m₃ l₃ ⟨rfl, f₃, e1, e2, e3⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  refine wp_loop (fun m' l' => m' = m₃ ∧ (∀ y, 2 < y → y < 7 → l' y = l₂ y) ∧ l' 10 = l₃ 10 ∧ ∃ i ≤ l₃ 10, l' 11 = i ∧
    Cmp (l' 9) (digits (pad (cells m₃ (l₂ 3)) (l₂ 4)) i) (digits (pad (cells m₃ (l₂ 5)) (l₂ 6)) i)) ?_ ?_ ?_
  · refine ⟨rfl, fun y h1 h2 => ?_, rfl, 0, Nat.zero_le _, rfl, .inl ⟨rfl, rfl⟩⟩
    simp only [set]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact f₃ y (by omega)
  · rintro k - m' l' ⟨rfl, f, e10, i, hi, e11, hs⟩ hc
    evloc [e10, e11] at hc
    refine wp_seq (wp_get e11 (by rw [f 3 (by decide) (by decide)]; omega) (wp_seq (wp_get (i := i) ?_ ?_ (wp_seq ?_))))
    · simp only [set, Nat.reduceEqDiff, ite_false, e11]
    · simp only [set, Nat.reduceEqDiff, ite_false, f 5 (by decide) (by decide)]; omega
    simp only [set, Nat.reduceEqDiff, ite_false, f 3 (by decide) (by decide), f 4 (by decide) (by decide),
      f 5 (by decide) (by decide), f 6 (by decide) (by decide)]
    generalize hd : pad (cells m' (l₂ 3)) (l₂ 4) = d at hs ⊢
    generalize hd' : pad (cells m' (l₂ 5)) (l₂ 6) = d' at hs ⊢
    have bd : ∀ i, d i < β := fun i => hd ▸ pad_lt _ _ _ i
    have bd' : ∀ i, d' i < β := fun i => hd' ▸ pad_lt _ _ _ i
    refine wp_mono (Q' := fun m₄ l₄ => m₄ = m' ∧ (∀ y, y ≠ 9 → y ≠ 12 → y ≠ 13 → l₄ y = l' y) ∧
      Cmp (l₄ 9) (digits d (i + 1)) (digits d' (i + 1))) ?_ ?_
    · refine wp_ite (fun h => wp_skip ⟨rfl, fun y h1 h2 h3 => by simp only [set, h2, h3, ite_false], ?_⟩) fun h =>
        wp_ite (fun h' => wp_set ⟨rfl, fun y h1 h2 h3 => by simp only [set, h1, h2, h3, ite_false], .inr (.inl ⟨rfl, ?_⟩)⟩)
          fun h' => wp_set ⟨rfl, fun y h1 h2 h3 => by simp only [set, h1, h2, h3, ite_false], .inr (.inr ⟨rfl, ?_⟩)⟩
      · evloc at h
        simp only [set, Nat.reduceEqDiff, ite_false, digits, h]
        exact hs.imp (fun h => ⟨h.1, by omega⟩) fun h => h.imp (fun h => ⟨h.1, by omega⟩) fun h => ⟨h.1, by omega⟩
      all_goals evloc at h h'
      · exact digits_less bd h'
      · exact digits_less bd' (by omega)
    · rintro m₄ l₄ ⟨rfl, g, hs'⟩
      refine wp_set ⟨rfl, fun y h1 h2 => ?_, ?_, i + 1, hc, ?_, hs'⟩
      · rw [set, ite_eq_right (by omega), g y (by omega) (by omega) (by omega)]; exact f y h1 h2
      · exact (g 10 (by decide) (by decide) (by decide)).trans e10
      · evloc; rw [g 11 (by decide) (by decide) (by decide), e11]; omega
  · rintro m' l' ⟨rfl, f, e10, i, hi, e11, hs⟩ hc
    evloc [e10, e11] at hc
    obtain rfl : i = l₃ 10 := by omega
    rw [o₁.pad e1, o₂.pad e2] at hs
    exact wp_set ⟨_, fun F => (S F).trans (free_step hI ⟨fun c i h _ _ => u₂' c i fun e => .inl (h e), u₂'.keeps ht,
      Nat.le_of_eq (u₂' _ _ (by simp)).symm, Nat.le_trans (Nat.le_of_eq (u₂' _ _ (by simp))) hn⟩ F) (Nat.le_refl _), hs⟩

end Soulgem.R
