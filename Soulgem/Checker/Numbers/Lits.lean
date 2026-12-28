module

public import Soulgem.Checker.Numbers.RecipeOk
public import Soulgem.Checker.Evaluate.Mods

/-! Digits from outside: a number copied from a column, and one more digit of a literal in the file. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost}

/-- 0 first cell in column `c`, 1 count; 9 10 cells and length of the result, 11 cell, 15 digit. -/
def numP (c : Col) : Stmt :=
  9 ≔ C 1 ;; 10 ≔ &1 ;; need (#0 ≺ &10 ⋏ &9 ⊞ &10 ≺ #TOP ⋏ &10 ≺ #maxDigits) ;; 11 ≔ #0 ;;
  .loop (&11 ≺ &10) (15 ≔ L c (&0 ⊞ &11) ;; .store .av (&9 ⊞ &11) &15 ;; 11 ≔ &11 ⊞ #1) ;; trim ;; newP ownP

/-- `k` cells of column `c` from `p` on, as digits. -/
def digitsAt (m : Mem) (c : Col) (p k : Nat) : Nat := digits (fun i => rd m c (p + i)) k

theorem num_ok {c : Col} (hc : c ≠ .av) (hs : c.size = 2 ^ 32) (hp : X .place = placeP) (hi : ∀ j < n, InternSpec B (prog X) j) (hI : Inv m G B) {l : Loc} :
    wp (prog X) (fun _ => True) n (numP c) (fun m' l' => NumPost B m G (digitsAt m c (l 0) (l 1)) m' (l' 0)) m l := by
  have hn := hI.nav
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun ⟨h0, h1, h2⟩ => wp_seq (wp_set (wp_seq ?_)))))))
  evloc at h0 h1 h2
  have h1 : (nav m + l 1) % 2 ^ 64 < TOP := h1
  have h2 : l 1 < 2 ^ 22 := h2
  have ht : nav m + l 1 < TOP := by omega
  refine wp_loop (fun m' l' => Upto (nav m) (l 1) m m' ∧ l' 0 = l 0 ∧ l' 9 = nav m ∧ l' 10 = l 1 ∧ ∃ i ≤ l 1, l' 11 = i ∧
    ∀ j < i, cells m' (nav m) j = rd m c (l 0 + j)) ?_ ?_ ?_
  · refine ⟨.refl _ _ _, ?_, ?_, ?_, 0, Nat.zero_le _, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ <;> loc <;> rfl
  · rintro k - m' l' ⟨u, a0, a9, a10, i, hi, a11, a⟩ hc'
    evloc [a10, a11] at hc'
    refine wp_seq (wp_set (wp_seq (wp_store (wp_set ?_))))
    evloc [a0, a9, a11]
    rw [Nat.mod_eq_of_lt (by omega : nav m + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
    have e : rd m' c ((l 0 + i) % 2 ^ 64) = rd m c (l 0 + i) := by
      rw [u c _ (absurd · hc)]; simp only [rd]; rw [show (l 0 + i) % 2 ^ 64 % 2 ^ 32 = (l 0 + i) % 2 ^ 32 by omega]
    obtain ⟨c1, c2⟩ := cells_wr (z := nav m) (k := i) (N := l 1) (m := m') (v := rd m' c ((l 0 + i) % 2 ^ 64)) (by omega) hc'
    refine ⟨u.trans (Upto.wr _ (Nat.le_add_right _ _) (by omega) (by omega)), ?_, ?_, ?_, i + 1, hc', ?_, fun j hj => ?_⟩
    · trivial
    · trivial
    · trivial
    · trivial
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [c2 j (by omega) (by omega)]; exact a j hj
      · rw [c1, e, Nat.mod_eq_of_lt (hs ▸ rd_lt m c _)]
  · rintro m' l' ⟨u, a0, a9, a10, i, hi', a11, a⟩ hc'
    evloc [a10, a11] at hc'
    obtain rfl : i = l 1 := by omega
    refine wp_seq (wp_trim (v := digitsAt m c (l 0) (l 1)) a9 (by omega) (by omega) (by rw [a10]; exact digits_congr a) fun l₂ f p1 p2 p3 => ?_)
    have e9 : l₂ 9 = nav m := (f 9 (by decide)).trans a9
    have S := free_step hI (Result.digits (fun c i h => u c i fun e => .inl (h e)) (u.keeps (Nat.le_of_lt ht)) hn)
    have en : nav m' = nav m := u _ _ (by simp)
    refine wp_newnum hp hi S p1 (by omega) (by rw [e9]; exact p3) (fun m₃ l₄ S₃ _ o g c0 p3 => ?_) fun _ _ h => h
    have g9 := g 9 (by decide) (by decide) (by decide); have g10 := g 10 (by decide) (by decide) (by decide)
    have en₃ : nav m₃ = nav m := (o .gl (by decide) 1).trans en
    rw [← g9, ← g10] at p3
    exact wp_mono (wp_ownnum hi (S₃ 0).inv (by omega) (by omega) p3) fun _ _ h => NumPost.is S₃ h

end Soulgem.R
