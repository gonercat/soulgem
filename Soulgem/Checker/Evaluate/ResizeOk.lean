module

public import Soulgem.Checker.Evaluate.Spec

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {X P : Fn → Stmt} {n : Nat}

def Stmt.onlyCol (c : Col) : Stmt → Bool := all fun
  | .store c' _ _ => decide (c' = c)
  | .call .. => false
  | _ => true

theorem wp_only {c : Col} {s : Stmt} (h : s.onlyCol c) {m : Mem} {l : Loc} {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', (∀ c', c' ≠ c → ∀ i, rd m' c' i = rd m c' i) → Q m' l') :
    wp P (fun _ => True) n s Q m l :=
  wp_mono (wp_all (J := fun m' _ => ∀ c', c' ≠ c → ∀ i, rd m' c' i = rd m c' i) (fun _ j => j)
    (fun h j c' hc i => (rd_wr_col (by cases of_decide_eq_true h; exact hc) ..).trans (j c' hc i))
    (fun _ _ => fun h _ => absurd (show false = true from h) nofun) (fun _ => trivial) h
    fun _ _ _ => rfl) hQ

theorem resize_ok : ResizeSpec B (prog X) n := by
  intro m G hI
  unfold Runs; show wp _ _ n resizeP _ _ _
  unfold resizeP
  refine wp_seq (wp_set (wp_seq (wp_need fun h => wp_seq (wp_store ?_))))
  evloc at *
  obtain ⟨h1, h2⟩ := h
  generalize (rd m .gl 5 + rd m .gl 5) % 2 ^ 64 = a at *
  generalize e1 : (a + 1) % 2 ^ 64 = b at *
  have g : ∀ c i, c ≠ .gl ∨ i % 2 ^ 32 ≠ 5 → rd (wr m .gl 5 b) c i = rd m c i := fun c i h => by
    rw [rd_wr, ite_eq_right]; rintro ⟨h3, h4⟩; exact h.elim (· h3) (· h4)
  have g5 : rd (wr m .gl 5 b) .gl 5 = b := by
    rw [rd_wr_same]; exact Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))
  have I₁ := hI (wr m .gl 5 b) g (by rw [g5]; change rd m .gl 0 ≤ _ ∧ _; omega)
  refine wp_only (c := .sl) (by decide) fun m' _ e => ?_
  generalize wr m .gl 5 b = m₁ at *
  have e' : ∀ c i, c ≠ .sl → c ≠ .gl ∨ i % 2 ^ 32 ≠ 5 → rd m' c i = rd m c i := fun c i h1 h2 =>
    (e c h1 i).trans (g c i h2)
  have T := table_step (H := G.hist) I₁ id (fun c hc => e c fun h => hc (by subst h; decide))
    (fun i _ _ => e _ (by decide) i) (fun _ _ => .inl)
    (by rw [show ser m' = ser m₁ from e _ (by decide) 2]; exact ⟨Nat.le_refl _, I₁.ser⟩)
    (fun i => .inl fun c hc => e c (by rintro rfl; simp at hc) i) (fun v _ => .inl (e _ (by decide) v))
    (fun i => .inl fun c hc => e c (by rintro rfl; simp at hc) i) fun v _ _ => e _ (by decide) v
  refine ⟨fun F => ?_, fun i _ _ => e' _ i (by decide) (.inl (by decide))⟩
  exact ⟨T.1, ⟨.refl G, Nat.le_of_eq (e' _ 0 (by decide) (.inr (by decide))).symm,
    Nat.le_of_eq (e' _ 1 (by decide) (.inr (by decide))).symm,
    fun _ c hc => e' c _ (by rintro rfl; simp at hc) (.inl (by rintro rfl; simp at hc)),
    fun _ => e' _ _ (by decide) (.inl (by decide)),
    fun c hc i => e' c i (by rintro rfl; simp at hc) (.inl (by rintro rfl; simp at hc)),
    fun _ => e' _ _ (by decide) (.inl (by decide))⟩,
    fun _ _ => e' _ _ (by decide) (.inl (by decide)), fun _ _ => e' _ _ (by decide) (.inl (by decide)),
    e' _ 3 (by decide) (.inr (by decide)), e' _ 4 (by decide) (.inr (by decide))⟩

end Soulgem.R
