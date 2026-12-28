module

public import Soulgem.Checker.Equality.World1

@[expose] public section

namespace Soulgem

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful]

namespace Tree

def pad (A : Tree) : Nat → Tree
  | 0 => A
  | n + 1 => .letE (.sort (.succ .zero)) (.sort .zero) (pad A n)

theorem le_pad (A : Tree) (n : Nat) : n ≤ sizeOf (pad A n) := by
  induction n with
  | zero => omega
  | succ n ih => simp only [pad, letE.sizeOf_spec]; omega

theorem pad_atoms (A : Tree) (n : Nat) : (pad A n).atoms = A.atoms := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pad, atoms, ih]

theorem pad_consts (A : Tree) (n : Nat) : (pad A n).consts Φ = A.consts Φ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pad, consts, ih]

theorem pad_closed {A : Tree} (h : A.Closed) (n : Nat) : (pad A n).Closed := by
  induction n with
  | zero => exact h
  | succ n ih => rintro j (h' | h' | h'); exacts [h', h', ih _ h']

theorem inst_of_closed {t : Tree} (h : t.Closed) (a : Tree) : t.inst a = t :=
  instAt_of_reads a t 0 fun j hj => absurd hj (h j)

theorem exists_pad (k : Nat) (A : Tree) (ts : List Tree) : ∃ n, ∀ t ∈ ts, (k, pad A n) ∉ t.atoms := by
  refine ⟨(ts.map sizeOf).sum, fun t ht h => ?_⟩
  have h1 : sizeOf (pad A _) < sizeOf t := sizeOf_atom h
  have h2 := le_pad A (ts.map sizeOf).sum
  have h3 : ∀ l : List Nat, ∀ x ∈ l, x ≤ l.sum := fun l => by
    induction l with
    | nil => simp
    | cons y l ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := ih x hx; omega
  have h3 := h3 _ _ (List.mem_map_of_mem (f := sizeOf) ht)
  omega

end Tree

theorem red_pad {A : Tree} (h : A.Closed) (n : Nat) : Red B (A.pad n) A := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have := zeta_red (B := B) (.sort (.succ .zero)) (.sort .zero) (A.pad n)
    rw [Tree.inst_of_closed (Tree.pad_closed h n)] at this
    exact this.trans ih

namespace World

variable {w : World B} {t u A₁ A₂ u₁ u₂ : Tree}

omit [B.Lawful] in
theorem Sat.pad {A : Tree} (h : w.Sat A) (n : Nat) : w.Sat (A.pad n) := by
  unfold Sat; rw [Tree.pad_atoms, Tree.pad_consts]; exact h

theorem pad_type {A : Tree} (h : A.Closed) (hA : w.IsType A) (n : Nat) : w.IsType (A.pad n) := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    have e : (A.pad n).inst (.sort .zero) = A.pad n := Tree.inst_of_closed (Tree.pad_closed h n) _
    have z := zeta (letE (b := A.pad n) (regular (sort (w := w) room_zero)) (sort room_zero) (by rw [e]; exact ty_typed ih))
    rw [e] at z; exact ty_eq (symm z) ih

theorem Same.unred₂ (h : w.Same u₁ u₂) (h1 : w.Red t u₁) (h2 : w.Red u u₂) (ht : w.Good t) (hu : w.Good u) : w.Same t u :=
  ((h.unred (h1.eq ht)).symm.unred (h2.eq hu)).symm

theorem tyEq_of (g1 : w.Good A₁) (g2 : w.Good A₂) (r1 : w.Red A₁ u₁) (r2 : w.Red A₂ u₂) (h : w.Same u₁ u₂) : w.TyEq A₁ A₂ :=
  (h.unred₂ r1 r2 g1 g2).types

end World

end Soulgem
