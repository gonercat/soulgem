module

public import Soulgem.Checker.Blocks.InCxt
public import Soulgem.Checker.Blocks.VarsOk

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ps : List Name} {ls : List RawLevel} {r : Nat → Nat} {ρ : Nat → Tree}

namespace Spelt

theorem close {t u : Tree} (h : Spelt t u) (ρ : Nat → Tree) (d : Nat) : Spelt (t.close ρ d) (u.close ρ d) := by
  induction h generalizing d with
  | refl => exact .refl _
  | app _ _ h1 h2 => exact .app (h1 d) (h2 d)
  | lam _ _ h1 h2 => exact .lam (h1 d) (h2 _)
  | pi _ _ h1 h2 => exact .pi (h1 d) (h2 _)
  | sort h => exact .sort h
  | const h => exact .const h
  | proj _ h => exact .proj (h d)
  | letE _ _ _ h1 h2 h3 => exact .letE (h1 d) (h2 d) (h3 _)

theorem consts_eq {t u : Tree} (h : Spelt t u) : t.consts Φ = u.consts Φ := by
  induction h with
  | refl | sort | const => rfl
  | proj _ ih => simp only [Tree.consts, ih]
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => simp only [Tree.consts, h1, h2]
  | letE _ _ _ h1 h2 h3 => simp only [Tree.consts, h1, h2, h3]

theorem eqF {t u v : Tree} (h : Spelt t u) (h1 : EqF B u v) : EqF B t v := fun w st sv a b A C ha hb =>
  h1 w ⟨h.consts_eq (Φ := Φ) ▸ st.1, h.atoms_eq ▸ st.2⟩ sv a b A C ((h.go _ _ _).symm.trans ha) hb

end Spelt

namespace Tree

theorem closed_atomAt (σ : List (Nat × Tree)) (i : Nat) : (atomAt σ i).Closed := by
  unfold atomAt; split <;> exact fun _ h => h

theorem lift_close (hρ : ∀ i, (ρ i).Closed) (s : Nat) (t : Tree) (c : Nat) :
    (t.lift s c).close ρ (c + s) = (t.close ρ c).lift s c := by
  induction t generalizing c with
  | bvar i =>
    by_cases h : i < c
    · simp [lift, close, h, show i < c + s by omega]
    · simp only [lift, close, ite_eq_right h, show ¬ i + s < c + s by omega, ite_false, Nat.add_sub_add_right]
      exact (lift_low fun j hj => absurd hj (hρ _ j)).symm
  | atom | sort | const | lit => rfl
  | app a b h1 h2 => simp only [lift, close, h1, h2]
  | lam a b h1 h2 | pi a b h1 h2 => simp only [lift, close, h1, ← h2, Nat.add_right_comm]
  | letE a v b h1 h2 h3 => simp only [lift, close, h1, h2, ← h3, Nat.add_right_comm]
  | proj S i e ih => simp only [lift, close, ih]

theorem closed_close (hρ : ∀ i, (ρ i).Closed) (t : Tree) : (t.close ρ 0).Closed := fun j hj => by
  have := reads_close hρ t 0 j hj; omega

theorem close_put (hρ : ∀ i, (ρ i).Closed) (W : Nat → Tree) (t : Tree) (d : Nat) :
    (t.put W d).close ρ d = t.close (fun i => (W i).close ρ 0) d := by
  induction t generalizing d with
  | bvar i =>
    by_cases h : i < d
    · simp [put, close, h]
    · simp only [put, close, ite_eq_right h]
      have := lift_close hρ d (W (i - d)) 0
      rw [Nat.zero_add] at this
      rw [this, lift_low fun j hj => absurd hj (closed_close hρ _ j)]
  | _ => simp_all [put, close]

theorem put_instL (W : Nat → Tree) (t : Tree) (d : Nat) : (t.put W d).instL ps ls = (t.instL ps ls).put (fun i => (W i).instL ps ls) d := by
  induction t generalizing d with
  | bvar i =>
    simp only [put, instL]
    split
    · rfl
    · exact lift_instL _ _ _
  | _ => simp_all [put, instL]

theorem fill_close {f : Nat × Tree → Option Tree} {σ : List Tree} {t : Tree} (ht : t.atoms = ∅) {d : Nat}
    (h : ∀ i, t.reads (d + i) → σ[i]? = some (ρ i)) : t.fill ps ls f σ d = (t.instL ps ls).close ρ d := by
  induction t generalizing d with
  | atom k A => exact absurd (show (k, A) ∈ (atom k A).atoms from .inl rfl) (by rw [ht]; exact id)
  | bvar i =>
    simp only [fill, instL, close]
    split
    · rfl
    · rw [h (i - d) (by simp only [reads]; omega)]; rfl
  | sort | const | lit => rfl
  | app a b h1 h2 =>
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp ht
    simp only [fill, instL, close, h1 a1 fun i hi => h i (.inl hi), h2 a2 fun i hi => h i (.inr hi)]
  | lam a b h1 h2 | pi a b h1 h2 =>
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp ht
    simp only [fill, instL, close, h1 a1 fun i hi => h i (.inl hi),
      h2 (d := d + 1) a2 fun i hi => h i (.inr (by rwa [Nat.add_right_comm] at hi))]
  | letE a v b h1 h2 h3 =>
    obtain ⟨a12, a3⟩ := Set.union_empty_iff.mp ht
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp a12
    simp only [fill, instL, close, h1 a1 fun i hi => h i (.inl hi), h2 a2 fun i hi => h i (.inr (.inl hi)),
      h3 (d := d + 1) a3 fun i hi => h i (.inr (.inr (by rwa [Nat.add_right_comm] at hi)))]
  | proj S i e ih => simp only [fill, instL, close, ih ht h]

theorem fill_put {f : Nat × Tree → Option Tree} {σ : List Tree} {W : Nat → Tree} {t : Tree} (ht : t.atoms = ∅) {d : Nat}
    (h : ∀ i, t.reads (d + i) → ∀ e, ((W i).lift e 0).fill ps ls f σ e = ρ i) :
    (t.put W d).fill ps ls f σ d = (t.instL ps ls).close ρ d := by
  induction t generalizing d with
  | atom k A => exact absurd (show (k, A) ∈ (atom k A).atoms from .inl rfl) (by rw [ht]; exact id)
  | bvar i =>
    by_cases hi : i < d
    · simp [put, fill, instL, close, hi]
    · simp only [put, instL, close, ite_eq_right hi]
      exact h (i - d) (by simp only [reads]; omega) d
  | sort | const | lit => rfl
  | app a b h1 h2 =>
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp ht
    simp only [put, fill, instL, close, h1 a1 fun i hi => h i (.inl hi), h2 a2 fun i hi => h i (.inr hi)]
  | lam a b h1 h2 | pi a b h1 h2 =>
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp ht
    simp only [put, fill, instL, close, h1 a1 fun i hi => h i (.inl hi),
      h2 (d := d + 1) a2 fun i hi => h i (.inr (by rwa [Nat.add_right_comm] at hi))]
  | letE a v b h1 h2 h3 =>
    obtain ⟨a12, a3⟩ := Set.union_empty_iff.mp ht
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp a12
    simp only [put, fill, instL, close, h1 a1 fun i hi => h i (.inl hi), h2 a2 fun i hi => h i (.inr (.inl hi)),
      h3 (d := d + 1) a3 fun i hi => h i (.inr (.inr (by rwa [Nat.add_right_comm] at hi)))]
  | proj S i e ih => simp only [put, fill, instL, close, ih ht h]

theorem swap_close {z : Nat × Tree → Option Tree} (t : Tree) (ht : t.atoms = ∅) (d : Nat) :
    (t.close ρ d).swap z = t.close (fun i => (ρ i).swap z) d := by
  induction t generalizing d with
  | atom k A => exact absurd (show (k, A) ∈ (atom k A).atoms from .inl rfl) (by rw [ht]; exact id)
  | bvar i => simp only [close]; split <;> rfl
  | sort | const | lit => rfl
  | app a b h1 h2 | lam a b h1 h2 | pi a b h1 h2 =>
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp ht
    simp only [close, swap, h1 a1, h2 a2]
  | letE a v b h1 h2 h3 =>
    obtain ⟨a12, a3⟩ := Set.union_empty_iff.mp ht
    obtain ⟨a1, a2⟩ := Set.union_empty_iff.mp a12
    simp only [close, swap, h1 a1, h2 a2, h3 a3]
  | proj S i e ih => simp only [close, swap, ih ht]

theorem close_lift_at (s c : Nat) (t : Tree) (d : Nat) :
    (t.lift s (d + c)).close ρ d = t.close (fun i => ρ (if i < c then i else i + s)) d := by
  induction t generalizing d with
  | bvar i =>
    by_cases h : i < d
    · simp [lift, close, h, show i < d + c by omega]
    · by_cases h2 : i < d + c
      · simp [lift, close, h, h2, show i - d < c by omega]
      · simp only [lift, close, ite_eq_right h, ite_eq_right h2, show ¬ i + s < d by omega, show ¬ i - d < c by omega, ite_false]
        congr 1; omega
  | atom | sort | const | lit => rfl
  | app a b h1 h2 => simp only [lift, close, h1, h2]
  | lam a b h1 h2 | pi a b h1 h2 => simp only [lift, close, h1, ← h2, Nat.add_right_comm]
  | letE a v b h1 h2 h3 => simp only [lift, close, h1, h2, ← h3, Nat.add_right_comm]
  | proj S i e ih => simp only [lift, close, ih]

theorem lift_zero (t : Tree) (c : Nat) : t.lift 0 c = t := by
  induction t generalizing c <;> simp_all [lift]

end Tree

theorem PutAt.inVars {qs us R W u} (h : PutAt ps ls qs us R W u) (Γ : List Tree) :
    Spelt ((R.instL qs (us.map (·.subst ps ls))).close (fun i => (W i).inVars ps ls r Γ) 0) (u.inVars ps ls r Γ) := by
  have h1 := Spelt.close h (atomAt (cxtVars ps ls r Γ)) 0
  rw [Tree.close_put (Tree.closed_atomAt _)] at h1
  exact h1

end Soulgem
