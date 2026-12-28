module

public import Soulgem.Rules.Connect.Block

/-! The form of a field of the second block is the one that the rule asks for. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term OwnTheory Laws Needs
open Port (tm lv tm_lift tm_put tm_apps)

variable {Φ : Table} {D : Set Name} {ps : List Name} {E : LeanRules.Env}

theorem tm_fix {t : Tree} : ∀ {σ : Nat → Term}, (∀ i, t.reads i → σ i = .var i) → (tm ps t).subst σ = tm ps t := by
  have up {t : Tree} {σ : Nat → Term} (h : ∀ i, t.reads (i + 1) → σ i = .var i) : ∀ i, t.reads i → Term.up σ i = .var i := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => simp [Term.up, h i hi, Term.shift]
  induction t with
  | atom | sort | const | lit => intros; rfl
  | bvar i => intro σ h; exact h i rfl
  | app f a h1 h2 => intro σ h; simp only [tm, Term.subst, h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr hi)]
  | lam A b h1 h2 | pi A b h1 h2 => intro σ h; simp only [tm, Term.subst, h1 fun i hi => h i (.inl hi), h2 (up fun i hi => h i (.inr hi))]
  | letE A v b h1 h2 h3 =>
    intro σ h
    simp only [tm, Term.subst, h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr (.inl hi)), h3 (up fun i hi => h i (.inr (.inr hi)))]
  | proj _ _ e h1 => intro σ h; simp only [tm, Term.subst, h1 h]

theorem lower_shift {m k : Nat} {t : Tree} (h : ∀ i, t.reads i → i < k ∨ k + m ≤ i) : (lower m k (tm ps t)).shift m k = tm ps t := by
  rw [lower, shift_eq_subst, subst_subst]
  grind [tm_fix, subst]

/-- The `m` variables above the `d` innermost ones are the types of the block. -/
structure Roles (m d : Nat) (Δ : Cxt) : Prop where
  inside : ∀ i, d ≤ i → i < d + m → Δ.role i = some (.type (0, m - 1 - (i - d)))
  only : ∀ i k, Δ.role i = some (.type k) → k.1 = 0 ∧ k.2 < m ∧ i = d + (m - 1 - k.2)

theorem role_snoc {Δ : Cxt} {A : Tree} {ρ : RRole} {i : Nat} : Cxt.role (Δ ++ [(A, ρ)]) i = match i with | 0 => some ρ | i + 1 => Cxt.role Δ i := by
  cases i <;> simp [Cxt.role]

theorem Roles.snoc {m d : Nat} {Δ : Cxt} (h : Roles m d Δ) {A : Tree} {ρ : RRole} (hρ : ∀ k, ρ ≠ .type k) : Roles m (d + 1) (Δ ++ [(A, ρ)]) where
  inside i h1 h2 := by
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    grind [role_snoc, inside]
  only i k hi := by
    rw [role_snoc] at hi
    cases i with
    | zero => exact (hρ k (Option.some.inj hi)).elim
    | succ i => have := h.only i k hi; exact ⟨this.1, this.2.1, by omega⟩

theorem Roles.free {m d : Nat} {Δ : Cxt} (h : Roles m d Δ) {P : RRole → Prop} (hP : ∀ k, ¬ P (.type k)) {t : Tree} (ht : Δ.Only P t) :
    ∀ i, t.reads i → i < d ∨ d + m ≤ i := fun i hi => by
  obtain ⟨ρ, h1, h2⟩ := ht i hi
  by_cases h3 : i < d
  · exact .inl h3
  · refine .inr (Nat.le_of_not_lt fun h4 => ?_)
    cases h1.symm.trans (h.inside i (by omega) h4)
    exact hP _ h2

/-- The context of the rules for a context of the program. -/
def ctxOf (ps : List Name) (Γ : List Tree) : Ctx := (Γ.map (tm ps)).reverse

theorem ctxOf_snoc {Γ : List Tree} {A : Tree} : ctxOf ps (Γ ++ [A]) = tm ps A :: ctxOf ps Γ := by simp [ctxOf]

end Soulgem.Conn
