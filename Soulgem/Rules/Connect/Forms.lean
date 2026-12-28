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
  refine tm_fix fun i hi => ?_
  simp only [Term.subst]
  rcases h i hi with h | h
  · simp [h]
  · simp only [show ¬ i < k by omega, ite_false, show ¬ i - m < k by omega]; congr 1; omega

/-- The `m` variables above the `d` innermost ones are the types of the block. -/
structure Roles (m d : Nat) (Δ : Cxt) : Prop where
  inside : ∀ i, d ≤ i → i < d + m → Δ.role i = some (.type (0, m - 1 - (i - d)))
  only : ∀ i k, Δ.role i = some (.type k) → k.1 = 0 ∧ k.2 < m ∧ i = d + (m - 1 - k.2)

theorem role_snoc {Δ : Cxt} {A : Tree} {ρ : RRole} {i : Nat} : Cxt.role (Δ ++ [(A, ρ)]) i = match i with | 0 => some ρ | i + 1 => Cxt.role Δ i := by
  cases i <;> simp [Cxt.role]

theorem Roles.snoc {m d : Nat} {Δ : Cxt} (h : Roles m d Δ) {A : Tree} {ρ : RRole} (hρ : ∀ k, ρ ≠ .type k) : Roles m (d + 1) (Δ ++ [(A, ρ)]) where
  inside i h1 h2 := by
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [role_snoc]
    refine (h.inside i (by omega) (by omega)).trans ?_
    congr 4; omega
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

theorem form_const {m d e : Nat} {Δ : Cxt} {t : Tree} {F o} (hR : Roles m d Δ) (h : DForm.const.Holds (rules Φ E) D ps (selfLevels ps) F o e Δ t) :
    ∃ A : Term, DefEq E ps.length (ctxOf ps (Δ.map Prod.fst)) (tm ps t) (A.shift m d) :=
  have ⟨u, h1, h2⟩ := h
  ⟨lower m d (tm ps u), by rw [lower_shift (hR.free (fun _ h => h) h2)]; exact h1.eq⟩

theorem form_meets {m : Nat} {F : Nat → Nat → Option Tree} {o} (hF : ∀ g s, F g s = none) : ∀ {φ : DForm} {d e : Nat} {Δ : Cxt} {t : Tree} {γ j is}, Roles m d Δ →
    φ.Holds (rules Φ E) D ps (selfLevels ps) F o e Δ t → formOf ps m d φ = some (γ, j, is) →
    j < m ∧ Own.Meets E ps.length m d (ctxOf ps (Δ.map Prod.fst)) (tm ps t) γ j is
  | .const, _, _, _, _, _, _, _, _, _, h => by cases h
  | .pi A φ, d, e, Δ, t, γ, j, is, hR, ⟨b, h1, h2, h3⟩, h => by
    simp only [formOf, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨γ', x⟩, h4, rfl, rfl⟩ := h
    obtain ⟨h5, h6⟩ := form_meets hF (hR.snoc (A := A) (ρ := .plain) (fun _ => nofun)) h3 h4
    have e1 := lower_shift (ps := ps) (hR.free (fun _ h => h) h2)
    refine ⟨h5, .pi (b := tm ps b) ?_ ?_ ?_⟩
    · rw [e1]; exact h1.eq
    · rw [e1]; exact have ⟨_, _, h⟩ := h1.sort; ⟨_, h⟩
    · rw [e1, ← ctxOf_snoc]; simpa using h6
  | .recur k is', d, e, Δ, t, γ, j, is, hR, ⟨h1, h2⟩, h => by
    cases h
    rcases h2 with ⟨i, h3, h4⟩ | ⟨g, s, C, Ds, -, h3, -⟩
    · obtain ⟨-, h5, rfl⟩ := hR.only i k h3
      refine ⟨h5, .recur ?_⟩
      have h6 := h4.eq
      simp only [rules, tm_apps, tm] at h6
      have e : (is'.map fun t => lower m d (tm ps t)).map (·.shift m d) = is'.map (tm ps) := by
        rw [List.map_map]
        exact List.map_congr_left fun a ha => lower_shift (ps := ps) (hR.free (fun _ h => h) (h1 a ha))
      rw [e]
      exact h6
    · rw [hF] at h3; cases h3

end Soulgem.Conn
