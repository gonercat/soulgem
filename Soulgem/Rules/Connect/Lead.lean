module

public import Soulgem.Rules.Connect.Fresh
public import Soulgem.Rules.TUniq
public import Soulgem.Rules.Connect.Tele

/-! The way from the text of a field to its form: steps at the head by `beta`, `zeta` and `delta`, and binders. Equal texts go equal ways. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv)

local infix:50 " ≈L " => Term.EqUpToLevels

theorem eqL_apps {as bs : List Term} (h : Pts EqUpToLevels as bs) : ∀ {f g : Term}, f ≈L g → apps f as ≈L apps g bs := by
  induction as generalizing bs with
  | nil => intro f g hf; obtain rfl := List.length_eq_zero_iff.1 h.1.symm; exact hf
  | cons a as ih =>
    intro f g hf
    cases bs with
    | nil => cases h.1
    | cons b bs =>
      exact ih (bs := bs) ⟨Nat.succ.inj h.1, fun i x y hx hy => h.2 (i + 1) x y hx hy⟩ (f := .app f a) (g := .app g b) ⟨hf, h.2 0 a b rfl rfl⟩

theorem eqL_const_inv {S : Name} {vs : List Level} : ∀ {as : List Term} {Y : Term}, apps (.const S vs) as ≈L Y →
    ∃ vs' as', Y = apps (.const S vs') as' ∧ LevelsEquiv vs vs' ∧ Pts EqUpToLevels as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro Y h
    cases Y <;> simp only [apps, List.foldl_nil, EqUpToLevels] at h
    exact ⟨_, [], by rw [h.1]; rfl, h.2, rfl, nofun⟩
  | append_singleton as a ih =>
    intro Y h
    rw [apps_append] at h
    cases Y with
    | app f b =>
      have h : apps (.const S vs) as ≈L f ∧ a ≈L b := h
      obtain ⟨vs', as', rfl, h1, h2⟩ := ih h.1
      refine ⟨vs', as' ++ [b], by rw [apps_append]; rfl, h1, h2.append ⟨rfl, fun i x y hx hy => ?_⟩⟩
      cases i with
      | zero => cases hx; cases hy; exact h.2
      | succ i => cases hx
    | _ => exact h.elim

theorem eqL_consts {S S' : Name} {vs vs' : List Level} {as as' : List Term} (h : apps (.const S vs) as ≈L apps (.const S' vs') as') :
    S = S' ∧ LevelsEquiv vs vs' ∧ Pts EqUpToLevels as as' := by
  obtain ⟨us, bs, h1, h2, h3⟩ := eqL_const_inv h
  obtain ⟨rfl, rfl, rfl⟩ := term_apps h1
  exact ⟨rfl, h2, h3⟩

theorem eqL_unshift {t : Term} : ∀ {u : Term} {m k : Nat}, t.shift m k ≈L u.shift m k → t ≈L u := by
  have vr {i m k : Nat} : ∃ j, Term.shift m k (.var i) = .var j := by simp only [Term.shift]; split <;> exact ⟨_, rfl⟩
  induction t with
  | var i =>
    intro u m k h
    cases u with
    | var j =>
      simp only [Term.shift] at h
      split at h <;> split at h <;> simp only [EqUpToLevels] at h ⊢ <;> omega
    | _ => obtain ⟨j, e⟩ := @vr i m k; rw [e] at h; exact h.elim
  | _ =>
    intro u m k h
    cases u with
    | var j => obtain ⟨i, e⟩ := @vr j m k; rw [e] at h; exact h.elim
    | _ =>
      simp only [Term.shift, EqUpToLevels] at h ⊢ <;> first | exact h | skip
      all_goals first
        | exact ⟨by first | exact h.1 | (rename_i h1 _ _; exact h1 h.1) | (rename_i h1 _ _ _; exact h1 h.1), by grind⟩
        | grind

/-! ### Steps at the head -/

inductive HStep (Φ : Table) : Term → Term → Prop
  | app {f g a} : HStep Φ f g → HStep Φ (.app f a) (.app g a)
  | beta {A b a} : HStep Φ (.app (.lam A b) a) (b.inst a)
  | zeta {A v b} : HStep Φ (.letE A v b) (b.inst v)
  | delta {c ls ps T v u} : Φ.decl c = some (.def ps T v) → ls.length = ps.length → (tm ps v).Below 0 → (tm ps v).LScoped ps.length →
    u ≈L (tm ps v).instL ls → HStep Φ (.const c ls) u

variable {Φ : Table}

theorem HStep.subst {t u : Term} (h : HStep Φ t u) (σ : Nat → Term) : HStep Φ (t.subst σ) (u.subst σ) := by
  induction h with
  | app _ ih => exact .app ih
  | beta => rw [inst_subst]; exact .beta
  | zeta => rw [inst_subst]; exact .zeta
  | delta h1 h2 h3 h4 h5 =>
    refine .delta h1 h2 h3 h4 ?_
    have := eqL_subst h5 (σ := σ) (τ := σ) fun _ => LeanRules.Term.eqUp_refl
    rwa [Below.closed (t := (tm _ _).instL _) (below_instL.2 h3)] at this

theorem HStep.instL {t u : Term} (h : HStep Φ t u) (us : List Level) : HStep Φ (t.instL us) (u.instL us) := by
  induction h with
  | app _ ih => exact .app ih
  | beta => rw [instL_inst]; exact .beta
  | zeta => rw [instL_inst]; exact .zeta
  | delta h1 h2 h3 h4 h5 =>
    refine .delta h1 (by simpa using h2) h3 h4 ?_
    have := eqL_instL (ls := us) h5
    rwa [instL_instL (h2 ▸ h4)] at this

theorem HStep.det {X X' : Term} (h : HStep Φ X X') : ∀ {Y Y' : Term}, X ≈L Y → HStep Φ Y Y' → X' ≈L Y' := by
  have inst {b b' a a' : Term} (h : b ≈L b') (h' : a ≈L a') : b.inst a ≈L b'.inst a' := by
    rw [inst_eq, inst_eq]
    exact eqL_subst h fun i => by cases i with
      | zero => exact h'
      | succ i => exact rfl
  induction h with
  | app h1 ih =>
    intro Y Y' e h
    cases h with
    | app h2 => exact ⟨ih e.1 h2, e.2⟩
    | beta =>
      rename_i f g a A b a'
      cases f <;> first | exact e.1.elim | cases h1
    | _ => exact e.elim
  | beta =>
    intro Y Y' e h
    cases h with
    | app h2 =>
      rename_i A b a f g a'
      cases f <;> first | exact e.1.elim | cases h2
    | beta => exact inst e.1.2 e.2
    | _ => exact e.elim
  | zeta =>
    intro Y Y' e h
    cases h with
    | zeta => exact inst e.2.2 e.2.1
    | _ => exact e.elim
  | delta h1 h2 h3 h4 h5 =>
    intro Y Y' e h
    cases h with
    | delta g1 g2 g3 g4 g5 =>
      obtain ⟨rfl, e⟩ := e
      cases h1.symm.trans g1
      exact eqL_trans h5 (eqL_trans (TE.eqUp_instL e) (eqL_symm g5))
    | _ => exact e.elim

/-- No definition is unfolded under the name `S`. -/
def NoDef (Φ : Table) (S : Name) : Prop := ∀ ps T v, Φ.decl S ≠ some (.def ps T v)

theorem no_step {S : Name} (hS : NoDef Φ S) {vs : List Level} : ∀ {as : List Term} {u : Term}, ¬ HStep Φ (apps (.const S vs) as) u := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro u h; cases h with | delta h1 => exact hS _ _ _ h1
  | append_singleton as a ih =>
    intro u h
    rw [apps_append] at h
    generalize e : apps (.const S vs) as = f at h ih
    cases h with
    | app h => exact ih h
    | beta =>
      have := congrArg Term.spine e
      simp [spine_apps, Term.spine] at this

theorem const_not_pi {S : Name} {vs : List Level} {as : List Term} {A b : Term} : ¬ apps (.const S vs) as ≈L .pi A b := fun h => by
  obtain ⟨_, _, h1, -⟩ := eqL_const_inv h
  have := congrArg Term.spine h1
  simp [spine_apps, Term.spine] at this

/-! ### Variables -/

theorem hasVar_shift {t : Term} : ∀ {m k i : Nat}, (t.shift m k).hasVar i = true → (i < k ∧ t.hasVar i = true) ∨ (k + m ≤ i ∧ t.hasVar (i - m) = true) := by
  induction t with
  | var j =>
    intro m k i h
    simp only [Term.shift] at h
    split at h <;> simp only [Term.hasVar, beq_iff_eq] at h ⊢ <;> omega
  | sort | const | lit => intro m k i h; cases h
  | app _ _ h1 h2 =>
    intro m k i h
    simp only [Term.shift, Term.hasVar, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · rcases h1 h with h | h <;> simp [h]
    · rcases h2 h with h | h <;> simp [h]
  | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    intro m k i h
    simp only [Term.shift, Term.hasVar, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · rcases h1 h with h | h <;> simp [h]
    · rcases h2 h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inl ⟨by omega, .inr h'⟩
      · exact .inr ⟨by omega, .inr (by rwa [show i - m + 1 = i + 1 - m by omega])⟩
  | letE _ _ _ h1 h2 h3 =>
    intro m k i h
    simp only [Term.shift, Term.hasVar, Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · rcases h1 h with h | h <;> simp [h]
    · rcases h2 h with h | h <;> simp [h]
    · rcases h3 h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inl ⟨by omega, .inr h'⟩
      · exact .inr ⟨by omega, .inr (by rwa [show i - m + 1 = i + 1 - m by omega])⟩
  | proj _ _ _ h1 => intro m k i h; exact h1 h

theorem hasVar_subst {t : Term} : ∀ {σ : Nat → Term} {i : Nat}, (t.subst σ).hasVar i = true → ∃ j, t.hasVar j = true ∧ (σ j).hasVar i = true := by
  have up {t : Term} {σ : Nat → Term} {i : Nat} (h : ∃ j, t.hasVar j = true ∧ (Term.up σ j).hasVar (i + 1) = true) : ∃ j, t.hasVar (j + 1) = true ∧ (σ j).hasVar i = true := by
    obtain ⟨j, h1, h2⟩ := h
    cases j with
    | zero => simp [Term.up, Term.hasVar] at h2
    | succ j =>
      rcases hasVar_shift h2 with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact ⟨j, h1, h⟩
  induction t with
  | var j => intro σ i h; exact ⟨j, by simp [Term.hasVar], h⟩
  | sort | const | lit => intro σ i h; cases h
  | app _ _ h1 h2 =>
    intro σ i h
    simp only [Term.subst, Term.hasVar, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · obtain ⟨j, h, h'⟩ := h1 h; exact ⟨j, .inl h, h'⟩
    · obtain ⟨j, h, h'⟩ := h2 h; exact ⟨j, .inr h, h'⟩
  | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    intro σ i h
    simp only [Term.subst, Term.hasVar, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · obtain ⟨j, h, h'⟩ := h1 h; exact ⟨j, .inl h, h'⟩
    · obtain ⟨j, h, h'⟩ := up (h2 h); exact ⟨j, .inr h, h'⟩
  | letE _ _ _ h1 h2 h3 =>
    intro σ i h
    simp only [Term.subst, Term.hasVar, Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · obtain ⟨j, h, h'⟩ := h1 h; exact ⟨j, .inl (.inl h), h'⟩
    · obtain ⟨j, h, h'⟩ := h2 h; exact ⟨j, .inl (.inr h), h'⟩
    · obtain ⟨j, h, h'⟩ := up (h3 h); exact ⟨j, .inr h, h'⟩
  | proj _ _ _ h1 => intro σ i h; exact h1 h

theorem hasVar_eqL {t : Term} : ∀ {u : Term} {i : Nat}, t ≈L u → t.hasVar i = u.hasVar i := by
  induction t with
  | var | lit => intro u i h; cases u <;> simp only [EqUpToLevels] at h; subst h; rfl
  | sort | const => intro u i h; cases u <;> simp only [EqUpToLevels] at h; rfl
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => intro u i h; cases u <;> simp only [EqUpToLevels] at h; simp only [Term.hasVar, h1 h.1, h2 h.2]
  | letE _ _ _ h1 h2 h3 => intro u i h; cases u <;> simp only [EqUpToLevels] at h; simp only [Term.hasVar, h1 h.1, h2 h.2.1, h3 h.2.2]
  | proj _ _ _ h1 => intro u i h; cases u <;> simp only [EqUpToLevels] at h; simp only [Term.hasVar, h1 h.2.2]

theorem hasVar_closed {t : Term} (h : t.Below 0) {i : Nat} : t.hasVar i = false := by
  have key : ∀ {t : Term} {k i : Nat}, t.Below k → k ≤ i → t.hasVar i = false := by
    intro t
    induction t with
    | var j => intro k i h hi; simp only [Term.Below] at h; simp [Term.hasVar]; omega
    | sort | const | lit => intros; rfl
    | app _ _ h1 h2 => intro k i h hi; simp [Term.hasVar, h1 h.1 hi, h2 h.2 hi]
    | lam _ _ h1 h2 | pi _ _ h1 h2 =>
      intro k i h hi; simp [Term.hasVar, h1 h.1 hi, h2 (i := i + 1) h.2 (by omega)]
    | letE _ _ _ h1 h2 h3 =>
      intro k i h hi; simp [Term.hasVar, h1 h.1 hi, h2 h.2.1 hi, h3 (i := i + 1) h.2.2 (by omega)]
    | proj _ _ _ h1 => intro k i h hi; exact h1 (k := k) h hi
  exact key h (Nat.zero_le _)

theorem hasVar_inst {b a : Term} {i : Nat} (h : (b.inst a).hasVar i = true) : b.hasVar (i + 1) = true ∨ a.hasVar i = true := by
  rw [inst_eq] at h
  obtain ⟨j, h1, h2⟩ := hasVar_subst h
  cases j with
  | zero => exact .inr h2
  | succ j => simp only [inst1, Term.hasVar, beq_iff_eq] at h2; subst h2; exact .inl h1

theorem HStep.hasVar {t u : Term} (h : HStep Φ t u) {i : Nat} (hu : u.hasVar i = true) : t.hasVar i = true := by
  induction h with
  | app _ ih =>
    simp only [Term.hasVar, Bool.or_eq_true] at hu ⊢
    exact hu.imp ih id
  | beta => rcases hasVar_inst hu with h | h <;> simp [Term.hasVar, h]
  | zeta => rcases hasVar_inst hu with h | h <;> simp [Term.hasVar, h]
  | delta _ _ h3 _ h5 =>
    rw [hasVar_eqL h5, hasVar_closed (below_instL.2 (h3))] at hu
    cases hu

end Soulgem.Conn
