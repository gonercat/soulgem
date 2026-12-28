module

public import Soulgem.Rules.Connect.Uniform

/-! Terms that are equal up to the spelling of their levels. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv)

theorem levelsEquiv_symm {a b : List Level} (h : LevelsEquiv a b) : LevelsEquiv b a := fun v => (h v).symm
theorem levelsEquiv_trans {a b c : List Level} (h : LevelsEquiv a b) (h' : LevelsEquiv b c) : LevelsEquiv a c := fun v => (h v).trans (h' v)

theorem eqL_symm {t : Term} : ∀ {u : Term}, t.EqUpToLevels u → u.EqUpToLevels t := by
  induction t with
  | var | lit => intro u h; cases u <;> simp_all [EqUpToLevels]
  | sort => intro u h; cases u <;> simp only [EqUpToLevels] at h ⊢; exact levelsEquiv_symm h
  | const => intro u h; cases u <;> simp only [EqUpToLevels] at h ⊢; exact ⟨h.1.symm, levelsEquiv_symm h.2⟩
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => intro u h; cases u <;> simp only [EqUpToLevels] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  | letE _ _ _ h1 h2 h3 => intro u h; cases u <;> simp only [EqUpToLevels] at h ⊢; exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
  | proj _ _ _ h1 => intro u h; cases u <;> simp only [EqUpToLevels] at h ⊢; exact ⟨h.1.symm, h.2.1.symm, h1 h.2.2⟩

theorem eqL_trans {t : Term} : ∀ {u v : Term}, t.EqUpToLevels u → u.EqUpToLevels v → t.EqUpToLevels v := by
  induction t with
  | var | lit => intro u v h h'; cases u <;> cases v <;> simp_all [EqUpToLevels]
  | sort => intro u v h h'; cases u <;> simp only [EqUpToLevels] at h <;> cases v <;> simp only [EqUpToLevels] at h' ⊢; exact levelsEquiv_trans h h'
  | const => intro u v h h'; cases u <;> simp only [EqUpToLevels] at h <;> cases v <;> simp only [EqUpToLevels] at h' ⊢; exact ⟨h.1.trans h'.1, levelsEquiv_trans h.2 h'.2⟩
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 =>
    intro u v h h'; cases u <;> simp only [EqUpToLevels] at h <;> cases v <;> simp only [EqUpToLevels] at h' ⊢; exact ⟨h1 h.1 h'.1, h2 h.2 h'.2⟩
  | letE _ _ _ h1 h2 h3 =>
    intro u v h h'; cases u <;> simp only [EqUpToLevels] at h <;> cases v <;> simp only [EqUpToLevels] at h' ⊢
    exact ⟨h1 h.1 h'.1, h2 h.2.1 h'.2.1, h3 h.2.2 h'.2.2⟩
  | proj _ _ _ h1 =>
    intro u v h h'; cases u <;> simp only [EqUpToLevels] at h <;> cases v <;> simp only [EqUpToLevels] at h' ⊢
    exact ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h1 h.2.2 h'.2.2⟩

theorem eqL_shift {t : Term} : ∀ {u : Term} {m k : Nat}, t.EqUpToLevels u → (t.shift m k).EqUpToLevels (u.shift m k) := by
  induction t with
  | var | lit => intro u m k h; cases u <;> simp only [EqUpToLevels] at h; subst h; exact LeanRules.Term.eqUp_refl
  | sort | const => intro u m k h; cases u <;> simp only [EqUpToLevels] at h; exact h
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => intro u m k h; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h1 h.1, h2 h.2⟩
  | letE _ _ _ h1 h2 h3 => intro u m k h; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
  | proj _ _ _ h1 => intro u m k h; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h.1, h.2.1, h1 h.2.2⟩

theorem eqL_subst {t : Term} : ∀ {u : Term} {σ τ : Nat → Term}, t.EqUpToLevels u → (∀ i, (σ i).EqUpToLevels (τ i)) → (t.subst σ).EqUpToLevels (u.subst τ) := by
  have up {σ τ : Nat → Term} (h : ∀ i, (σ i).EqUpToLevels (τ i)) : ∀ i, (Term.up σ i).EqUpToLevels (Term.up τ i)
    | 0 => rfl
    | i + 1 => eqL_shift (h i)
  induction t with
  | var => intro u σ τ h hs; cases u <;> simp only [EqUpToLevels] at h; subst h; exact hs _
  | lit => intro u σ τ h hs; cases u <;> simp only [EqUpToLevels] at h; subst h; rfl
  | sort | const => intro u σ τ h hs; cases u <;> simp only [EqUpToLevels] at h; exact h
  | app _ _ h1 h2 => intro u σ τ h hs; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h1 h.1 hs, h2 h.2 hs⟩
  | lam _ _ h1 h2 | pi _ _ h1 h2 => intro u σ τ h hs; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h1 h.1 hs, h2 h.2 (up hs)⟩
  | letE _ _ _ h1 h2 h3 => intro u σ τ h hs; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h1 h.1 hs, h2 h.2.1 hs, h3 h.2.2 (up hs)⟩
  | proj _ _ _ h1 => intro u σ τ h hs; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h.1, h.2.1, h1 h.2.2 hs⟩

theorem eqL_instMany {t u : Term} {Ds : List Term} (h : t.EqUpToLevels u) : (t.instMany Ds).EqUpToLevels (u.instMany Ds) := eqL_subst h fun _ => LeanRules.Term.eqUp_refl

theorem eqL_instL {t : Term} {ls : List Level} : ∀ {u : Term}, t.EqUpToLevels u → (t.instL ls).EqUpToLevels (u.instL ls) := by
  induction t with
  | var | lit => intro u h; cases u <;> simp only [EqUpToLevels] at h; subst h; exact LeanRules.Term.eqUp_refl
  | sort l => intro u h; cases u <;> simp only [EqUpToLevels] at h; exact LevelsEquiv.map_inst h
  | const c vs => intro u h; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h.1, LevelsEquiv.map_inst h.2⟩
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => intro u h; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h1 h.1, h2 h.2⟩
  | letE _ _ _ h1 h2 h3 => intro u h; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
  | proj _ _ _ h1 => intro u h; cases u <;> simp only [EqUpToLevels] at h; exact ⟨h.1, h.2.1, h1 h.2.2⟩

theorem eqL_ends {X Y : Term} {l l' : Level} : ∀ {Δ Θ : Tele}, (pis Δ (.sort l)).EqUpToLevels (pis Θ (.sort l')) → X.EqUpToLevels Y →
    (pis Δ X).EqUpToLevels (pis Θ Y) ∧ Δ.length = Θ.length
  | [], [], _, h => ⟨h, rfl⟩
  | [], B :: Θ, h, _ => by simp [pis, EqUpToLevels] at h
  | A :: Δ, [], h, _ => by simp [pis, EqUpToLevels] at h
  | A :: Δ, B :: Θ, h, h' => by
    have h : A.EqUpToLevels B ∧ (pis Δ (.sort l)).EqUpToLevels (pis Θ (.sort l')) := h
    have ⟨h1, h2⟩ := eqL_ends h.2 h'
    exact ⟨⟨h.1, h1⟩, congrArg (· + 1) h2⟩

variable {ps : List Name}

theorem spelt_eqL {t u : Tree} (h : Spelt t u) : (tm ps t).EqUpToLevels (tm ps u) := by
  induction h with
  | refl => exact LeanRules.Term.eqUp_refl
  | app _ _ h1 h2 | lam _ _ h1 h2 | pi _ _ h1 h2 => exact ⟨h1, h2⟩
  | letE _ _ _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
  | proj _ h1 => exact ⟨rfl, rfl, h1⟩
  | sort e => exact fun v => by simp only [List.map_cons, List.map_nil, lv_at, e]
  | @const c ls ls' e =>
    refine ⟨rfl, fun v => ?_⟩
    have hl : ls.length = ls'.length := by simpa using congrArg List.length (e fun _ => 0)
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    simp only [List.map_map, List.getElem_map, Function.comp_apply, lv_at]
    have := congrArg (·[i]?) (e fun u => v (ps.idxOf u))
    simpa [h1, h2] using this

theorem eqL_respell {E : LeanRules.Env} {n : Nat} {t : Term} : ∀ {u : Term}, t.EqUpToLevels u → u.LScoped n → Port.Respell E n t u := by
  induction t with
  | var | lit => intro u h _; cases u <;> simp only [EqUpToLevels] at h; subst h; exact .refl
  | sort l => intro u h h'; cases u <;> simp only [EqUpToLevels] at h; exact .sort h h'
  | const c vs => intro u h h'; cases u <;> simp only [EqUpToLevels] at h; obtain ⟨rfl, h⟩ := h; exact .const h h'
  | app _ _ h1 h2 => intro u h h'; cases u <;> simp only [EqUpToLevels] at h; exact .app (h1 h.1 h'.1) (h2 h.2 h'.2)
  | lam _ _ h1 h2 => intro u h h'; cases u <;> simp only [EqUpToLevels] at h; exact .lam (h1 h.1 h'.1) (h2 h.2 h'.2)
  | pi _ _ h1 h2 => intro u h h'; cases u <;> simp only [EqUpToLevels] at h; exact .pi (h1 h.1 h'.1) (h2 h.2 h'.2)
  | letE _ _ _ h1 h2 h3 => intro u h h'; cases u <;> simp only [EqUpToLevels] at h; exact .letE (h1 h.1 h'.1) (h2 h.2.1 h'.2.1) (h3 h.2.2 h'.2.2)
  | proj _ _ _ h1 => intro u h h'; cases u <;> simp only [EqUpToLevels] at h; obtain ⟨rfl, rfl, h⟩ := h; exact .proj (h1 h h'.2)

end Soulgem.Conn
