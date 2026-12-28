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
