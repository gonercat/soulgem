module

public import Soulgem.Rules.Truth.Interp
public import Soulgem.Rules.TLevels

/-! Terms with their levels in a normal form: their values are the same. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules.Term

theorem nf_nf {t : Term} : t.nf.nf = t.nf := by
  have h (l : Level) : l.nf.nf = l.nf := Level.nf_eq.2 (Level.eval_nf l)
  induction t <;> simp_all [Term.nf]

theorem nf_apps {f : Term} {as : List Term} : (f.apps as).nf = f.nf.apps (as.map nf) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih

theorem nf_pis {Δ : Tele} {b : Term} : (pis Δ b).nf = pis (Δ.map nf) b.nf := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => exact congrArg (pi _) ih

end LeanRules.Term

namespace OwnTheory
open LeanRules LeanRules.Term
universe u

theorem levels_nf {ls : List Level} {v : Nat → Nat} : (ls.map Level.nf).map (·.eval v) = ls.map (·.eval v) := by
  rw [List.map_map]; exact List.map_congr_left fun l _ => l.eval_nf v

theorem val_nf {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {t : Term} {ρ : Nat → M.V} : val I v t.nf ρ = val I v t ρ := by
  induction t generalizing ρ with
  | var | lit => rfl
  | sort l => simp only [Term.nf, val, l.eval_nf]
  | const => simp only [Term.nf, val, levels_nf]
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => simp only [Term.nf, val, ih1, ih2]
  | letE _ _ _ _ ih1 ih2 => simp only [Term.nf, val, ih1, ih2]
  | proj _ _ _ ih => simp only [Term.nf, val, ih]

theorem val_of_nf {M : Model.{u}} {I : Itp M} {v : Nat → Nat} {t t' : Term} (h : t.nf = t'.nf) {ρ : Nat → M.V} : val I v t ρ = val I v t' ρ := by
  rw [← val_nf, h, val_nf]
end OwnTheory
