module

public import Soulgem.Rules.Sub
public import Soulgem.Rules.Spine

/-! Terms with their levels in a normal form: two terms have the same one if they are equal up to the values of levels. -/

@[expose] public section

set_option autoImplicit false

open Inj

namespace LeanRules

/-- One level for all that have the same values. -/
noncomputable def Level.nf (l : Level) : Level := Classical.epsilon fun l' => l'.eval = l.eval

theorem Level.eval_nf (l : Level) (v : Nat → Nat) : l.nf.eval v = l.eval v :=
  congrFun (Classical.epsilon_spec (p := fun l' : Level => l'.eval = l.eval) ⟨l, rfl⟩) v

theorem Level.nf_eq {a b : Level} : a.nf = b.nf ↔ ∀ v, a.eval v = b.eval v :=
  ⟨fun h v => by rw [← a.eval_nf, h, b.eval_nf], fun h => by rw [Level.nf, Level.nf, funext (fun v => h v : ∀ v, a.eval v = b.eval v)]⟩

theorem levelsEquiv_iff {ls ls' : List Level} : LevelsEquiv ls ls' ↔ ls.map Level.nf = ls'.map Level.nf := by
  induction ls generalizing ls' with
  | nil =>
    cases ls' with
    | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    | cons => exact ⟨fun h => by have := h fun _ => 0; simp at this, fun h => by simp at h⟩
  | cons l ls ih =>
    cases ls' with
    | nil => exact ⟨fun h => by have := h fun _ => 0; simp at this, fun h => by simp at h⟩
    | cons l' ls' =>
      simp only [LevelsEquiv, List.map_cons, List.cons.injEq, Level.nf_eq, ← ih, forall_and]

namespace Term

noncomputable def nf : Term → Term
  | var i => var i
  | sort l => sort l.nf
  | const c ls => const c (ls.map Level.nf)
  | app f a => app f.nf a.nf
  | lam A b => lam A.nf b.nf
  | pi A B => pi A.nf B.nf
  | letE A e b => letE A.nf e.nf b.nf
  | proj T i s => proj T i s.nf
  | lit l => lit l

theorem eqUpToLevels_iff {t t' : Term} : t.EqUpToLevels t' ↔ t.nf = t'.nf := by
  induction t generalizing t' with
  | var | sort | const | lit => cases t' <;> simp [EqUpToLevels, nf, levelsEquiv_iff]
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => cases t' <;> simp [EqUpToLevels, nf, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => cases t' <;> simp [EqUpToLevels, nf, ih1, ih2, ih3]
  | proj _ _ _ ih => cases t' <;> simp [EqUpToLevels, nf, ih]

theorem nf_shift {t : Term} {m k : Nat} : (t.shift m k).nf = t.nf.shift m k := by
  induction t generalizing k with
  | var => simp only [shift, nf]; split <;> rfl
  | sort | const | lit => rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => simp only [shift, nf, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => simp only [shift, nf, ih1, ih2, ih3]
  | proj _ _ _ ih => simp only [shift, nf, ih]

theorem nf_subst {t : Term} {σ : Nat → Term} : (t.subst σ).nf = t.nf.subst fun i => (σ i).nf := by
  have hu {σ : Nat → Term} : (fun i => (up σ i).nf) = up fun i => (σ i).nf := by
    funext i; cases i <;> simp only [up, nf, nf_shift]
  induction t generalizing σ with
  | var | sort | const | lit => rfl
  | app _ _ ih1 ih2 => simp only [subst, nf, ih1, ih2]
  | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => simp only [subst, nf, ih1, ih2, hu]
  | letE _ _ _ ih1 ih2 ih3 => simp only [subst, nf, ih1, ih2, ih3, hu]
  | proj _ _ _ ih => simp only [subst, nf, ih]

theorem EqUpToLevels.inst {b b' a a' : Term} (h : b.EqUpToLevels b') (h' : a.EqUpToLevels a') : (b.inst a).EqUpToLevels (b'.inst a') := by
  rw [eqUpToLevels_iff] at h h' ⊢
  rw [inst_eq, inst_eq, nf_subst, nf_subst, h]
  congr 1; funext i; cases i <;> first | exact h' | rfl

end Term
end LeanRules
