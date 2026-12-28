module

public import Soulgem.Rules.Leaves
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
    cases ls' <;> simp_all [LevelsEquiv, Level.nf_eq] <;> grind [LevelsEquiv, Level.nf_eq]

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
  induction t generalizing t' <;> cases t' <;> simp_all [EqUpToLevels, nf, levelsEquiv_iff]

theorem nf_shift {t : Term} {m k : Nat} : (t.shift m k).nf = t.nf.shift m k := by
  induction t generalizing k with
  | var => simp only [shift, nf]; split <;> rfl
  | _ => simp_all [shift, nf]

theorem nf_subst {t : Term} {σ : Nat → Term} : (t.subst σ).nf = t.nf.subst fun i => (σ i).nf := by
  have hu {σ : Nat → Term} : (fun i => (up σ i).nf) = up fun i => (σ i).nf := by
    funext i; cases i <;> simp only [up, nf, nf_shift]
  induction t generalizing σ <;> simp_all [subst, nf]

theorem nf_instL {t : Term} {ls ls' : List Level} (h : LevelsEquiv ls ls') : (t.instL ls).nf = (t.nf.instL ls').nf := by
  have lv {l : Level} : (l.inst ls).nf = (l.nf.inst ls').nf :=
    Level.nf_eq.2 fun v => by rw [Level.eval_inst, Level.eval_inst, l.eval_nf, funext fun i => h.get i v]
  induction t <;> simp_all [instL, nf]

theorem nf_nf {t : Term} : t.nf.nf = t.nf := by
  have h (l : Level) : l.nf.nf = l.nf := Level.nf_eq.2 l.eval_nf
  induction t <;> simp_all [nf]

theorem hasVar_nf {t : Term} : ∀ {i : Nat}, t.nf.hasVar i = t.hasVar i := by
  induction t <;> simp_all [nf, hasVar]

theorem nf_apps {f : Term} {as : List Term} : (f.apps as).nf = f.nf.apps (as.map nf) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih

theorem nf_pis {b : Term} : ∀ {Δ : Tele}, (pis Δ b).nf = pis (Δ.map nf) b.nf
  | [] => rfl
  | A :: _ => congrArg (pi A.nf) nf_pis

theorem pts_eqL {as bs : List Term} : Pts EqUpToLevels as bs ↔ as.map nf = bs.map nf := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [Pts]
  | cons a as ih =>
    cases bs with
    | nil => simp [Pts]
    | cons b bs =>
      rw [List.map_cons, List.map_cons, List.cons.injEq, ← ih, ← eqUpToLevels_iff]
      exact ⟨fun h => ⟨h.2 0 a b rfl rfl, h.tail⟩, fun h => .cons h.1 h.2⟩

section
variable {t u v a b : Term}

theorem eqL_symm (h : t.EqUpToLevels u) : u.EqUpToLevels t := eqUpToLevels_iff.2 (eqUpToLevels_iff.1 h).symm

theorem eqL_trans (h : t.EqUpToLevels u) (h' : u.EqUpToLevels v) : t.EqUpToLevels v := eqUpToLevels_iff.2 ((eqUpToLevels_iff.1 h).trans (eqUpToLevels_iff.1 h'))

theorem eqL_shift_iff {m k : Nat} : (t.shift m k).EqUpToLevels (u.shift m k) ↔ t.EqUpToLevels u := by
  rw [eqUpToLevels_iff, eqUpToLevels_iff, nf_shift, nf_shift]; exact ⟨shift_inj, congrArg _⟩

theorem eqL_subst {σ τ : Nat → Term} (h : t.EqUpToLevels u) (hs : ∀ i, (σ i).EqUpToLevels (τ i)) : (t.subst σ).EqUpToLevels (u.subst τ) := by
  grind [eqUpToLevels_iff, nf_subst]

theorem eqL_instMany {Ds : List Term} (h : t.EqUpToLevels u) : (t.instMany Ds).EqUpToLevels (u.instMany Ds) := eqL_subst h fun _ => eqUp_refl

theorem eqL_instL {ls ls' : List Level} (h : t.EqUpToLevels u) (hs : LevelsEquiv ls ls') : (t.instL ls).EqUpToLevels (u.instL ls') := by
  rw [eqUpToLevels_iff] at h ⊢
  rw [nf_instL hs, h]; exact (nf_instL .rfl).symm

theorem eqL_apps {as bs : List Term} (h : Pts EqUpToLevels as bs) (h' : t.EqUpToLevels u) : (t.apps as).EqUpToLevels (u.apps bs) := by
  grind [eqUpToLevels_iff, nf_apps, pts_eqL]

theorem eqL_args {as bs : List Term} (h : (t.apps as).EqUpToLevels (u.apps bs)) (hl : as.length = bs.length) : t.EqUpToLevels u ∧ Pts EqUpToLevels as bs := by
  rw [eqUpToLevels_iff, nf_apps, nf_apps] at h
  rw [pts_eqL, eqUpToLevels_iff]; exact apps_inj (by simpa using hl) h

theorem eqL_pis {Δ Θ : Tele} (h : t.EqUpToLevels u) (h' : Pts EqUpToLevels Δ Θ) : (pis Δ t).EqUpToLevels (pis Θ u) := by
  grind [eqUpToLevels_iff, nf_pis, pts_eqL]

theorem pis_eqL_len {Δ Θ : Tele} (hl : Δ.length = Θ.length) (h : (pis Δ t).EqUpToLevels (pis Θ u)) : Pts EqUpToLevels Δ Θ ∧ t.EqUpToLevels u := by
  rw [eqUpToLevels_iff, nf_pis, nf_pis] at h
  rw [pts_eqL, eqUpToLevels_iff]; exact pis_inj (by simpa using hl) h

theorem pis_eqL (ht : ∀ A b, t ≠ .pi A b) (hu : ∀ A b, u ≠ .pi A b) {Δ Θ : Tele} (h : (pis Δ t).EqUpToLevels (pis Θ u)) : Pts EqUpToLevels Δ Θ ∧ t.EqUpToLevels u := by
  have ne {t : Term} (h : ∀ A b, t ≠ .pi A b) : ∀ A b, t.nf ≠ .pi A b := by cases t <;> simp_all [nf]
  rw [eqUpToLevels_iff, nf_pis, nf_pis] at h
  rw [pts_eqL, eqUpToLevels_iff]; exact pis_inj_of_ne (ne ht) (ne hu) h

theorem EqUpToLevels.inst (h : t.EqUpToLevels u) (h' : a.EqUpToLevels b) : (t.inst a).EqUpToLevels (u.inst b) := by
  rw [inst_eq, inst_eq]; exact eqL_subst h fun i => by cases i <;> first | exact h' | rfl
end

end Term
end LeanRules
