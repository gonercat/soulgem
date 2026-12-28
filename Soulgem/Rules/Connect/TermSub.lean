module

public import Soulgem.Rules.Spine
public import Soulgem.Rules.Sub

/-! Closed terms, and one term for one variable. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules.Term

theorem shift_inj {t s : Term} {m k : Nat} (h : t.shift m k = s.shift m k) : t = s := by
  have h1 {t : Term} : (t.shift m k).subst (fun i => if i < k then var i else var (i - m)) = t := by
    rw [shift_subst]
    refine (subst_congr fun i => ?_).trans subst_var
    split
    · rfl
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  rw [← h1 (t := t), h, h1]

def inst1 (a : Term) : Nat → Term
  | 0 => a
  | i + 1 => var i

theorem inst_eq {b a : Term} : b.inst a = b.subst (inst1 a) := subst_congr fun i => by cases i <;> rfl

theorem shift1_inst1 {t a : Term} : (t.shift 1 0).subst (inst1 a) = t := by
  rw [shift0_subst]; exact subst_var

theorem shift1_subst {t : Term} {σ : Nat → Term} : (t.shift 1 0).subst (up σ) = (t.subst σ).shift 1 0 := by
  rw [shift0_subst, subst_shift]; rfl

end LeanRules.Term
