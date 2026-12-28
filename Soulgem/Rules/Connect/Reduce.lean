module

public import Soulgem.Rules.Connect.Inversion

/-! The evaluator's laws at types that the run knows. What a law cannot get from the rules is a premise: an equality of
two types that the run can compare. -/

@[expose] public section

set_option autoImplicit false

namespace Laws

open LeanRules LeanRules.Term OwnTheory Needs

variable {E : Env} {n : Nat} {Γ : Ctx}

/-! ### Tools -/

def cons (a : Term) (ρ : Nat → Term) : Nat → Term
  | 0 => a
  | i + 1 => ρ i

theorem up_inst {t a : Term} {ρ : Nat → Term} : (t.subst (up ρ)).inst a = t.subst (cons a ρ) := by
  rw [inst_eq, subst_subst]
  refine subst_congr fun i => ?_
  cases i with
  | zero => rfl
  | succ i => exact shift1_inst1

/-! ### The judgement: `r` stands for `a` at the type `T` of the place

The rule of conversion does not ask that the new type is a type, so that is part of the judgement. -/

structure At (E : Env) (n : Nat) (Γ : Ctx) (a r T : Term) : Prop where
  right : HasType E n Γ r T
  eq : DefEq E n Γ a r

/-- `e` is the type of the constant at equal levels: bookkeeping. -/
theorem At.const {c : Const} {ls ls' : List Level} (hc : c ∈ E.consts) (h1 : ls.length = c.univs) (h2 : ls'.length = c.univs)
    (s1 : ∀ l ∈ ls, l.Scoped n) (s2 : ∀ l ∈ ls', l.Scoped n) (hl : LevelsEquiv ls ls')
    (e : DefEq E n Γ (c.type.instL ls') (c.type.instL ls)) : At E n Γ (.const c.name ls) (.const c.name ls') (c.type.instL ls) :=
  have h := HasType.const hc h1 s1
  have h' := HasType.const hc h2 s2
  ⟨.conv h' e, .const h h' hl⟩

end Laws
