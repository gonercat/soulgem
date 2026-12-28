module

public meta import Lean.Elab.Term
public import Soulgem.Checker.Evaluate.R

/-! The constructors of an inductive type that have no arguments, as a list. -/

open Lean Elab Term

elab "ctors%" n:ident : term => do
  let some (.inductInfo i) := (← getEnv).find? (← realizeGlobalConstNoOverloadWithInfo n) | throwErrorAt n "no inductive type"
  let l ← i.ctors.filterM fun c => return ((← getConstInfoCtor c).numFields == 0)
  return ← l.foldrM (fun c l => do Meta.mkAppM ``List.cons #[mkConst c, l]) (← Meta.mkAppOptM ``List.nil #[mkConst i.name])

@[expose] public section

namespace Soulgem.R

def allFn : List Fn := ctors% Fn

/-- A number for each procedure. -/
def Fn.no : Fn → Nat
  | .own n => 200 + n
  | f => f.ctorIdx

theorem Fn.no_inj {f g : Fn} (h : f.no = g.no) : f = g := by
  have e (f : Fn) : (∃ n, f = .own n) ∨ (f.no < 200 ∧ allFn[f.no]? = some f) := by
    cases f <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨by decide, rfl⟩
  rcases e f with ⟨n, rfl⟩ | ⟨a, b⟩ <;> rcases e g with ⟨k, rfl⟩ | ⟨c, d⟩
  · exact congrArg Fn.own (Nat.add_left_cancel h)
  · exact absurd (h ▸ c) (by simp [Fn.no])
  · exact absurd (h ▸ a) (by simp [Fn.no])
  · rw [h, d] at b; exact (Option.some.inj b).symm

end Soulgem.R
