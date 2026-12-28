module

public import Soulgem.Rules.Connect.Reduce

/-! What inference and equality need. A row of the table of equalities is an `At`: the two sides share a type. -/

@[expose] public section

set_option autoImplicit false

namespace Laws

open LeanRules LeanRules.Term OwnTheory Needs

variable {E : Env} {n : Nat} {Γ : Ctx} {ρ σ : Nat → Term}

/-! ### Equality -/

end Laws
