module

public import Soulgem.Rules.Connect.Generated

/-! What a recursor step and a change of constructor parameters ask of a run: levels and arguments equal, one by one. -/

@[expose] public section

set_option autoImplicit false

namespace Laws

open LeanRules LeanRules.Term OwnTheory Needs

variable {E : Env} {n : Nat} {Γ : Ctx} {ρ σ : Nat → Term}

/-! ### Arguments for a telescope are a substitution -/

def ext (ρ : Nat → Term) : List Term → Nat → Term
  | [] => ρ
  | a :: as => ext (cons a ρ) as

end Laws
