module

public import Soulgem.Rules.Connect.Generated
public import Soulgem.Rules.Connect.Fit
public import Soulgem.Rules.Statement

/-! `Adds` supplies the premises that the laws ask for. -/

@[expose] public section

set_option autoImplicit false

namespace Laws

open LeanRules LeanRules.Term OwnTheory Needs

variable {E : Env} {n : Nat}

/-! ### What `Adds` gives -/

theorem isTele_ctx : ∀ {Θ : Tele} {Γ : Ctx}, CtxOK E n Γ → IsTele E n Γ Θ → CtxOK E n (Θ.reverse ++ Γ)
  | [], _, h, _ => h
  | A :: Θ, Γ, h, ht => by have := isTele_ctx (Θ := Θ) (h.cons ht.1) ht.2; simpa using this

/-- A constant at equal levels: no comparison. -/
theorem Adds.const_eq (K : ClosedEnv E) (hE : ScopedEnv E) (A : Adds E) {Γ : Ctx} {c : Const} {ls ls' : List Level} (hc : c ∈ E.consts) (h1 : ls.length = c.univs)
    (h2 : ls'.length = c.univs) (s1 : ∀ l ∈ ls, l.Scoped n) (s2 : ∀ l ∈ ls', l.Scoped n) (e : LevelsEquiv ls ls') :
    At E n Γ (.const c.name ls) (.const c.name ls') (c.type.instL ls) := by
  have cv {vs} : (c.type.instL vs).Below 0 := by rw [below_instL]; exact K.const _ hc
  exact .const hc h1 h2 s1 s2 e (.symm (defEq_nil K cv cv (A.levels c hc n ls ls' h1 h2 s1 s2 e)))

end Laws
