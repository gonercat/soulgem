module

public import Metalean.Syntax.Reduction
public import Metalean.Typing.Inductive.Rule

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-- A step at the head. The major premise of a recursor may be replaced by an equal term: by any if it reads no variable of `N`, and else by the
constructor at its projections. -/
inductive HeadStep (J : TypingRel ζ ℓ) (E : Env ζ) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (N : Var n → Prop) : Expr ζ ℓ n → Expr ζ ℓ n → Prop
  | red {t u} : WHRed E t u → HeadStep J E Γ N t u
  | major {ι} {F : Eliminator ζ ℓ n ι} {k is x y A} : J Γ x y A → x.Only (¬ N ·) ∨ (∃ c, y = (F.args.grp E k.1).rebuild k.2 c x) →
      HeadStep J E Γ N (F.apply k is x) (F.apply k is y)
  | frame {t u} (K : Frame ζ ℓ n) : HeadStep J E Γ N t u → HeadStep J E Γ N (K.plug t) (K.plug u)

/-- By steps at its head, `t` is binders whose domains read no variable of `N`, and then a variable of `N` at arguments that read none, or it reads none. -/
inductive Shown (J : TypingRel ζ ℓ) (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → (Var n → Prop) → Expr ζ ℓ n → Prop
  | free {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {t} : t.Only (¬ N ·) → Shown J E Γ N t
  | pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {A b} : A.Only (¬ N ·) → Shown J E (Γ.snoc A) (Fin.lastCases False N) b → Shown J E Γ N (.forallE A b)
  | type {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {x} {is : Subst ζ ℓ k n} : N x → (∀ i, (is i).Only (¬ N ·)) → Shown J E Γ N ((Expr.var x).apps is)
  | step {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {t u} : HeadStep J E Γ N t u → Shown J E Γ N u → Shown J E Γ N t

inductive ShownCtor (J : TypingRel ζ ℓ) (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → (Var n → Prop) → Expr ζ ℓ n → Prop
  | field {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {A b} : Shown J E Γ N A → ShownCtor J E (Γ.snoc A) (Fin.lastCases False N) b → ShownCtor J E Γ N (.forallE A b)
  | result {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {x} {is : Subst ζ ℓ k n} : N x → (∀ i, (is i).Only (¬ N ·)) → ShownCtor J E Γ N ((Expr.var x).apps is)

section
variable {J : TypingRel ζ ℓ} {E : Env ζ}

theorem HeadStep.mono {J' : TypingRel ζ ℓ} (hJ : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b t}, J Γ a b t → J' Γ a b t) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {t u}
    (h : HeadStep J E Γ N t u) : HeadStep J' E Γ N t u := by
  induction h with
  | red h => exact .red h
  | major h h' => exact .major (hJ h) h'
  | frame K _ ih => exact .frame K ih

theorem Shown.mono {J' : TypingRel ζ ℓ} (hJ : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b t}, J Γ a b t → J' Γ a b t) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {t}
    (h : Shown J E Γ N t) : Shown J' E Γ N t := by
  induction h with
  | free h => exact .free h
  | pi h _ ih => exact .pi h ih
  | type h1 h2 => exact .type h1 h2
  | step h _ ih => exact .step (h.mono hJ) ih

theorem ShownCtor.mono {J' : TypingRel ζ ℓ} (hJ : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b t}, J Γ a b t → J' Γ a b t) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {t}
    (h : ShownCtor J E Γ N t) : ShownCtor J' E Γ N t := by
  induction h with
  | field h _ ih => exact .field (h.mono hJ) ih
  | result h1 h2 => exact .result h1 h2

end

end Metalean
