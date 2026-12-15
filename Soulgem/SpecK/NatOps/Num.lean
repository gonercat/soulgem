import Soulgem.SpecK.NatOps.Weaken
/-!
# Numerals

The checker's numeral for a literal `n` is `num n`, a term over `Nat.zero`, `Nat.succ`, `Nat.add`
and `Nat.mul` with `O(log n)` nodes:

  `num n = succⁿ zero` for `n < 256`,  `num n = add (mul 2 (num (n / 2))) (n % 2)` above.

Small literals stay in the kernel's constructor form: Prelude uses them before `Nat.mul` exists,
and character codes stay a few dozen nodes.

The kernel's meaning of the literal is `succⁿ zero` (`unary n`), exponential in the bits. `num_eq`
derives `num n ≡ unary n` from the defining equations of `add` and `mul` alone, so a native step
`add (num a) (num b) ≡ num (a + b)` (`NatStep`) is a derivation whatever the size of `a` and `b`:
the derivation is exponential, and the checker never builds it.

`NatFacts` is what that needs from the environment: the constants' types and four equations,
stated at every universe bound and context and only at closed arguments `unary k`, so the facts are
monotone in the environment. `NumCert.lean` establishes them from equations the checker certifies
once in the empty context (operations are characterised by certified equations, not names).
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

def natTy : VExpr := .const ``Nat []
def natZero : VExpr := .const ``Nat.zero []
def natSucc (e : VExpr) : VExpr := .app (.const ``Nat.succ []) e
def natAdd (a b : VExpr) : VExpr := .app (.app (.const ``Nat.add []) a) b
def natMul (a b : VExpr) : VExpr := .app (.app (.const ``Nat.mul []) a) b

/-- `succⁿ zero`. -/
def unary : Nat → VExpr
  | 0 => natZero
  | n + 1 => natSucc (unary n)

/-- The checker's numeral: `O(log n)` nodes above 256. -/
def num (n : Nat) : VExpr :=
  if n < 256 then unary n else natAdd (natMul (unary 2) (num (n / 2))) (unary (n % 2))
decreasing_by omega

theorem unary_closed : ∀ n, (unary n).ClosedN
  | 0 => trivial
  | n + 1 => ⟨trivial, unary_closed n⟩

theorem unary_typed {env : VEnv} {U : Nat} {Γ : List VExpr} (hz : env.HasType U Γ natZero natTy)
    (hs : env.HasType U Γ (.const ``Nat.succ []) (.forallE natTy natTy)) :
    ∀ n, env.HasType U Γ (unary n) natTy
  | 0 => hz
  | n + 1 => .appDF hs (unary_typed hz hs n)

/-- What the checker knows about `Nat` once its equations are certified. -/
structure NatFacts (env : VEnv) : Prop where
  zero : ∀ {U Γ}, env.HasType U Γ natZero natTy
  succ : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.succ []) (.forallE natTy natTy)
  add : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.add []) (.forallE natTy (.forallE natTy natTy))
  mul : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.mul []) (.forallE natTy (.forallE natTy natTy))
  add_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natAdd (unary a) natZero) (unary a) natTy
  add_succ : ∀ {U Γ a b},
    env.IsDefEq U Γ (natAdd (unary a) (natSucc (unary b))) (natSucc (natAdd (unary a) (unary b))) natTy
  mul_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natMul (unary a) natZero) natZero natTy
  mul_succ : ∀ {U Γ a b},
    env.IsDefEq U Γ (natMul (unary a) (natSucc (unary b))) (natAdd (natMul (unary a) (unary b)) (unary a)) natTy

namespace NatFacts
variable {env : VEnv} {U : Nat} {Γ : List VExpr} (F : NatFacts env)
include F

theorem mono {env' : VEnv} (le : env ≤ env') : NatFacts env' :=
  ⟨F.zero.mono le, F.succ.mono le, F.add.mono le, F.mul.mono le, F.add_zero.mono le,
    F.add_succ.mono le, F.mul_zero.mono le, F.mul_succ.mono le⟩

omit F in
/-- Congruence for a binary operation on `Nat` with any constant result type (`Nat`, `Bool`). -/
theorem app2 {f a a' b b' : VExpr} {c : Name}
    (hf : env.HasType U Γ f (.forallE natTy (.forallE natTy (.const c []))))
    (ha : env.IsDefEq U Γ a a' natTy) (hb : env.IsDefEq U Γ b b' natTy) :
    env.IsDefEq U Γ (.app (.app f a) b) (.app (.app f a') b') (.const c []) :=
  .appDF (.appDF hf ha) hb

theorem unary_ty (n : Nat) : env.HasType U Γ (unary n) natTy := unary_typed F.zero F.succ n

theorem addU (a : Nat) : ∀ b, env.IsDefEq U Γ (natAdd (unary a) (unary b)) (unary (a + b)) natTy
  | 0 => F.add_zero
  | b + 1 => F.add_succ.trans (.appDF F.succ (addU a b))

theorem mulU (a : Nat) : ∀ b, env.IsDefEq U Γ (natMul (unary a) (unary b)) (unary (a * b)) natTy
  | 0 => F.mul_zero
  | b + 1 => F.mul_succ.trans ((app2 F.add (mulU a b) (F.unary_ty a)).trans (F.addU _ _))

theorem num_eq (n : Nat) : env.IsDefEq U Γ (num n) (unary n) natTy := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [num]; split
    · exact F.unary_ty n
    · have h := (app2 F.add (app2 F.mul (F.unary_ty 2) (ih (n / 2) (by omega)))
        (F.unary_ty (n % 2))).trans ((app2 F.add (F.mulU 2 (n / 2)) (F.unary_ty _)).trans (F.addU _ _))
      rwa [Nat.div_add_mod] at h

end NatFacts
end Soulgem.SpecK.NatOps
