import Soulgem.SpecK.NatOps.Num
/-!
# Native subtraction

The kernel reduces `Nat.sub` on literals natively; `Nat.div` and `Nat.mod` recurse through it
(`div.go`: `dite (y ≤ x) (go (x - y) + 1) 0`). As for the other families (`NatFacts2`), the
checker certifies the environment's own equations once, stated at closed unary arguments so they
are monotone, and a native step is a derivation by induction on the meta-level numbers.
Prelude: `Nat.pred zero = zero`, `Nat.pred (succ n) = n`, `Nat.sub a 0 = a`,
`Nat.sub a (succ b) = Nat.pred (Nat.sub a b)`.
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

def natPred (a : VExpr) : VExpr := .app (.const ``Nat.pred []) a
def natSub (a b : VExpr) : VExpr := .app (.app (.const ``Nat.sub []) a) b

/-- What the checker knows about `Nat.pred` and `Nat.sub` once their equations are certified. -/
structure NatFactsSub (env : VEnv) : Prop where
  pred : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.pred []) (.forallE natTy natTy)
  sub : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.sub []) (.forallE natTy (.forallE natTy natTy))
  pred_zero : ∀ {U Γ}, env.IsDefEq U Γ (natPred natZero) natZero natTy
  pred_succ : ∀ {U Γ a}, env.IsDefEq U Γ (natPred (natSucc (unary a))) (unary a) natTy
  sub_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natSub (unary a) natZero) (unary a) natTy
  sub_succ : ∀ {U Γ a b}, env.IsDefEq U Γ (natSub (unary a) (natSucc (unary b)))
    (natPred (natSub (unary a) (unary b))) natTy

namespace NatFactsSub
variable {env : VEnv} {U : Nat} {Γ : List VExpr} (S : NatFactsSub env)
include S

theorem mono {env' : VEnv} (le : env ≤ env') : NatFactsSub env' :=
  ⟨S.pred.mono le, S.sub.mono le, S.pred_zero.mono le, S.pred_succ.mono le, S.sub_zero.mono le,
    S.sub_succ.mono le⟩

theorem predU : ∀ a, env.IsDefEq U Γ (natPred (unary a)) (unary (a - 1)) natTy
  | 0 => by simpa [unary] using S.pred_zero
  | a + 1 => by simpa [unary] using S.pred_succ (a := a)

theorem subU (a : Nat) : ∀ b, env.IsDefEq U Γ (natSub (unary a) (unary b)) (unary (a - b)) natTy
  | 0 => by simpa [unary] using S.sub_zero (a := a)
  | b + 1 => by
    have h := (S.sub_succ (a := a) (b := b)).trans ((VEnv.IsDefEq.appDF S.pred (subU a b)).trans (S.predU (a - b)))
    simpa [unary, Nat.sub_add_eq] using h

end NatFactsSub
end Soulgem.SpecK.NatOps
