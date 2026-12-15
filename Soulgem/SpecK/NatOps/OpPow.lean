import Soulgem.SpecK.NatOps.OpMul
import Soulgem.SpecK.NatOps.PowPinData
import Soulgem.SpecK.NatOps.OpClosed
/-!
# KN r6: `Nat.pow`'s native step from its own closure's pins

closure(`Nat.pow`) holds `Nat.mul`'s and `Nat.add`'s, so the pins `powConsts` and `powDefs` (generated, roots
`[Nat.pow]`) hold `mul`'s (`powPins_mul_*`, decided), and `add`'s and `mul`'s equations come from `OpAdd` and
`OpMul`. `pow`'s own two equations are certified here at the `pow` pins' environment, link by link (PowLinks*.lean).
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section
set_option maxRecDepth 100000

/-- `pow`'s two equations: `pow a 0 = 1`, `pow a (succ b) = mul (pow a b) a` (`cmpEqns`' first two). -/
def powEqns : Eqns := cmpEqns.take 2

theorem powPins_ok : powConsts.all (fun p => (powConsts.lookup p.1).any (constEqB p.2)) = true := by decide +kernel

theorem powEnv_closed : Closed (pinEnv powConsts powDefs) :=
  pinEnv_closed (by decide +kernel) (by decide +kernel)

theorem powPins_mul_consts : mulConsts.all (fun p => (powConsts.lookup p.1).any (constEqB p.2)) = true := by
  decide +kernel

theorem powPins_mul_defs : mulDefs.all (fun p => powDefs.any (fun q => defEqB q.2 p.2)) = true := by decide +kernel

/-- Closure(`Nat.pow`)'s pins hold closure(`Nat.mul`)'s. -/
theorem PinCore.of_pow {env : VEnv} (h : PinCore powConsts powDefs env) : PinCore mulConsts mulDefs env :=
  h.mono powPins_mul_consts powPins_mul_defs

/-- What a native `Nat.pow` step needs beyond `NatFacts`. -/
structure PowFacts (env : VEnv) : Prop where
  pow : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.pow []) (.forallE natTy (.forallE natTy natTy))
  pow_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natPow (unary a) natZero) (unary 1) natTy
  pow_succ : ∀ {U Γ a b}, env.IsDefEq U Γ (natPow (unary a) (natSucc (unary b)))
    (natMul (natPow (unary a) (unary b)) (unary a)) natTy

theorem PowFacts.mono {env env' : VEnv} (G : PowFacts env) (le : env ≤ env') : PowFacts env' :=
  ⟨G.pow.mono le, G.pow_zero.mono le, G.pow_succ.mono le⟩

theorem PowFacts.powU {env : VEnv} {U : Nat} {Γ : List VExpr} (F : NatFacts env) (G : PowFacts env) (a : Nat) :
    ∀ b, env.IsDefEq U Γ (natPow (unary a) (unary b)) (unary (a ^ b)) natTy
  | 0 => G.pow_zero
  | b + 1 => G.pow_succ.trans ((NatFacts.app2 F.mul (G.powU F a b) (F.unary_ty a)).trans (F.mulU _ _))

theorem powFacts_pinEnv (h : ∀ i, i < 2 → eqnOk powConsts powDefs powEqns i = true) :
    PowFacts (pinEnv powConsts powDefs) := by
  have hc := powEnv_closed
  have hz : constIs (pinEnv powConsts powDefs) ``Nat.zero natTy = true := by decide +kernel
  have hs : constIs (pinEnv powConsts powDefs) ``Nat.succ natFn = true := by decide +kernel
  have hp : constIs (pinEnv powConsts powDefs) ``Nat.pow natFn2 = true := by decide +kernel
  have tU : ∀ {U Γ} n, (pinEnv powConsts powDefs).HasType U Γ (unary n) natTy :=
    unary_typed (constIs_sound hz rfl) (constIs_sound hs rfl)
  have e1 := eqn_isDefEq (i := 0) rfl (h 0 (by decide))
  have e2 := eqn_isDefEq (i := 1) rfl (h 1 (by decide))
  refine ⟨constIs_sound hp rfl, ?_, ?_⟩ <;> intros
  · num_simpa citeO hc tU e1 _ 0
  · num_simpa citeO hc tU e2 _ _

/-- The native step at `Nat.pow` holds, from closure(`Nat.pow`)'s pins and the `Nat` block only. -/
theorem pow_step_of {env : VEnv} {U : Nat} {Γ : List VExpr}
    (hA : ∀ i, i < 2 → eqnOk addConsts addDefs addEqns i = true)
    (hM : ∀ i, i < 2 → eqnOk mulConsts mulDefs mulEqns i = true)
    (hP : ∀ i, i < 2 → eqnOk powConsts powDefs powEqns i = true) (hB : PinCore powConsts powDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.pow a b).lhsB (NatStep.pow a b).rhsB (NatStep.pow a b).ty :=
  have F := mul_natFacts hA hM hB.of_pow
  have G := (powFacts_pinEnv hP).mono (pinEnv_le hB)
  (NatFacts.app2 G.pow (natB_unary hN a) (natB_unary hN b)).trans ((G.powU F a b).trans (natB_unary hN _).symm)

end
end Soulgem.SpecK.NatOps.Op
