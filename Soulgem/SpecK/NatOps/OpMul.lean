import Soulgem.SpecK.NatOps.OpAdd
import Soulgem.SpecK.NatOps.MulPinData
import Soulgem.SpecK.NatOps.OpClosed
/-!
# `Nat.mul`'s native step from its own closure's pins

closure(`Nat.mul`) holds `Nat.add`'s, so the pins `mulConsts` and `mulDefs` (generated, roots `[Nat.mul]`) hold
`add`'s (`mulPins_add_*`, decided) and `add`'s two equations come from `OpAdd`, monotone to every environment
holding the pins. `mul`'s own two equations are certified here at the `mul` pins' environment, link by link
(MulLinks*.lean).
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section
set_option maxRecDepth 100000

/-- `mul`'s two equations: `mul a 0 = 0`, `mul a (succ b) = add (mul a b) a` (`natEqns`' last two). -/
def mulEqns : Eqns := natEqns.drop 2

theorem mulPins_ok : mulConsts.all (fun p => (mulConsts.lookup p.1).any (constEqB p.2)) = true := by decide +kernel

theorem mulEnv_closed : Closed (pinEnv mulConsts mulDefs) :=
  pinEnv_closed (by decide +kernel) (by decide +kernel)

theorem mulPins_add_consts : addConsts.all (fun p => (mulConsts.lookup p.1).any (constEqB p.2)) = true := by
  decide +kernel

theorem mulPins_add_defs : addDefs.all (fun p => mulDefs.any (fun q => defEqB q.2 p.2)) = true := by decide +kernel

/-- Closure(`Nat.mul`)'s pins hold closure(`Nat.add`)'s. -/
theorem PinCore.of_mul {env : VEnv} (h : PinCore mulConsts mulDefs env) : PinCore addConsts addDefs env :=
  h.mono mulPins_add_consts mulPins_add_defs

/-- What a native `Nat.mul` step needs beyond `add`'s facts. -/
structure MulFacts (env : VEnv) : Prop where
  mul : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.mul []) (.forallE natTy (.forallE natTy natTy))
  mul_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natMul (unary a) natZero) natZero natTy
  mul_succ : ∀ {U Γ a b},
    env.IsDefEq U Γ (natMul (unary a) (natSucc (unary b))) (natAdd (natMul (unary a) (unary b)) (unary a)) natTy

theorem MulFacts.mono {env env' : VEnv} (F : MulFacts env) (le : env ≤ env') : MulFacts env' :=
  ⟨F.mul.mono le, F.mul_zero.mono le, F.mul_succ.mono le⟩

theorem mulFacts_pinEnv (h : ∀ i, i < 2 → eqnOk mulConsts mulDefs mulEqns i = true) :
    MulFacts (pinEnv mulConsts mulDefs) := by
  have hc := mulEnv_closed
  have hz : constIs (pinEnv mulConsts mulDefs) ``Nat.zero natTy = true := by decide +kernel
  have hs : constIs (pinEnv mulConsts mulDefs) ``Nat.succ natFn = true := by decide +kernel
  have hm : constIs (pinEnv mulConsts mulDefs) ``Nat.mul natFn2 = true := by decide +kernel
  have tU : ∀ {U Γ} n, (pinEnv mulConsts mulDefs).HasType U Γ (unary n) natTy :=
    unary_typed (constIs_sound hz rfl) (constIs_sound hs rfl)
  have e1 := eqn_isDefEq (i := 0) rfl (h 0 (by decide))
  have e2 := eqn_isDefEq (i := 1) rfl (h 1 (by decide))
  refine ⟨constIs_sound hm rfl, ?_, ?_⟩ <;> intros
  · num_simpa citeO hc tU e1 _ 0
  · num_simpa citeO hc tU e2 _ _

/-- `NatFacts` (add and mul) at every environment holding `mul`'s pins. -/
theorem mul_natFacts {env : VEnv} (hA : ∀ i, i < 2 → eqnOk addConsts addDefs addEqns i = true)
    (hM : ∀ i, i < 2 → eqnOk mulConsts mulDefs mulEqns i = true) (hB : PinCore mulConsts mulDefs env) :
    NatFacts env :=
  have FA := (addFacts_pinEnv hA).mono (pinEnv_le hB.of_mul)
  have FM := (mulFacts_pinEnv hM).mono (pinEnv_le hB)
  ⟨FA.zero, FA.succ, FA.add, FM.mul, FA.add_zero, FA.add_succ, FM.mul_zero, FM.mul_succ⟩

/-- At `Nat.mul`, from closure(`Nat.mul`)'s pins and the `Nat` block only. -/
theorem mul_step_of {env : VEnv} {U : Nat} {Γ : List VExpr}
    (hA : ∀ i, i < 2 → eqnOk addConsts addDefs addEqns i = true)
    (hM : ∀ i, i < 2 → eqnOk mulConsts mulDefs mulEqns i = true) (hB : PinCore mulConsts mulDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.mul a b).lhsB (NatStep.mul a b).rhsB (NatStep.mul a b).ty :=
  NatStep.soundB hN (.mul a b) (mul_natFacts hA hM hB)

end
end Soulgem.SpecK.NatOps.Op
