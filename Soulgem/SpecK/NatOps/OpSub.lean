import Soulgem.SpecK.NatOps.OpCommon
import Soulgem.SpecK.NatOps.SubPinData
import Soulgem.SpecK.NatOps.OpClosed
/-!
# `Nat.sub`'s native step from its own closure's pins

The pins `subConsts` and `subDefs` are generated (SubPinData.lean, roots `[Nat.sub]`; closure(`Nat.sub`) holds
`Nat.pred` and neither `Nat.add` nor `Nat.mul` itself). The four equations of `pred` and `sub` come from the
recorded certificate table cut to those pins' rules, link by link (SubLinks*.lean). The facts are `NatFactsSub`.
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section
set_option maxRecDepth 100000

/-- The four equations of `pred` and `sub` (`subEqns`). -/
def subEqnsOp : Eqns := subEqns

theorem subPins_ok : subConsts.all (fun p => (subConsts.lookup p.1).any (constEqB p.2)) = true := by decide +kernel

theorem subEnv_closed : Closed (pinEnv subConsts subDefs) :=
  pinEnv_closed (by decide +kernel) (by decide +kernel)

theorem subFacts_pinEnv (h : ∀ i, i < 4 → eqnOk subConsts subDefs subEqnsOp i = true) :
    NatFactsSub (pinEnv subConsts subDefs) := by
  have hc := subEnv_closed
  have hz : constIs (pinEnv subConsts subDefs) ``Nat.zero natTy = true := by decide +kernel
  have hs : constIs (pinEnv subConsts subDefs) ``Nat.succ natFn = true := by decide +kernel
  have hp : constIs (pinEnv subConsts subDefs) ``Nat.pred natFn = true := by decide +kernel
  have hu : constIs (pinEnv subConsts subDefs) ``Nat.sub natFn2 = true := by decide +kernel
  have tU : ∀ {U Γ} n, (pinEnv subConsts subDefs).HasType U Γ (unary n) natTy :=
    unary_typed (constIs_sound hz rfl) (constIs_sound hs rfl)
  have e1 := eqn_isDefEq (i := 0) rfl (h 0 (by decide))
  have e2 := eqn_isDefEq (i := 1) rfl (h 1 (by decide))
  have e3 := eqn_isDefEq (i := 2) rfl (h 2 (by decide))
  have e4 := eqn_isDefEq (i := 3) rfl (h 3 (by decide))
  refine ⟨constIs_sound hp rfl, constIs_sound hu rfl, ?_, ?_, ?_, ?_⟩ <;> intros
  · num_simpa citeO hc tU e1 0 0
  · num_simpa citeO hc tU e2 _ 0
  · num_simpa citeO hc tU e3 _ 0
  · num_simpa citeO hc tU e4 _ _

/-- N3 at `Nat.sub`, from closure(`Nat.sub`)'s pins and the `Nat` block only. -/
theorem sub_step_of {env : VEnv} {U : Nat} {Γ : List VExpr}
    (hE : ∀ i, i < 4 → eqnOk subConsts subDefs subEqnsOp i = true) (hB : PinCore subConsts subDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.sub a b).lhsB (NatStep.sub a b).rhsB (NatStep.sub a b).ty :=
  have S := (subFacts_pinEnv hE).mono (pinEnv_le hB)
  (NatFacts.app2 S.sub (natB_unary hN a) (natB_unary hN b)).trans ((S.subU a b).trans (natB_unary hN _).symm)

end
end Soulgem.SpecK.NatOps.Op
