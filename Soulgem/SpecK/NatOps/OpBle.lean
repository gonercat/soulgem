import Soulgem.SpecK.NatOps.OpCommon
import Soulgem.SpecK.NatOps.NumFacts
import Soulgem.SpecK.NatOps.BlePinData
import Soulgem.SpecK.NatOps.OpClosed
/-!
# `Nat.ble`'s native step from its own closure's pins

The pins `bleConsts` and `bleDefs` are generated (BlePinData.lean, roots `[Nat.ble]`). The three equations of `ble`
come from the recorded certificate table cut to those pins' rules, link by link (BleLinks*.lean).
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section
set_option maxRecDepth 100000

/-- `ble`'s three equations: `ble 0 b = true`, `ble (succ a) 0 = false`, `ble (succ a) (succ b) = ble a b`
(`cmpEqns` 2 to 4). -/
def bleEqns : Eqns := (cmpEqns.drop 2).take 3

theorem blePins_ok : bleConsts.all (fun p => (bleConsts.lookup p.1).any (constEqB p.2)) = true := by decide +kernel

theorem bleEnv_closed : Closed (pinEnv bleConsts bleDefs) :=
  pinEnv_closed (by decide +kernel) (by decide +kernel)

theorem bleFacts_pinEnv (h : ∀ i, i < 3 → eqnOk bleConsts bleDefs bleEqns i = true) :
    BleFacts (pinEnv bleConsts bleDefs) := by
  have hc := bleEnv_closed
  have hz : constIs (pinEnv bleConsts bleDefs) ``Nat.zero natTy = true := by decide +kernel
  have hs : constIs (pinEnv bleConsts bleDefs) ``Nat.succ natFn = true := by decide +kernel
  have hb : constIs (pinEnv bleConsts bleDefs) ``Nat.ble boolFn2 = true := by decide +kernel
  have tU : ∀ {U Γ} n, (pinEnv bleConsts bleDefs).HasType U Γ (unary n) natTy :=
    unary_typed (constIs_sound hz rfl) (constIs_sound hs rfl)
  have e1 := eqn_isDefEq (i := 0) rfl (h 0 (by decide))
  have e2 := eqn_isDefEq (i := 1) rfl (h 1 (by decide))
  have e3 := eqn_isDefEq (i := 2) rfl (h 2 (by decide))
  refine ⟨constIs_sound hb rfl, ?_, ?_, ?_⟩ <;> intros
  · num_simpa citeO hc tU e1 0 _
  · num_simpa citeO hc tU e2 _ 0
  · num_simpa citeO hc tU e3 _ _

/-- N3 at `Nat.ble`, from closure(`Nat.ble`)'s pins and the `Nat` block only. -/
theorem ble_step_of {env : VEnv} {U : Nat} {Γ : List VExpr}
    (hE : ∀ i, i < 3 → eqnOk bleConsts bleDefs bleEqns i = true) (hB : PinCore bleConsts bleDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.ble a b).lhsB (NatStep.ble a b).rhsB (NatStep.ble a b).ty :=
  have G := (bleFacts_pinEnv hE).mono (pinEnv_le hB)
  (NatFacts.app2 G.ble (natB_unary hN a) (natB_unary hN b)).trans (G.bleU a b)

end
end Soulgem.SpecK.NatOps.Op
