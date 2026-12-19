module

public import Soulgem.SpecK.NatOps.OpCommon
public import Soulgem.SpecK.NatOps.NumFacts
public import Soulgem.SpecK.NatOps.BlePinData
public import Soulgem.SpecK.NatOps.OpClosed
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # `Nat.ble`'s native step from its own closure's pins -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section
set_option maxRecDepth 100000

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

theorem ble_step_of {env : VEnv} {U : Nat} {Γ : List VExpr}
    (hE : ∀ i, i < 3 → eqnOk bleConsts bleDefs bleEqns i = true) (hB : PinCore bleConsts bleDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.ble a b).lhsB (NatStep.ble a b).rhsB (NatStep.ble a b).ty :=
  have G := (bleFacts_pinEnv hE).mono (pinEnv_le hB)
  (NatFacts.app2 G.ble (natB_unary hN a) (natB_unary hN b)).trans (G.bleU a b)

end
end Soulgem.SpecK.NatOps.Op
