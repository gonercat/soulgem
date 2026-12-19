module

public import Soulgem.SpecK.NatOps.OpCommon
public import Soulgem.SpecK.NatOps.NumFacts
public import Soulgem.SpecK.NatOps.AddPinData
public import Soulgem.SpecK.NatOps.OpClosed
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # `Nat.add`'s native step from its own closure's pins -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section
set_option maxRecDepth 100000

def addEqns : Eqns := natEqns.take 2

theorem addEqns_length : addEqns.length = 2 := by decide

theorem addPins_ok : addConsts.all (fun p => (addConsts.lookup p.1).any (constEqB p.2)) = true := by decide +kernel

theorem addPins_core : addConsts.all (fun p => natCoreConsts.any (fun q => constEqB q.2 p.2)) = true := by
  decide +kernel

theorem addPins_defs : addDefs.all (fun p => natCoreDefs.any (fun q => defEqB q.2 p.2)) = true := by
  decide +kernel

theorem addEnv_closed : Closed (pinEnv addConsts addDefs) := pinEnv_closed addPins_core addPins_defs

theorem addFacts_pinEnv (h : ∀ i, i < 2 → eqnOk addConsts addDefs addEqns i = true) :
    AddFacts (pinEnv addConsts addDefs) := by
  have hc := addEnv_closed
  have hz : constIs (pinEnv addConsts addDefs) ``Nat.zero natTy = true := by decide +kernel
  have hs : constIs (pinEnv addConsts addDefs) ``Nat.succ natFn = true := by decide +kernel
  have ha : constIs (pinEnv addConsts addDefs) ``Nat.add natFn2 = true := by decide +kernel
  have tZ : ∀ {U Γ}, (pinEnv addConsts addDefs).HasType U Γ natZero natTy := constIs_sound hz rfl
  have tS : ∀ {U Γ}, (pinEnv addConsts addDefs).HasType U Γ (.const ``Nat.succ []) natFn := constIs_sound hs rfl
  have tU : ∀ {U Γ} n, (pinEnv addConsts addDefs).HasType U Γ (unary n) natTy := unary_typed tZ tS
  have e1 := eqn_isDefEq (i := 0) rfl (h 0 (by decide))
  have e2 := eqn_isDefEq (i := 1) rfl (h 1 (by decide))
  refine ⟨tZ, tS, constIs_sound ha rfl, ?_, ?_⟩ <;> intros
  · num_simpa citeO hc tU e1 _ 0
  · num_simpa citeO hc tU e2 _ _

theorem add_step_of {env : VEnv} {U : Nat} {Γ : List VExpr} (hE : ∀ i, i < 2 → eqnOk addConsts addDefs addEqns i = true)
    (hB : PinCore addConsts addDefs env) (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.add a b).lhsB (NatStep.add a b).rhsB (NatStep.add a b).ty := by
  have F := (addFacts_pinEnv hE).mono (pinEnv_le hB)
  exact (NatFacts.app2 F.add (natB_unary hN a) (natB_unary hN b)).trans
    ((F.addU a b).trans (natB_unary hN _).symm)

end
end Soulgem.SpecK.NatOps.Op
