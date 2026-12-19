module

public import Soulgem.SpecK.NatOps.OpCommon
public import Soulgem.SpecK.NatOps.NumFacts
public import Soulgem.SpecK.NatOps.BeqPinData
public import Soulgem.SpecK.NatOps.OpClosed
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # `Nat.beq`'s native step from its own closure's pins -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section
set_option maxRecDepth 100000

def beqEqns : Eqns := cmpEqns.drop 5

theorem beqEqns_length : beqEqns.length = 4 := by decide

theorem beqEnv_closed : Closed (pinEnv beqConsts beqDefs) :=
  pinEnv_closed (by decide +kernel) (by decide +kernel)

theorem beqFacts_pinEnv (h : ∀ i, i < 4 → eqnOk beqConsts beqDefs beqEqns i = true) :
    BeqFacts (pinEnv beqConsts beqDefs) := by
  have hc := beqEnv_closed
  have hz : constIs (pinEnv beqConsts beqDefs) ``Nat.zero natTy = true := by decide +kernel
  have hs : constIs (pinEnv beqConsts beqDefs) ``Nat.succ natFn = true := by decide +kernel
  have hb : constIs (pinEnv beqConsts beqDefs) ``Nat.beq boolFn2 = true := by decide +kernel
  have tZ : ∀ {U Γ}, (pinEnv beqConsts beqDefs).HasType U Γ natZero natTy := constIs_sound hz rfl
  have tS : ∀ {U Γ}, (pinEnv beqConsts beqDefs).HasType U Γ (.const ``Nat.succ []) natFn := constIs_sound hs rfl
  have tU : ∀ {U Γ} n, (pinEnv beqConsts beqDefs).HasType U Γ (unary n) natTy := unary_typed tZ tS
  have e1 := eqn_isDefEq (i := 0) rfl (h 0 (by decide))
  have e2 := eqn_isDefEq (i := 1) rfl (h 1 (by decide))
  have e3 := eqn_isDefEq (i := 2) rfl (h 2 (by decide))
  have e4 := eqn_isDefEq (i := 3) rfl (h 3 (by decide))
  refine ⟨tZ, tS, constIs_sound hb rfl, ?_, ?_, ?_, ?_⟩ <;> intros
  · num_simpa citeO hc tU e1 0 0
  · num_simpa citeO hc tU e2 0 _
  · num_simpa citeO hc tU e3 _ 0
  · num_simpa citeO hc tU e4 _ _

theorem beq_step_of {env : VEnv} {U : Nat} {Γ : List VExpr}
    (hE : ∀ i, i < 4 → eqnOk beqConsts beqDefs beqEqns i = true) (hB : PinCore beqConsts beqDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.beq a b).lhsB (NatStep.beq a b).rhsB (NatStep.beq a b).ty :=
  have G := (beqFacts_pinEnv hE).mono (pinEnv_le hB)
  (NatFacts.app2 G.beq (natB_unary hN a) (natB_unary hN b)).trans (G.beqU a b)

end
end Soulgem.SpecK.NatOps.Op

namespace Soulgem.SpecK.NatOps
abbrev BeqCore (env : Lean4Lean.VEnv) : Prop := Op.PinCore beqConsts beqDefs env
end Soulgem.SpecK.NatOps
