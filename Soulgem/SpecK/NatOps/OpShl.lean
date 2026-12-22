module

public import Soulgem.SpecK.NatOps.OpMul
public import Soulgem.SpecK.NatOps.NumShift
public import Soulgem.SpecK.NatOps.ShlPinData
public import Soulgem.SpecK.NatOps.OpClosed
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # `Nat.shiftLeft`'s native step from its own closure's pins -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section
set_option maxRecDepth 100000

def shlEqns : Eqns := shiftEqns.take 2

theorem shlEqns_length : shlEqns.length = 2 := by decide

theorem shlPins_ok : shlConsts.all (fun p => (shlConsts.lookup p.1).any (constEqB p.2)) = true := by
  decide +kernel

def shlClosedB : Bool :=
  shlConsts.all (fun p => exprClosedB p.2.type 0) &&
    shlDefs.all fun p => exprClosedB p.2.lhs 0 && exprClosedB p.2.rhs 0 && exprClosedB p.2.type 0

theorem shlClosedB_true : shlClosedB = true := by decide +kernel

theorem shlEnv_closed : Closed (pinEnv shlConsts shlDefs) := by
  have h := shlClosedB_true
  simp only [shlClosedB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun {n ci} hn => ?_, ?_⟩
  · exact ⟨.zero, exprClosedB_sound (h.1 _ (lookup_mem hn)), trivial⟩
  · rintro df ⟨p, hp, rfl⟩
    have := h.2 p hp
    exact ⟨⟨exprClosedB_sound this.1.1, exprClosedB_sound this.2⟩,
      ⟨exprClosedB_sound this.1.2, exprClosedB_sound this.2⟩⟩

theorem shlPins_mul_consts : mulConsts.all (fun p => (shlConsts.lookup p.1).any (constEqB p.2)) = true := by
  decide +kernel

theorem shlPins_mul_defs : mulDefs.all (fun p => shlDefs.any (fun q => defEqB q.2 p.2)) = true := by
  decide +kernel

theorem PinCore.of_shl {env : VEnv} (h : PinCore shlConsts shlDefs env) : PinCore mulConsts mulDefs env :=
  h.mono shlPins_mul_consts shlPins_mul_defs

/-- What a native `Nat.shiftLeft` step needs beyond `mul`'s facts. -/
structure ShlFacts (env : VEnv) : Prop where
  shl : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.shiftLeft []) natFn2
  shlU : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 ``Nat.shiftLeft (unary a) (unary b)) (unary (a <<< b)) natTy

theorem ShlFacts.mono {env env' : VEnv} (F : ShlFacts env) (le : env ≤ env') : ShlFacts env' :=
  ⟨F.shl.mono le, fun a b => (F.shlU a b).mono le⟩

theorem shlFacts_pinEnv (F : NatFacts (pinEnv shlConsts shlDefs))
    (h : EqnsOk shlConsts shlDefs shlEqns) : ShlFacts (pinEnv shlConsts shlDefs) := by
  have hc := shlEnv_closed
  have hl : constIs (pinEnv shlConsts shlDefs) ``Nat.shiftLeft natFn2 = true := by decide +kernel
  have hl' : ∀ {U Γ}, (pinEnv shlConsts shlDefs).HasType U Γ (.const ``Nat.shiftLeft []) natFn2 :=
    constIs_sound hl rfl
  have tU : ∀ {U Γ} n, (pinEnv shlConsts shlDefs).HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  have e1 := eqn_isDefEq (i := 0) rfl h
  have e2 := eqn_isDefEq (i := 1) rfl h
  refine ⟨hl', fun {U Γ} a b => ?_⟩
  induction b generalizing a with
  | zero => simpa [app2, natMul, natSucc, natZero, natTy, unary, VExpr.inst, VExpr.instL, instVar, unary_liftN,
      unary_inst1, Γ2] using citeO hc tU e1 a 0
  | succ b ih =>
    have E : (pinEnv shlConsts shlDefs).IsDefEq U Γ (app2 ``Nat.shiftLeft (unary a) (unary (b + 1)))
        (app2 ``Nat.shiftLeft (natMul (unary 2) (unary a)) (unary b)) natTy := by
      simpa [app2, natMul, natSucc, natZero, natTy, unary, VExpr.inst, VExpr.instL, instVar, unary_liftN,
        unary_inst1, Γ2] using citeO hc tU e2 a b
    have C : (pinEnv shlConsts shlDefs).IsDefEq U Γ (app2 ``Nat.shiftLeft (natMul (unary 2) (unary a)) (unary b))
        (app2 ``Nat.shiftLeft (unary (2 * a)) (unary b)) natTy := NatFacts.app2 hl' (F.mulU 2 a) (tU b)
    simpa [Nat.shiftLeft_succ_inside] using E.trans (C.trans (ih (2 * a)))

theorem shl_step_of {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr}
    (hA : EqnsOk addConsts addDefs addEqns)
    (hM : EqnsOk mulConsts mulDefs mulEqns)
    (hS : EqnsOk shlConsts shlDefs shlEqns) (hB : PinCore shlConsts shlDefs env)
    (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.shl a b).lhsB (NatStep.shl a b).rhsB (NatStep.shl a b).ty :=
  have F : NatFacts (pinEnv shlConsts shlDefs) :=
    mul_natFacts hA hM (pinCore_pinEnv shlPins_ok).of_shl
  have H := (shlFacts_pinEnv F hS).mono (pinEnv_le hB)
  (NatFacts.app2 H.shl (natB_unary hN a) (natB_unary hN b)).trans
    ((H.shlU a b).trans (natB_unary hN _).symm)

end
end Soulgem.SpecK.NatOps.Op
