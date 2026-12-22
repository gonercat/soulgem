module

public import Soulgem.SpecK.NatOps.WFEnv
public import Soulgem.SpecK.NatOps.WFClosed
public import Soulgem.SpecK.NatOps.OpAdd
public import Soulgem.SpecK.NatOps.OpBle
public import Soulgem.SpecK.NatOps.OpSub
public import Soulgem.SpecK.NatOps.OpBeq
public import Soulgem.SpecK.NatOps.Step
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # The WF tier's native step, generic in the operation -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem WFOp.step {kp : Soulgem.Spec.KProfile} {o : WFOp} {c : Name} {f : Nat → Nat → Nat} {env : VEnv} {U : Nat} {Γ : List VExpr}
    (H : BinFacts o.env c f) (hG : Core.coreEnvOf o.groups ≤ env) (hB : PinCore o.consts o.defs env)
    (hN : Soulgem.SpecK.NatIn kp env) (a b : Nat) :
    env.IsDefEq U Γ (app2 c (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)) (Soulgem.Spec.natB (f a b)) natTy :=
  have H := H.mono (wfEnv_le hG hB)
  (NatFacts.app2 H.ty (natB_unary hN a) (natB_unary hN b)).trans ((H.eqn a b).trans (natB_unary hN _).symm)

theorem WFOp.addFacts {o : WFOp} (hp : wfPinsB o.groups o.consts = true)
    (h : pinsSubB addConsts addDefs o.consts o.defs = true)
    (hA : EqnsOk addConsts addDefs addEqns) : AddFacts o.env :=
  (addFacts_pinEnv hA).mono (o.lift hp h)

theorem WFOp.bleFacts {o : WFOp} (hp : wfPinsB o.groups o.consts = true)
    (h : pinsSubB bleConsts bleDefs o.consts o.defs = true)
    (hL : EqnsOk bleConsts bleDefs bleEqns) : BleFacts o.env :=
  (bleFacts_pinEnv hL).mono (o.lift hp h)

theorem WFOp.subFacts {o : WFOp} (hp : wfPinsB o.groups o.consts = true)
    (h : pinsSubB subConsts subDefs o.consts o.defs = true)
    (hS : EqnsOk subConsts subDefs subEqnsOp) : NatFactsSub o.env :=
  (subFacts_pinEnv hS).mono (o.lift hp h)

theorem WFOp.beqFacts {o : WFOp} (hp : wfPinsB o.groups o.consts = true)
    (h : pinsSubB beqConsts beqDefs o.consts o.defs = true)
    (hQ : EqnsOk beqConsts beqDefs beqEqns) : BeqFacts o.env :=
  (beqFacts_pinEnv hQ).mono (o.lift hp h)

end Soulgem.SpecK.NatOps.Op
