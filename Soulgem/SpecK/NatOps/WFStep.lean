import Soulgem.SpecK.NatOps.WFEnv
import Soulgem.SpecK.NatOps.WFClosed
import Soulgem.SpecK.NatOps.OpAdd
import Soulgem.SpecK.NatOps.OpBle
import Soulgem.SpecK.NatOps.OpSub
import Soulgem.SpecK.NatOps.OpBeq
import Soulgem.SpecK.NatOps.Step
/-!
# The well-founded tier's native step, generic in the operation

`WFOp.step`: an operation's facts at its own environment `o.env` give its native step, at literal images, in every
environment that holds `o`'s core groups and `o`'s pins and a `Nat` block. The structural operations' facts reach
`o.env` when their pins are among `o`'s (`WFOp.addFacts`, `bleFacts`, `subFacts`, `beqFacts`). Each operation's facts lemma
(`Op*.lean`) and its generated `WF/Op/Run.lean` use these, so no operation repeats them.
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem WFOp.step {o : WFOp} {c : Name} {f : Nat → Nat → Nat} {env : VEnv} {U : Nat} {Γ : List VExpr}
    (H : BinFacts o.env c f) (hG : Core.coreEnvOf o.groups ≤ env) (hB : PinCore o.consts o.defs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (app2 c (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)) (Soulgem.Spec.natB (f a b)) natTy :=
  have H := H.mono (wfEnv_le hG hB)
  (NatFacts.app2 H.ty (natB_unary hN a) (natB_unary hN b)).trans ((H.eqn a b).trans (natB_unary hN _).symm)

theorem WFOp.addFacts {o : WFOp} (hp : wfPinsB o.groups o.consts = true)
    (h : pinsSubB addConsts addDefs o.consts o.defs = true)
    (hA : ∀ i, i < 2 → eqnOk addConsts addDefs addEqns i = true) : AddFacts o.env :=
  (addFacts_pinEnv hA).mono (o.lift hp h)

theorem WFOp.bleFacts {o : WFOp} (hp : wfPinsB o.groups o.consts = true)
    (h : pinsSubB bleConsts bleDefs o.consts o.defs = true)
    (hL : ∀ i, i < 3 → eqnOk bleConsts bleDefs bleEqns i = true) : BleFacts o.env :=
  (bleFacts_pinEnv hL).mono (o.lift hp h)

theorem WFOp.subFacts {o : WFOp} (hp : wfPinsB o.groups o.consts = true)
    (h : pinsSubB subConsts subDefs o.consts o.defs = true)
    (hS : ∀ i, i < 4 → eqnOk subConsts subDefs subEqnsOp i = true) : NatFactsSub o.env :=
  (subFacts_pinEnv hS).mono (o.lift hp h)

theorem WFOp.beqFacts {o : WFOp} (hp : wfPinsB o.groups o.consts = true)
    (h : pinsSubB beqConsts beqDefs o.consts o.defs = true)
    (hQ : ∀ i, i < 4 → eqnOk beqConsts beqDefs beqEqns i = true) : BeqFacts o.env :=
  (beqFacts_pinEnv hQ).mono (o.lift hp h)

end Soulgem.SpecK.NatOps.Op
