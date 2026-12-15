import Soulgem.SpecK.NatOps.WF.ShiftRight.Env
import Soulgem.SpecK.NatOps.NumFams
/-!
# `Nat.shiftRight`'s facts at its own closure

`shiftRightFacts_of`: `Nat.shiftRight`'s facts at `shiftRightEnv` (Spec_K's `Eq` group and
closure(`Nat.shiftRight`)'s pins), from its two rows held there (`shrFacts_of_eqns`) and the add and div facts there.
WF/ShiftRight/Run.lean proves the rows by replay; div's facts come from div's own environment (`WFOp.liftOp`).
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem shiftRightFacts_of (hc : Closed shiftRightEnv) (hR : RowsOk shiftRightEnv shiftRightRows)
    (F : AddFacts shiftRightEnv) (D : DivFacts shiftRightEnv) : ShrFacts shiftRightEnv := by
  simp only [shiftRightRows, shiftRightOp, shiftRows, shiftEqns, List.map, List.drop, RowsOk,
    List.forall_mem_cons, RowOk, (by decide : Γ2.reverse = Γ2)] at hR
  exact shrFacts_of_eqns hc F D (by decide +kernel) hR.1 hR.2.1

end Soulgem.SpecK.NatOps.Op
