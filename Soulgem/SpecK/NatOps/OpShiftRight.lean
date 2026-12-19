module

public import Soulgem.SpecK.NatOps.WF.ShiftRight.Env
public import Soulgem.SpecK.NatOps.NumFams
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem shiftRightFacts_of (hc : Closed shiftRightEnv) (hR : RowsOk shiftRightEnv shiftRightRows)
    (F : AddFacts shiftRightEnv) (D : DivFacts shiftRightEnv) : ShrFacts shiftRightEnv := by
  simp only [shiftRightRows, shiftRightOp, shiftRows, shiftEqns, List.map, List.drop, RowsOk,
    List.forall_mem_cons, RowOk, (by decide : Γ2.reverse = Γ2)] at hR
  exact shrFacts_of_eqns hc F.toBase D (by decide +kernel) hR.1 hR.2.1

end Soulgem.SpecK.NatOps.Op
