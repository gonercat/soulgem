module

public import Soulgem.SpecK.NatOps.WF.Div.Env
public import Soulgem.SpecK.NatOps.NumEntry
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem divFacts_of (hc : Closed divEnv) (hR : RowsOk divEnv divRows) (F : AddFacts divEnv)
    (G : BleFacts divEnv) (S : NatFactsSub divEnv) : DivFacts divEnv := by
  simp only [divRows, divOp, RowsOk.append] at hR
  exact divFacts_of_rows hc F.toBase G S (h := fuelDivModHoles) (constIs_sound (by decide +kernel) rfl)
    (constIs_sound (by decide +kernel) rfl) (constIs_sound (by decide +kernel) rfl) hR.1 hR.2

end Soulgem.SpecK.NatOps.Op
