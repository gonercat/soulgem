import Soulgem.SpecK.NatOps.WF.Div.Env
import Soulgem.SpecK.NatOps.NumEntry
/-!
# natops-wf: `Nat.div`'s facts at its own closure

`divFacts_of`: `Nat.div`'s facts at `divEnv` (Spec_K's `Eq` group and closure(`Nat.div`)'s pins), from the rows
`divRows` proved there (`divFacts_of_rows`) and the structural add, ble and sub facts. WF/Div/Run.lean (generated)
discharges it and gives `div_step` through `WFOp.step`. Nothing here reads `Nat.mul`, `Nat.mod` or `fuelCoreEnv`.
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem divFacts_of (hc : Closed divEnv) (hR : RowsOk divEnv divRows) (F : AddFacts divEnv)
    (G : BleFacts divEnv) (S : NatFactsSub divEnv) : DivFacts divEnv := by
  simp only [divRows, divOp, WFOp.rows, RowsOk.append] at hR
  exact divFacts_of_rows hc F G S (h := fuelDivModHoles) (constIs_sound (by decide +kernel) rfl)
    (constIs_sound (by decide +kernel) rfl) (constIs_sound (by decide +kernel) rfl) hR.1 hR.2

end Soulgem.SpecK.NatOps.Op
