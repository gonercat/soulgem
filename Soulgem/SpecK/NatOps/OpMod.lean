import Soulgem.SpecK.NatOps.WF.Mod.Env
import Soulgem.SpecK.NatOps.NumEntry
/-!
# natops-wf: `Nat.mod`'s facts at its own closure

`modFacts_of`: `Nat.mod`'s facts at `modEnv` (Spec_K's `Eq` group and closure(`Nat.mod`)'s pins), from the rows
`modRows` proved there (`modFacts_of_rows`: the `Nat.modCore` template, its entry equations and `Nat.mod`'s own) and
the structural add, ble and sub facts. WF/Mod/Run.lean (generated) discharges it and gives `mod_step` through
`WFOp.step`. Nothing here reads `Nat.mul`, `Nat.div` or `fuelCoreEnv`.
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem modFacts_of (hc : Closed modEnv) (hR : RowsOk modEnv modRows) (F : AddFacts modEnv)
    (G : BleFacts modEnv) (S : NatFactsSub modEnv) : ModFacts modEnv := by
  simp only [modRows, modOp, WFOp.rows, RowsOk.append] at hR
  exact modFacts_of_rows hc F G S (h := fuelDivModHoles) (constIs_sound (by decide +kernel) rfl)
    (constIs_sound (by decide +kernel) rfl) (constIs_sound (by decide +kernel) rfl) hR.1.1 hR.1.2 hR.2

end Soulgem.SpecK.NatOps.Op
