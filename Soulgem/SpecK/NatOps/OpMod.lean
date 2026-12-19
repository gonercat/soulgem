module

public import Soulgem.SpecK.NatOps.WF.Mod.Env
public import Soulgem.SpecK.NatOps.NumEntry
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem modFacts_of (hc : Closed modEnv) (hR : RowsOk modEnv modRows) (F : AddFacts modEnv)
    (G : BleFacts modEnv) (S : NatFactsSub modEnv) : ModFacts modEnv := by
  simp only [modRows, modOp, RowsOk.append] at hR
  exact modFacts_of_rows hc F.toBase G S (h := fuelDivModHoles) (constIs_sound (by decide +kernel) rfl)
    (constIs_sound (by decide +kernel) rfl) (constIs_sound (by decide +kernel) rfl) hR.1.1 hR.1.2 hR.2

end Soulgem.SpecK.NatOps.Op
