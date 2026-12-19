module

public import Soulgem.SpecK.NatOps.WF.Land.Env
public import Soulgem.SpecK.NatOps.WF.Lor.Env
public import Soulgem.SpecK.NatOps.WF.Xor.Env
public import Soulgem.SpecK.NatOps.NumFams
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # `Nat.land`, `Nat.lor` and `Nat.xor`'s facts, each at its own closure -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem landFacts_of (hc : Closed landEnv) (hR : RowsOk landEnv landRows)
    (B : RowsOk landEnv fuelBitsHoles.allRows) (F : AddFacts landEnv)
    (G : BeqFacts landEnv) (D : DivFacts landEnv) (M : ModFacts landEnv) : LandFacts landEnv :=
  bitsOp_rows_sound hc F G D M (h := fuelBitsHoles) (op := ``Nat.land) (g := fuelBitsHoles.gAnd) (gf := and)
    (by decide +kernel) B hR

theorem lorFacts_of (hc : Closed lorEnv) (hR : RowsOk lorEnv lorRows)
    (B : RowsOk lorEnv fuelBitsHoles.allRows) (F : AddFacts lorEnv)
    (G : BeqFacts lorEnv) (D : DivFacts lorEnv) (M : ModFacts lorEnv) : LorFacts lorEnv :=
  bitsOp_rows_sound hc F G D M (h := fuelBitsHoles) (op := ``Nat.lor) (g := fuelBitsHoles.gOr) (gf := or)
    (by decide +kernel) B hR

theorem xorFacts_of (hc : Closed xorEnv) (hR : RowsOk xorEnv xorRows)
    (B : RowsOk xorEnv fuelBitsHoles.allRows) (F : AddFacts xorEnv)
    (G : BeqFacts xorEnv) (D : DivFacts xorEnv) (M : ModFacts xorEnv) : XorFacts xorEnv :=
  bitsOp_rows_sound hc F G D M (h := fuelBitsHoles) (op := ``Nat.xor) (g := fuelBitsHoles.gXor) (gf := bne)
    (by decide +kernel) B hR

end Soulgem.SpecK.NatOps.Op
