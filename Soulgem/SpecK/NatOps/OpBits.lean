import Soulgem.SpecK.NatOps.WF.Land.Env
import Soulgem.SpecK.NatOps.WF.Lor.Env
import Soulgem.SpecK.NatOps.WF.Xor.Env
import Soulgem.SpecK.NatOps.NumFams
/-!
# `Nat.land`, `Nat.lor` and `Nat.xor`'s facts, each at its own closure

Each operation's facts at its environment (Spec_K's `Eq` group and closure(op)'s pins), from its own rows (held
at its environment), the shared fix and body rows (held at closure(`Nat.bitwise`), WF/Bits/Run.lean, and lifted) and the add, beq, div and mod facts there. WF/Land/Run.lean (and Lor, Xor) prove the rows by
replay; div's and mod's facts and the shared rows come from smaller environments (`WFOp.liftOp`). The three share
this file because they share `bitsOp_rows_sound`; each is stated at its own `Env`.
-/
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
