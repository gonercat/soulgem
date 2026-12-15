import Sgcheck.U.Block
import Sgcheck.U.NestedExtra

/-! # The sweep's check of the user view's constructors

The oracle is U's at the state with the user types declared (`withConsts`), as `checkWFU` asks a block's constructors. -/

namespace Sgcheck.U
open Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Glued

/-- The user view's constructor facts, asked of U at the user types' declarations. -/
def userOkB (tr : Translated) (b : SBlock) (nu : Nat) (cx : Cx) (st : St) : Bool :=
  let p := withConsts cx st (nTypeConsts b nu)
  userFactsB tr b nu (uOracle p.1 p.2 b.uvars)

end Sgcheck.U
