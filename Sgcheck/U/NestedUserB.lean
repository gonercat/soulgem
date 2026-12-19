module

public import Sgcheck.U.Block
public import Sgcheck.U.NestedExtra
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.Name
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The sweep's check of the user view's constructors -/

namespace Sgcheck.U
open Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Glued

def userOkB (tr : Translated) (b : SBlock) (nu : Nat) (cx : Cx) (st : St) : Bool :=
  let p := withConsts cx st (nTypeConsts b nu)
  userFactsB tr b nu (uOracle p.1 p.2 b.uvars)

end Sgcheck.U
