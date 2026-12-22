module

public import Sgcheck.U.WalkPlain
public import Sgcheck.U.WalkNested
public import Sgcheck.U.WalkPiInj
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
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
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level

@[expose] public section

/-! # The block steps of the walk: `Owed`, proved -/

namespace Sgcheck.U.Walk
open Lean Lean4Lean Soulgem Soulgem.Spec

theorem plainStepOwed : PlainStepOwed km := fun hA hI hP hR hT =>
  plainStep_proved hA hI hP hT (plainRefusedB_sound hR)

theorem plainStageOwed : PlainStageOwed km := fun hA hI hP hR h1 h2 hp hT =>
  plainStage_proved hA hI hP h1 h2 hp hT (plainRefusedB_sound hR)

theorem nestedStepOwed : NestedStepOwed km := nestedStep_proved

theorem nestedStageOwed : NestedStageOwed km := nestedStage_proved

theorem owed : Owed km := ⟨plainStepOwed, plainStageOwed, nestedStepOwed, nestedStageOwed⟩

#print axioms owed

end Sgcheck.U.Walk
