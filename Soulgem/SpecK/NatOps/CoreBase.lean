module

public import Soulgem.SpecK.Sound
public import Soulgem.CoreModel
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

/-! # The core groups sit below every environment K's statements admit -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

theorem coreEnvOf_le_admitted {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK Core.coreEnv E env rec) (G : List Core.CoreGroup) : Core.coreEnvOf G ≤ env :=
  (Core.coreEnvOf_le G).trans H.le_base

end Soulgem.SpecK.NatOps
