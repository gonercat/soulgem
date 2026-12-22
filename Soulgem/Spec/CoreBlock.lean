module

public import Soulgem.Spec.WF
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude

@[expose] public section

/-! # `Nonempty` as a certified block -/

namespace Soulgem.Core
open Lean4Lean Spec

def nonemptyBlock : SBlock :=
  { uvars := 1,
    params := [.sort (.param 0)],
    level := .zero,
    types := [{ name := `Nonempty,
                type := .forallE (.sort (.param 0)) (.sort .zero),
                indices := [],
                ctors := [{ name := `Nonempty.intro,
                            type := .forallE (.sort (.param 0)) (.forallE (.bvar 0)
                              (.app (.const `Nonempty [.param 0]) (.bvar 1))),
                            fields := [{ ty := .bvar 0, sort := .param 0, cert := .plain (.bvar 0) }],
                            idx := [] }] }] }

def NonemptyIn (kp : KProfile) (env : VEnv) : Prop := ∃ e, nonemptyBlock.add kp VEnv.empty = some e ∧ e ≤ env

end Soulgem.Core
