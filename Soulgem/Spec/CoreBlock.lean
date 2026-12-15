import Soulgem.Spec.WF
/-! # `Nonempty` as a certified block

Core's `Nonempty` (soulgem's `Core.coreEnv`, CoreDecls.lean) written as the block a declaration step would record.
`Admits.coreRecord` records it, so that a block can nest through `Nonempty` as the kernel allows. Its constants and
iota rule are `Core.coreEnv`'s (`Core.nonemptyIn_coreEnv`, Model/CoreNonempty.lean). -/

namespace Soulgem.Core
open Lean4Lean Spec

/-- `Nonempty.{u} (α : Sort u) : Prop` with `intro : α → Nonempty α`. -/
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

/-- The environment holds `Nonempty`'s block as its declaration would add it. -/
def NonemptyIn (env : VEnv) : Prop := ∃ e, nonemptyBlock.add VEnv.empty = some e ∧ e ≤ env

end Soulgem.Core
