module

public import Soulgem.Rules.Connect.Walks
public import Soulgem.Rules.Connect.FlagRun

/-! The names that the block of the rules declares are those of the record. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

section
variable {Y : Judgements Φ} (H : Delivered Y D c r S F Ms Gs)
include H

theorem ctor_names : (blockOf Φ r S F).own.flatMap (·.ctors.map (·.name)) = r.ctors.map (·.name) := by
  rw [H.grouped, List.map_flatMap, List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.ext_getElem? fun s => ?_
  simp only [blockOf, ownFams, List.getElem?_map, List.getElem?_mapIdx]
  cases h : r.types[s]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some, famOf, DSkel.ctorsAt, DSkel.typeAt, DSkel.record, h, List.getD_eq_getElem?_getD, Option.getD_some]
    congr 1
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
    rfl

theorem nested_length : (blockOf Φ r S F).nested.length = r.nnested := by
  have := H.facts.nested
  simp only [blockOf, nestedFams, List.length_map, List.length_drop, List.length_zipIdx]; omega

theorem block_names : (LeanRules.Decl.consts (.induct (blockOf Φ r S F))).map (·.name) = r.names :=
  Port.block_names (own_names H) (ctor_names H) (nested_length H)

end

end Soulgem.Conn
