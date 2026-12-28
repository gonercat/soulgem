module

public import Soulgem.Rules.LeanRules
public import Soulgem.Checker.Blocks.FlatNest

/-! The names that the declarations of an environment add are those of the lines of the file. -/

@[expose] public section

set_option autoImplicit false

namespace Port

open Lean (Name)
open LeanRules
open Soulgem (RawBlock RawDecl Table recNames)

theorem rec_names {B : Block} {n : Nat} (hn : B.nested.length = n) : B.recConsts.map (·.name) = recNames B.names n := by
  have e : B.recConsts.map (·.name) = (List.range B.fams.length).map B.recName := by
    refine List.ext_getElem (by simp [Block.recConsts]) fun i h1 h2 => ?_
    simp [Block.recConsts]
  have own : ∀ i < B.own.length, B.recName i = (B.names.getD i .anonymous).str "rec" := fun i hi => by
    simp [Block.recName, Block.names, hi]
  rw [e, recNames, show B.fams.length = B.own.length + n by simp [Block.fams, hn], List.range_add, List.map_append]
  congr 1
  · refine List.ext_getElem (by simp [Block.names]) fun i h1 h2 => ?_
    have hi : i < B.own.length := by simpa using h1
    simp [own i hi, Block.names, hi]
  · rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp [Block.recName, Block.names, List.headD_eq_head?_getD, Function.comp]

/-- **The names of a block** are those of its record. -/
theorem block_names {b : RawBlock} {B : Block} (h1 : B.names = b.types.map (·.name)) (h2 : B.own.flatMap (·.ctors.map (·.name)) = b.ctors.map (·.name))
    (h3 : B.nested.length = b.nnested) : (Decl.consts (.induct B)).map (·.name) = b.names := by
  have e1 : B.typeConsts.map (·.name) = B.names := by simp [Block.typeConsts, Block.names, Function.comp_def]
  have e2 : B.ctorConsts.map (·.name) = B.own.flatMap (·.ctors.map (·.name)) := by
    simp [Block.ctorConsts, List.map_flatMap, Function.comp_def]
  rw [Decl.consts, List.map_append, List.map_append, e1, e2, rec_names h3, h1, h2]; rfl

end Port
