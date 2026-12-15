import Lean.CoreM
import Lean.Util.CollectAxioms
import Soulgem.SpecK.KNTable
/-! # KNTable's N3 cells for the well-founded operations: their axioms

Each root must exist and depend on no axiom outside `propext`, `Classical.choice` and `Quot.sound`; otherwise this
module is an error and `lake build Checks` fails (as `Checks/Roots.lean`). The rows under each cell are proved by replay (`WF/<Op>/Run.lean`); the steps, ties
and exhibits are `Checks/NatOpsWFRoots.lean`.
-/
open Lean

def natOpsRoots : List Name :=
  [``Soulgem.SpecK.KNTable.n3_div, ``Soulgem.SpecK.KNTable.n3_mod, ``Soulgem.SpecK.KNTable.n3_shr,
   ``Soulgem.SpecK.KNTable.n3_land, ``Soulgem.SpecK.KNTable.n3_lor, ``Soulgem.SpecK.KNTable.n3_xor,
   ``Soulgem.SpecK.KNTable.n3_gcd]

def natOpsAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

#eval show CoreM Unit from do
  for r in natOpsRoots do
    unless (← getEnv).contains r do throwError "root {r} is not in the environment"
    let axs ← collectAxioms r
    IO.println s!"{r}: {axs.toList}"
    for a in axs do
      unless natOpsAllowed.contains a do throwError "root {r} depends on axiom {a}"
  IO.println s!"{natOpsRoots.length} natops roots, axioms within {natOpsAllowed}"
