import Lean.CoreM
import Lean.Util.CollectAxioms
import Soulgem.SpecK.NatOps.WF.Div.Run
import Soulgem.SpecK.NatOps.WF.Mod.Run
import Soulgem.SpecK.NatOps.WF.ShiftRight.Run
import Soulgem.SpecK.NatOps.WF.Gcd.Run
import Soulgem.SpecK.NatOps.WF.Land.Run
import Soulgem.SpecK.NatOps.WF.Lor.Run
import Soulgem.SpecK.NatOps.WF.Xor.Run
import Soulgem.SpecK.NatOps.Exhibits3c
/-! # The well-founded operations' steps and exhibits: their axioms

Each root must exist and depend on no axiom outside `propext`, `Classical.choice` and `Quot.sound`; otherwise this
module is an error and `lake build Checks` fails (as `Checks/Roots.lean`). The roots: each operation's step at its
pins (`<op>_step`) and the exhibits X7-X10 with their twins. It imports no bridge link. The links
(`Bridge.<Op>Link`, `<op>_core_bridge`) reach the steps in KNTable's cells `n3_div` to `n3_gcd`:
`Checks/NatOpsRoots.lean`.
-/
open Lean

def natOpsWFRoots : List Name :=
  ([`div, `mod, `shiftRight, `gcd, `land, `lor, `xor].flatMap fun p =>
    [`Soulgem.SpecK.NatOps.Op ++ p.appendAfter "_step"]) ++
  [``Soulgem.SpecK.NatOps.x7_div_defeq, ``Soulgem.SpecK.NatOps.x7_mod_defeq,
   ``Soulgem.SpecK.NatOps.x7_div_zero_defeq, ``Soulgem.SpecK.NatOps.x7_mod_zero_defeq,
   ``Soulgem.SpecK.NatOps.x8_shr_defeq, ``Soulgem.SpecK.NatOps.x9_land_defeq, ``Soulgem.SpecK.NatOps.x9_lor_defeq,
   ``Soulgem.SpecK.NatOps.x9_xor_defeq, ``Soulgem.SpecK.NatOps.x10_gcd_defeq,
   ``Soulgem.SpecK.NatOps.x7_twin_ne, ``Soulgem.SpecK.NatOps.x7_mod_twin_ne,
   ``Soulgem.SpecK.NatOps.x7_div_zero_twin_ne, ``Soulgem.SpecK.NatOps.x7_mod_zero_twin_ne,
   ``Soulgem.SpecK.NatOps.x8_shr_twin_ne, ``Soulgem.SpecK.NatOps.x9_twin_ne, ``Soulgem.SpecK.NatOps.x9_lor_twin_ne,
   ``Soulgem.SpecK.NatOps.x9_xor_twin_ne, ``Soulgem.SpecK.NatOps.x10_twin_ne]

def natOpsAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

#eval show CoreM Unit from do
  for r in natOpsWFRoots do
    unless (← getEnv).contains r do throwError "root {r} is not in the environment"
    let axs ← collectAxioms r
    IO.println s!"{r}: {axs.toList}"
    for a in axs do
      unless natOpsAllowed.contains a do throwError "root {r} depends on axiom {a}"
  IO.println s!"{natOpsWFRoots.length} natops WF roots, axioms within {natOpsAllowed}"
