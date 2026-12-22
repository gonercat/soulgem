import Lean.CoreM
import Checks.Roots
import Soulgem.SpecK.KNTable
import Soulgem.SpecK.NatOps.WF.Div.Run
import Soulgem.SpecK.NatOps.WF.Mod.Run
import Soulgem.SpecK.NatOps.WF.ShiftRight.Run
import Soulgem.SpecK.NatOps.WF.Gcd.Run
import Soulgem.SpecK.NatOps.WF.Land.Run
import Soulgem.SpecK.NatOps.WF.Lor.Run
import Soulgem.SpecK.NatOps.WF.Xor.Run
import Soulgem.SpecK.NatOps.Exhibits3c
import Reach.Top
import Reach.Tab
import Sgcheck.U.SweepC3
import Sgcheck.U.SweepClaim
import Sgcheck.U.SweepRunLog
import Sgcheck.U.ArenaRunSound
import Policy.Excl
import Checks.ReleaseCond
import Checks.V436
/-! # The release roots: every theorem a claim cites, and their axioms -/
open Lean

def releaseRoots : List Name :=
  [``Soulgem.SpecK.KNTable.n3_div, ``Soulgem.SpecK.KNTable.n3_mod, ``Soulgem.SpecK.KNTable.n3_shr,
   ``Soulgem.SpecK.KNTable.n3_land, ``Soulgem.SpecK.KNTable.n3_lor, ``Soulgem.SpecK.KNTable.n3_xor,
   ``Soulgem.SpecK.KNTable.n3_gcd] ++
  ([`div, `mod, `shiftRight, `gcd, `land, `lor, `xor].map fun p =>
    `Soulgem.SpecK.NatOps.Op ++ p.appendAfter "_step") ++
  [``Soulgem.SpecK.NatOps.x7_div_defeq, ``Soulgem.SpecK.NatOps.x7_mod_defeq,
   ``Soulgem.SpecK.NatOps.x7_div_zero_defeq, ``Soulgem.SpecK.NatOps.x7_mod_zero_defeq,
   ``Soulgem.SpecK.NatOps.x8_shr_defeq, ``Soulgem.SpecK.NatOps.x9_land_defeq, ``Soulgem.SpecK.NatOps.x9_lor_defeq,
   ``Soulgem.SpecK.NatOps.x9_xor_defeq, ``Soulgem.SpecK.NatOps.x10_gcd_defeq,
   ``Soulgem.SpecK.NatOps.x7_twin_ne, ``Soulgem.SpecK.NatOps.x7_mod_twin_ne,
   ``Soulgem.SpecK.NatOps.x7_div_zero_twin_ne, ``Soulgem.SpecK.NatOps.x7_mod_zero_twin_ne,
   ``Soulgem.SpecK.NatOps.x8_shr_twin_ne, ``Soulgem.SpecK.NatOps.x9_twin_ne, ``Soulgem.SpecK.NatOps.x9_lor_twin_ne,
   ``Soulgem.SpecK.NatOps.x9_xor_twin_ne, ``Soulgem.SpecK.NatOps.x10_twin_ne] ++
  [``Soulgem.SpecK.Transfer.trK_transfer, ``Soulgem.SpecK.Transfer.defImage_transfer,
   ``Soulgem.SpecK.Transfer.whnfS_agree, ``Soulgem.SpecK.Transfer.buildK_agree,
   ``Soulgem.SpecK.Transfer.trF_trK_eq, ``Soulgem.SpecK.Transfer.Step.le, ``Soulgem.SpecK.Transfer.Step.shape,
   ``Soulgem.SpecK.Transfer.Steps.inv, ``Soulgem.SpecK.Transfer.Step.same, ``Soulgem.SpecK.Transfer.Rel.stepB,
   ``Soulgem.SpecK.Transfer.nestedE_agree, ``Soulgem.SpecK.Transfer.chain_rel, ``Soulgem.SpecK.Transfer.CG.step,
   ``Soulgem.SpecK.Transfer.runB_sound, ``Soulgem.SpecK.Transfer.linkB_sound, ``Soulgem.SpecK.Transfer.chain_agree,
   ``Soulgem.SpecK.Transfer.closureGoodB_sound, ``Soulgem.SpecK.Transfer.hbase_coreEnv,
   ``Soulgem.SpecK.Transfer.item_image_at_prefix, ``Soulgem.SpecK.Transfer.linkT_sound,
   ``Soulgem.SpecK.Transfer.acceptsK_of_steps, ``Soulgem.SpecK.Transfer.acceptsK_of_windows] ++
  [``Sgcheck.U.Sweep.usweep_consistent, ``Sgcheck.U.Sweep.usweep_acceptsK, ``Sgcheck.U.Sweep.usweep_sound_final,
   ``Sgcheck.U.Sweep.usweep_outcome_consistent, ``Sgcheck.U.Sweep.usweep_consistent_any,
   ``Sgcheck.U.Sweep.usweep_acceptsK_any, ``Sgcheck.U.Sweep.usweep_sound_final_any,
   ``Sgcheck.U.Sweep.usweep_outcome_consistent_any,
   ``Sgcheck.U.Sweep.runLog_eq_claimLog, ``Sgcheck.U.Walk.owed, ``Sgcheck.U.Walk.piInjK_of_walk,
   ``Sgcheck.U.Sweep.arena_outcome_consistentA, ``Sgcheck.U.Sweep.arena_sound] ++
  [``Soulgem.Policy.exclTable_exclP, ``Soulgem.Policy.pinned_of_litP, ``Soulgem.Policy.inPolicy_of_inPolicyB,
   ``Soulgem.Policy.keyedNames_pinned, ``Soulgem.Policy.pinExclP, ``Soulgem.Policy.PinExclP.nonvacuous]

#eval show CoreM Unit from do
  let mods := (← getEnv).header.moduleNames.toList.filter fun m => ![`Init, `Std, `Lean, `Lake].contains m.getRoot
  let bad ← Soulgem.ReleaseCond.audit "RELEASE" mods [] (roots ++ releaseRoots)
  unless bad == 0 do
    throwError "RELEASE: axioms outside {Soulgem.ReleaseCond.stdAxioms}"
