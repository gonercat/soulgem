/- GENERATED (soulgem natops-wf) for Nat.land; do not edit. -/
module

public import Reach.LinkTN
public import Soulgem.SpecK.NatOps.Bridge.ILOrd
public import Soulgem.SpecK.NatOps.WF.Land.ZData
public import Soulgem.SpecK.NatOps.Bridge.LandLinkD
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude

@[expose] public section

namespace Soulgem.SpecK.NatOps.Bridge.Land.O1
open Lean Lean4Lean Soulgem.Spec Soulgem.SpecK Soulgem.CheckerReach
open Soulgem.SpecK.NatOps.ZLand (zConsts zDefs)
set_option maxRecDepth 100000

/-- `fineB`'s entry conjunct in slices of 17 entries (`all_of_take_drop`), 315 entries. -/
theorem zFine_s0 : (zE.take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s1 : ((zE.drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s2 : (((zE.drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s3 : ((((zE.drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s4 : (((((zE.drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s5 : ((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s6 : (((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s7 : ((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s8 : (((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s9 : ((((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s10 : (((((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s11 : ((((((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s12 : (((((((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s13 : ((((((((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s14 : (((((((((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s15 : ((((((((((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s16 : (((((((((((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s17 : ((((((((((((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).take 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_s18 : ((((((((((((((((((zE.drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).drop 17).all (Transfer.fineJ zE zConsts zDefs zRcs) = true := by decide +kernel
theorem zFine_names : (zConsts.map Prod.fst).all (fun c => zE.any (fun j => (Transfer.ownN j).contains c) &&
    !Transfer.neNames.contains c) = true := by decide +kernel
theorem zFine_ok : Transfer.fineB zE zConsts zDefs zRcs = true := by
  rw [Transfer.fineB, Transfer.all_of_take_drop 17 zFine_s0 (Transfer.all_of_take_drop 17 zFine_s1 (Transfer.all_of_take_drop 17 zFine_s2 (Transfer.all_of_take_drop 17 zFine_s3 (Transfer.all_of_take_drop 17 zFine_s4 (Transfer.all_of_take_drop 17 zFine_s5 (Transfer.all_of_take_drop 17 zFine_s6 (Transfer.all_of_take_drop 17 zFine_s7 (Transfer.all_of_take_drop 17 zFine_s8 (Transfer.all_of_take_drop 17 zFine_s9 (Transfer.all_of_take_drop 17 zFine_s10 (Transfer.all_of_take_drop 17 zFine_s11 (Transfer.all_of_take_drop 17 zFine_s12 (Transfer.all_of_take_drop 17 zFine_s13 (Transfer.all_of_take_drop 17 zFine_s14 (Transfer.all_of_take_drop 17 zFine_s15 (Transfer.all_of_take_drop 17 zFine_s16 (Transfer.all_of_take_drop 17 zFine_s17 (zFine_s18)))))))))))))))))), zFine_names]; rfl
end Soulgem.SpecK.NatOps.Bridge.Land.O1
