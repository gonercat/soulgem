/- GENERATED (soulgem natops-wf) for Nat.shiftRight; do not edit. -/
module

public import Soulgem.SpecK.NatOps.Bridge.LinkWF
public import Soulgem.SpecK.NatOps.WF.ShiftRight.ZData
public import Soulgem.SpecK.NatOps.Bridge.ShiftRightLinkD
public import Soulgem.SpecK.NatOps.ShiftRightPinData
public import Soulgem.SpecK.NatOps.OpCommon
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
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level

@[expose] public section

namespace Soulgem.SpecK.NatOps.Bridge.ShiftRight.O1
open Lean Lean4Lean Soulgem.Spec Soulgem.SpecK Soulgem.CheckerReach
open Soulgem.SpecK.NatOps.ZShiftRight (zConsts zDefs)
open Soulgem.SpecK.Transfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## closure(Nat.shiftRight): what its link's proof (`ShiftRightLink`) does not read. The core entries' `AdmitsK` premises; the
theorem model; controls on the link's checks. -/

/-- The core entries (Eq, GenItem's order) and, at each, `AdmitsK.core`'s Bool premises with the state the
bridge's own run reaches before it (`WF.coreRunAt`). -/
noncomputable def zCore := WF.coreRunAt (zConsts.map Prod.fst) zE
theorem zCore_names : zCore.map (·.1) = [some ``Eq] := by decide +kernel
theorem zCore_logK : zCore.all (·.2.1) = true := by decide +kernel
theorem zCore_recPin : zCore.all (·.2.2.1) = true := by decide +kernel
theorem zCore_matches : zCore.all (·.2.2.2) = true := by decide +kernel

/-- The closure holds no string literal. -/
theorem zE_noStr : (zE.all fun j => (Transfer.termsOf j).all fun e => !Transfer.strLitIn e) = true := by
  decide +kernel

/-- The theorem model: a theorem of the closure is its constant only. No equation of `zDefs` or of the tier's pins
is a theorem's unfolding, and the tier's pins hold 5 theorems' constants, the theorems whose equations the
re-pin dropped (the control: the two checks above read names that occur). -/
noncomputable def zThms : List Name := zE.filterMap fun j => match j.decl with | .thmDecl v => some v.name | _ => none
theorem zDefs_noThm : (zDefs.all fun p => !zThms.contains p.1) = true := by decide +kernel
theorem shiftRightDefs_noThm : (Soulgem.SpecK.NatOps.shiftRightDefs.all fun p => !zThms.contains p.1) = true := by decide +kernel
theorem shiftRight_pinThms : ((Soulgem.SpecK.NatOps.shiftRightConsts.map Prod.fst).filter zThms.contains).length =
    5 := by decide +kernel

/-- Controls: the tie reads the closure's pins (with each pin's own entry removed from them, some pin is not found);
`fineB` refuses the pins with one constant dropped; GenItem's own order satisfies the order premise on a prefix and
the reversed prefix does not; `ownDeclB` refuses the log with its kernel recursors dropped; `natB` refuses the closure
names without `Nat` exactly when some entry holds a Nat literal. -/
theorem shiftRight_pins_plant_c : Soulgem.SpecK.NatOps.shiftRightConsts.all (fun p =>
    ((zConsts.filter fun q => q.1 != p.1).lookup p.1).any (Soulgem.SpecK.NatOps.Op.constEqB p.2)) = false := by
  decide +kernel
theorem shiftRight_pins_plant_d : Soulgem.SpecK.NatOps.shiftRightDefs.all (fun p =>
    (zDefs.filter fun q => q.1 != p.1).any (fun q => Soulgem.SpecK.NatOps.Op.defEqB q.2 p.2)) = false := by
  decide +kernel
theorem zFine_plant : Transfer.fineB zE zConsts.tail zDefs zRcs = false := by decide +kernel
theorem zLink_plant : linkT Core.coreEnv zE.tail zConsts zDefs zRcs = false := by decide +kernel
/-- The order controls on a prefix: the full closure's `ordB` exhausts the kernel's memory. -/
theorem zE_ordOK : Transfer.OrdOK (zConsts.map Prod.fst) (zE.take 36) (zE.take 36) :=
  Transfer.ordOK_of (fun _ h => h) (by decide +kernel)
theorem zE_rev_ord : Transfer.ordB (zConsts.map Prod.fst) [] (zE.take 36).reverse = false := by decide +kernel
theorem zOwn_plant : Transfer.ownDeclB (zE.map fun j => { j with recs := [] }) = false := by decide +kernel
theorem zNat_plant : Transfer.natB ((zConsts.map Prod.fst).filter (· != ``Nat)) zE =
    !(zE.any fun j => (Transfer.termsOf j).any Transfer.natLitIn) := by decide +kernel
end Soulgem.SpecK.NatOps.Bridge.ShiftRight.O1
