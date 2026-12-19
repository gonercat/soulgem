/- GENERATED (soulgem natops-wf) for Nat.div; do not edit. -/
module

public import Soulgem.SpecK.NatOps.Bridge.LinkWF
public import Soulgem.SpecK.NatOps.WF.Div.ZData
public import Soulgem.SpecK.NatOps.Bridge.DivLinkD
public import Soulgem.SpecK.NatOps.DivPinData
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

namespace Soulgem.SpecK.NatOps.Bridge.Div.O1
open Lean Lean4Lean Soulgem.Spec Soulgem.SpecK Soulgem.CheckerReach
open Soulgem.SpecK.NatOps.ZDiv (zConsts zDefs)
open Soulgem.SpecK.Transfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## closure(Nat.div): what its link's proof (`DivLink`) does not read. The core entries' `AdmitsK` premises; the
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
theorem divDefs_noThm : (Soulgem.SpecK.NatOps.divDefs.all fun p => !zThms.contains p.1) = true := by decide +kernel
theorem div_pinThms : ((Soulgem.SpecK.NatOps.divConsts.map Prod.fst).filter zThms.contains).length =
    5 := by decide +kernel

/-- Controls: the tie reads the closure's pins (with each pin's own entry removed from them, some pin is not found);
`fineB` refuses the pins with one constant dropped; GenItem's own order satisfies the order premise on a prefix and
the reversed prefix does not; `ownDeclB` refuses the log with its kernel recursors dropped; `natB` refuses the closure
names without `Nat` exactly when some entry holds a Nat literal. -/
theorem div_pins_plant_c : Soulgem.SpecK.NatOps.divConsts.all (fun p =>
    ((zConsts.filter fun q => q.1 != p.1).lookup p.1).any (Soulgem.SpecK.NatOps.Op.constEqB p.2)) = false := by
  decide +kernel
theorem div_pins_plant_d : Soulgem.SpecK.NatOps.divDefs.all (fun p =>
    (zDefs.filter fun q => q.1 != p.1).any (fun q => Soulgem.SpecK.NatOps.Op.defEqB q.2 p.2)) = false := by
  decide +kernel
theorem zFine_plant : Transfer.fineB zE zConsts.tail zDefs zRcs = false := by decide +kernel
theorem zLink_plant : linkT Core.coreEnv zE.tail zConsts zDefs zRcs = false := by decide +kernel
/-- The order controls on a prefix: the full closure's `ordB` is too large for the kernel to
  evaluate. -/
theorem zE_ordOK : Transfer.OrdOK (zConsts.map Prod.fst) (zE.take 36) (zE.take 36) :=
  Transfer.ordOK_of (fun _ h => h) (by decide +kernel)
theorem zE_rev_ord : Transfer.ordB (zConsts.map Prod.fst) [] (zE.take 36).reverse = false := by decide +kernel
theorem zOwn_plant : Transfer.ownDeclB (zE.map fun j => { j with recs := [] }) = false := by decide +kernel
theorem zNat_plant : Transfer.natB ((zConsts.map Prod.fst).filter (· != ``Nat)) zE =
    !(zE.any fun j => (Transfer.termsOf j).any Transfer.natLitIn) := by decide +kernel

/-- Plant (a): `Eq`'s entry moved after its first user (`Nat.decEq.match_1`, 32) breaks the order. -/
noncomputable def zE_eqLate : List KDecl := zE.take 31 ++ (zE.drop 32).take 1 ++ (zE.drop 31).take 1 ++ (zE.drop 33).take 3
theorem zE_eqLate_ord : Transfer.ordB (zConsts.map Prod.fst) [] zE_eqLate = false := by decide +kernel
/-- It fails at the moved user: the order holds through entry 30 (`zE_ordOK`), and the user reads `Eq`. -/
theorem zE_eqLate_why : Transfer.ordB (zConsts.map Prod.fst) [] (zE.take 31 ++ (zE.drop 32).take 1) = false ∧
    ((zE.drop 32).take 1).map (fun j => (Transfer.refsN (zConsts.map Prod.fst) j).contains ``Eq) = [true] := by
  decide +kernel
/-- Plant (b): a core name (`Eq.refl`) owned by an entry that is not `Eq`'s core declaration (`rfl`'s definition
renamed) is refused by `fineB`'s core conjunct. -/
noncomputable def renameConst (n : Name) (j : KDecl) : KDecl :=
  match j.decl with
  | .defnDecl v => { j with decl := .defnDecl { v with name := n } }
  | .thmDecl v => { j with decl := .thmDecl { v with name := n } }
  | _ => j
noncomputable def zE_plantCore : List KDecl := zE.take 45 ++ ((zE.drop 45).take 1).map (renameConst ``Eq.refl) ++ zE.drop 46
theorem zE_plantCore_owns : ((zE.drop 45).take 1).map (fun j => (Transfer.ownN j, Transfer.ownN (renameConst ``Eq.refl j))) =
    [([``rfl], [``Eq.refl])] := by decide +kernel
theorem zFine_plantCore : Transfer.fineB zE_plantCore zConsts zDefs zRcs = false := by decide +kernel
/-- The plant fails at the core conjunct: `Eq.refl` is a closure name, and the renamed entry is no core declaration. -/
theorem zFine_plantCore_why : ((zConsts.map Prod.fst).contains ``Eq.refl,
    ((zE.drop 45).take 1).map fun j => (Transfer.coreDep ``Eq.refl).all (hasCoreDecl [renameConst ``Eq.refl j])) =
      (true, [false]) := by decide +kernel
noncomputable def isEqK (j : KDecl) : Bool := match j.decl with | .inductDecl _ _ [t] _ => t.name == ``Eq | _ => false
/-- Plants: `Eq`'s entry with its recursor rules dropped fails `coreRecPinB`, and with its stated
  type replaced by
`Prop` fails `coreMatchesB`. -/
theorem zCore_plant_rules : ((WF.coreRunAt (zConsts.map Prod.fst) (zE.map fun j => if isEqK j then
    { j with recs := j.recs.map fun r => { r with rules := [] } } else j)).map (·.2.2.1)).head? = some false := by
  decide +kernel
theorem zCore_plant_type : ((WF.coreRunAt (zConsts.map Prod.fst) (zE.map fun j => if isEqK j then
    { j with decl := match j.decl with
      | .inductDecl l n [t] u => .inductDecl l n [{ t with type := .sort .zero }] u | d => d } else j)).map
      (·.2.2.2)).head? = some false := by
  decide +kernel
end Soulgem.SpecK.NatOps.Bridge.Div.O1
