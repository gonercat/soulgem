/- GENERATED (soulgem natops-wf) for Nat.shiftRight; do not edit. -/
module

public import Soulgem.SpecK.NatOps.Bridge.ShiftRightLinkF
public import Soulgem.SpecK.NatOps.Bridge.LinkWF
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

/-! ## closure(Nat.shiftRight) from the 4.36 export through the placed bridge: the tier's pins (`shiftRightConsts`, `shiftRightDefs`) in
every environment an admitted log holding the closure's entries gives, in any order. The controls are `ShiftRightLinkX`. -/

theorem zLink_ok : linkB Core.coreEnv zE zConsts zDefs zRcs = true := linkT_sound (by decide +kernel)

/-- closure(Nat.shiftRight)'s records hold no nested block (`chain_agree`'s cover premise is then vacuous). -/
theorem zRcs_noNested : ¬ NestedIn zRcs := by
  intro ⟨r, hr, h⟩
  have hall : zRcs.all (fun r => r.tr.aux.isEmpty) = true := by decide +kernel
  exact h (List.isEmpty_iff.mp (List.all_eq_true.mp hall r hr))

theorem zConsts_nodup : (zConsts.map Prod.fst).Nodup := by decide +kernel

theorem mem_of_lookup' : ∀ {l : List (Name × VConstant)} {n : Name} {a : VConstant}, l.lookup n = some a →
    n ∈ l.map Prod.fst
  | [], _, _, h => nomatch h
  | (m, _) :: l, n, _, h => by
    simp only [List.lookup] at h
    split at h
    · next he => rw [eq_of_beq he]; exact .head _
    · exact .tail _ (mem_of_lookup' h)

/-- `Op.PinCore zConsts zDefs env`'s body (OpCommon.lean) from `zEnvOf zConsts zDefs ≤ env`. -/
theorem pinBody_of_le {env : VEnv} (h : zEnvOf zConsts zDefs ≤ env) :
    (∀ p ∈ zConsts, env.constants p.1 = some p.2) ∧
      ∀ p ∈ zDefs, env.defeqs p.2 := by
  refine ⟨?_, fun p hp => h.2 ⟨p, hp, rfl⟩⟩
  rintro ⟨n, c⟩ hp
  exact h.1 (lookup_eq_of_mem' zConsts_nodup hp)

/-- The facts `ordOK_of_admitsK` decides of the closure: own names are declared names, Nat literals after `Nat`. -/
theorem zOwn_ok : Transfer.ownDeclB zE = true := by decide +kernel
theorem zNat_ok : Transfer.natB (zConsts.map Prod.fst) zE = true := by decide +kernel
theorem zNatOwn_ok : Transfer.natOwnB zE = true := by decide +kernel

/-- An admitted log over `Core.coreEnv` that holds closure(Nat.shiftRight) (the export's entries, core entries included), in
any order, has the closure's pins in its environment (`Transfer.il_any`; the order premise is
`Transfer.ordOK_of_admitsK`'s, from `stagesK`). -/
theorem shiftRight_pinCore_anyOrder {E : List KDecl} {envP env : VEnv} {rec : List RBlock}
    (hA : AdmitsK Core.coreEnv E envP rec) (hle : envP ≤ env) (hsub : ∀ j ∈ zE, j ∈ E) :
    (∀ p ∈ zConsts, env.constants p.1 = some p.2) ∧
      ∀ p ∈ zDefs, env.defeqs p.2 := by
  apply pinBody_of_le
  obtain ⟨zenv, hZ, hzle, hP⟩ := linkB_sound zLink_ok
  have hF := Transfer.fine_of (base := Core.coreEnv) zFine_ok (by decide +kernel) hzle hP
  have hord := Transfer.ordOK_of_admitsK hbase_coreEnv hF hA hsub zOwn_ok zNat_ok zNatOwn_ok
  have h := Transfer.il_any hbase_coreEnv hF hZ hA hord hsub
  refine ⟨fun {c ci} hc => ?_, fun hd => hle.2 (h.2 _ (hzle.2 hd))⟩
  have e := h.1 c (mem_of_lookup' hc)
  rw [hzle.1 hc] at e
  exact hle.1 e

/-- In GenItem's order: the same conclusion from a sublist (`shiftRight_pinCore_anyOrder`; `chain_agree` now asks
`NoNewRoots env`, which an admitted log need not have). -/
theorem shiftRight_pinCore_inOrder {E : List KDecl} {envP env : VEnv} {rec : List RBlock}
    (hA : AdmitsK Core.coreEnv E envP rec) (hle : envP ≤ env) (hsub : zE.Sublist E) :
    (∀ p ∈ zConsts, env.constants p.1 = some p.2) ∧
      ∀ p ∈ zDefs, env.defeqs p.2 :=
  shiftRight_pinCore_anyOrder hA hle fun _ hj => hsub.subset hj

/-! ## The tie to the tier's pins: a subset of the closure's, decided by the kernel -/

theorem shiftRight_pins_in_bz_c : Soulgem.SpecK.NatOps.shiftRightConsts.all
    (fun p => (zConsts.lookup p.1).any (Soulgem.SpecK.NatOps.Op.constEqB p.2)) = true := by decide +kernel
theorem shiftRight_pins_in_bz_d : Soulgem.SpecK.NatOps.shiftRightDefs.all
    (fun p => zDefs.any (fun q => Soulgem.SpecK.NatOps.Op.defEqB q.2 p.2)) = true := by decide +kernel

/-- `Op.shiftRight_step`'s pin hypothesis from an admitted log holding closure(Nat.shiftRight), in any order. -/
theorem shiftRight_core_bridge {E : List KDecl} {envP env : VEnv} {rec : List RBlock}
    (hA : AdmitsK Core.coreEnv E envP rec) (hle : envP ≤ env) (hsub : ∀ j ∈ zE, j ∈ E) :
    Soulgem.SpecK.NatOps.Op.PinCore Soulgem.SpecK.NatOps.shiftRightConsts Soulgem.SpecK.NatOps.shiftRightDefs env :=
  Soulgem.SpecK.NatOps.Op.PinCore.mono shiftRight_pins_in_bz_c shiftRight_pins_in_bz_d (shiftRight_pinCore_anyOrder hA hle hsub)

end Soulgem.SpecK.NatOps.Bridge.ShiftRight.O1
