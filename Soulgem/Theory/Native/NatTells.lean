module

public import Soulgem.Theory.Native.NatData
public import Soulgem.Theory.Native.NatRun
import all Init.Prelude
meta import Lean.Elab.Tactic

/-! The tables say the duties. -/

public section

namespace Soulgem.R

open Lean Elab Tactic Meta in
local elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← whnfR (← instantiateMVars (← g.getType))).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)

deriving instance DecidableEq for Item, RawRow, Ent

theorem Tab.tells {T : Tab} {once : Bool} {ji jr : List Nat} (hf : T.fits = true)
    (hi : decide ((T.itemsFrom none T.items).map (fun is => ji.filterMap (is[·]?)) = some (allItems markers once)) = true)
    (hr : decide (T.rowsFrom T.rows = some ((jr.filterMap ((allRows markers once)[·]?)).map rawRow)) = true)
    (hj : ((List.range (allRows markers once).length).all fun i => jr.any (Nat.beq i)) = true)
    (hh : decide ((T.ents.drop 1).take 12 = holeEnts) = true) : ∃ is rs, T.Tells once is rs := by
  obtain ⟨is, e, h⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true hi)
  refine ⟨is, _, hf, e, of_decide_eq_true hr, fun i hm => ?_, fun r => ⟨fun hm => ?_, fun hm => ?_⟩, of_decide_eq_true hh⟩
  · rw [← h] at hm
    obtain ⟨k, -, h⟩ := List.mem_filterMap.mp hm
    exact List.mem_of_getElem? h
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨j, h1, h2⟩ := List.any_eq_true.mp (List.all_eq_true.mp hj k (List.mem_range.mpr hk))
    exact List.mem_filterMap.mpr ⟨k, Nat.eq_of_beq_eq_true h2 ▸ h1, List.getElem?_eq_getElem hk⟩
  · obtain ⟨k, -, h⟩ := List.mem_filterMap.mp hm
    exact List.mem_of_getElem? h

theorem fitsA : (tabU.append tabA).fits = true := by kernel_rfl
theorem itemsA_eq : decide (((tabU.append tabA).itemsFrom none (tabU.append tabA).items).map (fun is => itemsA.filterMap (is[·]?)) = some (allItems markers true)) = true := by
  kernel_rfl
theorem rowsA_eq : decide ((tabU.append tabA).rowsFrom (tabU.append tabA).rows = some ((rowsA.filterMap ((allRows markers true)[·]?)).map rawRow)) = true := by kernel_rfl

theorem tellsA : ∃ is rs, (tabU.append tabA).Tells true is rs := Tab.tells fitsA itemsA_eq rowsA_eq (by kernel_rfl) (by kernel_rfl)

theorem fitsB : (tabU.append tabB).fits = true := by kernel_rfl
theorem itemsB_eq : decide (((tabU.append tabB).itemsFrom none (tabU.append tabB).items).map (fun is => itemsB.filterMap (is[·]?)) = some (allItems markers false)) = true := by
  kernel_rfl
theorem rowsB_eq : decide ((tabU.append tabB).rowsFrom (tabU.append tabB).rows = some ((rowsB.filterMap ((allRows markers false)[·]?)).map rawRow)) = true := by kernel_rfl

theorem tellsB : ∃ is rs, (tabU.append tabB).Tells false is rs := Tab.tells fitsB itemsB_eq rowsB_eq (by kernel_rfl) (by kernel_rfl)

theorem tabs_like : (tabU.append tabA).Like (tabU.append tabB) := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

end Soulgem.R
