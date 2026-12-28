module

public import Soulgem.Theory.Native.NatData
public import Soulgem.Theory.Native.NatClaims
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

deriving instance DecidableEq for Item, RawRow, Ent, RCond, SRow, DutyClaim, Duty

/-- Every row with its duty. -/
def ownRows (once : Bool) : List (Duty × SRow) := (duties markers once).flatMap fun d => d.rows.map (d, ·)

theorem mem_ownRows {once : Bool} {x : Duty × SRow} : x ∈ ownRows once ↔ x.1 ∈ duties markers once ∧ x.2 ∈ x.1.rows := by
  obtain ⟨d, r⟩ := x
  simp only [ownRows, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, h1, _, h2, e1, e2⟩ => e1 ▸ ⟨h1, e2 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨d, h1, r, h2, rfl, rfl⟩⟩

def runOk (pl : List (List Name × Nat)) (gs : List (Nat × Nat × Nat)) (d : Duty) (k : Nat) : Bool := match pickAt gs k with
  | some (rests, own) => Nat.beq own (dutyBit pl d.of) &&
      ([`Nat.zero] :: [`Nat.succ] :: d.items.map Item.names).all fun ns => rests.testBit (dutyBit pl ns)
  | none => false

theorem Tab.tells {T : Tab} {once : Bool} {pl : List (List Name × Nat)} {gs : List (Nat × Nat × Nat)} {ji jr : List Nat} (hf : T.fits = true)
    (hi : decide ((T.itemsFrom none T.items).map (fun is => ji.filterMap (is[·]?)) = some (allItems markers once)) = true)
    (hr : decide (T.rowsFrom T.rows = some (((jr.filterMap ((ownRows once)[·]?)).map (·.2)).map rawRow)) = true)
    (hj : ((List.range (ownRows once).length).all fun i => jr.any (Nat.beq i)) = true)
    (hp : decide ((T.itemsFrom none T.items).map (fun is => is.map fun i => dutyBit pl i.names) = some (places 0 T.items)) = true)
    (hs : ((places 0 T.items).all fun p => Nat.blt p 64) = true) (hd : ((duties markers once).all fun d => Nat.blt (dutyBit pl d.of) 64) = true)
    (hg : ((jr.filterMap ((ownRows once)[·]?)).zipIdx.all fun x => runOk pl gs x.1.1 x.2) = true)
    (hh : decide ((T.ents.drop 1).take 9 = holeEnts) = true) : ∃ is own, T.Tells pl gs once is own := by
  obtain ⟨is, e, h⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true hi)
  have hp := of_decide_eq_true hp
  rw [e] at hp
  have hp : is.map (fun i => dutyBit pl i.names) = places 0 T.items := Option.some.inj hp
  have mem : ∀ x ∈ jr.filterMap ((ownRows once)[·]?), x ∈ ownRows once := fun x hm => by
    obtain ⟨k, -, h⟩ := List.mem_filterMap.mp hm
    exact List.mem_of_getElem? h
  refine ⟨is, _, hf, e, of_decide_eq_true hr, fun i hm => ?_, hp.symm, ⟨fun i hm => ?_, fun d hm => Nat.blt_eq.mp (List.all_eq_true.mp hd d hm)⟩,
    fun x hm => mem_ownRows.mp (mem x hm), fun d h1 r h2 => ?_, fun k hk => ?_, of_decide_eq_true hh⟩
  · rw [← h] at hm
    obtain ⟨k, -, h⟩ := List.mem_filterMap.mp hm
    exact List.mem_of_getElem? h
  · exact Nat.blt_eq.mp (List.all_eq_true.mp hs _ (hp ▸ List.mem_map_of_mem (f := fun i => dutyBit pl i.names) hm))
  · obtain ⟨k, hk, e⟩ := List.getElem_of_mem ((mem_ownRows (x := (d, r))).mpr ⟨h1, h2⟩)
    obtain ⟨j, h1, h2⟩ := List.any_eq_true.mp (List.all_eq_true.mp hj k (List.mem_range.mpr hk))
    exact List.mem_filterMap.mpr ⟨k, Nat.eq_of_beq_eq_true h2 ▸ h1, e ▸ List.getElem?_eq_getElem hk⟩
  · have := List.all_eq_true.mp hg _ (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk))
    unfold runOk at this
    split at this
    · next rests own e =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ this
      exact ⟨rests, e.trans (by rw [Nat.eq_of_beq_eq_true h1]), List.all_eq_true.mp h2⟩
    · cases this

theorem fitsA : (tabU.append tabA).fits = true := by kernel_rfl
theorem itemsA_eq : decide (((tabU.append tabA).itemsFrom none (tabU.append tabA).items).map (fun is => itemsA.filterMap (is[·]?)) = some (allItems markers true)) = true := by
  kernel_rfl
theorem rowsA_eq : decide ((tabU.append tabA).rowsFrom (tabU.append tabA).rows = some (((rowsA.filterMap ((ownRows true)[·]?)).map (·.2)).map rawRow)) = true := by kernel_rfl
theorem placesA_eq : decide (((tabU.append tabA).itemsFrom none (tabU.append tabA).items).map (fun is => is.map fun i => dutyBit dutyPlaces i.names) =
    some (Tab.places 0 (tabU.append tabA).items)) = true := by kernel_rfl
theorem runsA_eq : ((rowsA.filterMap ((ownRows true)[·]?)).zipIdx.all fun x => runOk dutyPlaces rowRests x.1.1 x.2) = true := by kernel_rfl

theorem tellsA : ∃ is own, (tabU.append tabA).Tells dutyPlaces rowRests true is own :=
  Tab.tells fitsA itemsA_eq rowsA_eq (by kernel_rfl) placesA_eq (by kernel_rfl) (by kernel_rfl) runsA_eq (by kernel_rfl)

theorem fitsB : (tabU.append tabB).fits = true := by kernel_rfl
theorem itemsB_eq : decide (((tabU.append tabB).itemsFrom none (tabU.append tabB).items).map (fun is => itemsB.filterMap (is[·]?)) = some (allItems markers false)) = true := by
  kernel_rfl
theorem rowsB_eq : decide ((tabU.append tabB).rowsFrom (tabU.append tabB).rows = some (((rowsB.filterMap ((ownRows false)[·]?)).map (·.2)).map rawRow)) = true := by kernel_rfl
theorem placesB_eq : decide (((tabU.append tabB).itemsFrom none (tabU.append tabB).items).map (fun is => is.map fun i => dutyBit dutyPlaces i.names) =
    some (Tab.places 0 (tabU.append tabB).items)) = true := by kernel_rfl
theorem runsB_eq : ((rowsB.filterMap ((ownRows false)[·]?)).zipIdx.all fun x => runOk dutyPlaces rowRests x.1.1 x.2) = true := by kernel_rfl

theorem tellsB : ∃ is own, (tabU.append tabB).Tells dutyPlaces rowRests false is own :=
  Tab.tells fitsB itemsB_eq rowsB_eq (by kernel_rfl) placesB_eq (by kernel_rfl) (by kernel_rfl) runsB_eq (by kernel_rfl)

theorem tabs_like : (tabU.append tabA).Like (tabU.append tabB) := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- What rests on a set of places that did not fail. -/
theorem rests_ok {x rests : Nat} {cs : List (List Name)} (h : x &&& rests = 0) (hc : (cs.all fun ns => rests.testBit (dutyBit dutyPlaces ns)) = true) :
    ∀ ns ∈ cs, x.testBit (dutyBit dutyPlaces ns) = false := fun ns hn => and_off h (List.all_eq_true.mp hc ns hn)

theorem ops_rest : (opRests.all fun p => Nat.ble 14 p.1 || ((closure (opNames.getD p.1 .anonymous)).map fun a => [a]).all fun ns =>
    p.2.testBit (dutyBit dutyPlaces ns)) = true := by kernel_rfl

theorem op_rests {x : Nat} {p : Nat × Nat} (hp : p ∈ opRests) (h : x &&& p.2 = 0) (ho : p.1 < opNames.length) :
    Rests (fun cs => x.testBit (dutyBit dutyPlaces cs) = false) opNames[p.1] := fun a ha => by
  have ho' : p.1 < 14 := ho
  have := List.all_eq_true.mp ops_rest p hp
  rcases (Bool.or_eq_true _ _).mp this with h' | h'
  · exact absurd (Nat.ble_eq.mp h') (by omega)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho] at h'
    exact rests_ok h h' _ (List.mem_map_of_mem (f := fun a => [a]) ha)

theorem texts_rest {x : Nat} (h : x &&& textRests = 0) : Texts fun cs => x.testBit (dutyBit dutyPlaces cs) = false := rests_ok h (by kernel_rfl)

end Soulgem.R
