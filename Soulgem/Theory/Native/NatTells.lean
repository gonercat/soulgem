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

theorem runOk.spec {pl : List (List Name × Nat)} {gs : List (Nat × Nat × Nat)} {d : Duty} {k : Nat} (h : runOk pl gs d k = true) :
    ∃ rests, pickAt gs k = some (rests, dutyBit pl d.of) ∧ ∀ ns ∈ [`Nat.zero] :: [`Nat.succ] :: d.items.map Item.names, rests.testBit (dutyBit pl ns) = true := by
  unfold runOk at h
  split at h
  · next rests own e =>
    rw [Bool.and_eq_true] at h
    exact ⟨rests, e.trans (by rw [Nat.eq_of_beq_eq_true h.1]), List.all_eq_true.mp h.2⟩
  · cases h

/-- The table has every item and every row, each with the place of its duty. -/
def Tab.says (T : Tab) (pl : List (List Name × Nat)) (gs : List (Nat × Nat × Nat)) (once : Bool) : Bool :=
  match T.itemsFrom none T.items, T.rowsFrom T.rows with
  | some is, some rs =>
    let own := (rowsIn once).filterMap ((ownRows once)[·]?)
    T.fits && decide ((itemsIn once).filterMap (is[·]?) = allItems markers once) && decide (places 0 T.items = is.map fun i => dutyBit pl i.names) &&
      is.all (fun i => Nat.blt (dutyBit pl i.names) 64) && (duties markers once).all (fun d => Nat.blt (dutyBit pl d.of) 64) &&
      decide (rs = (own.map (·.2)).map rawRow) && (List.range (ownRows once).length).all (fun i => (rowsIn once).any (Nat.beq i)) &&
      own.zipIdx.all (fun x => runOk pl gs x.1.1 x.2) && decide ((T.ents.drop 1).take 9 = holeEnts)
  | _, _ => false

theorem Tab.tells {T : Tab} {once : Bool} {pl : List (List Name × Nat)} {gs : List (Nat × Nat × Nat)} (h : T.says pl gs once = true) :
    ∃ is own, T.Tells pl gs once is own := by
  unfold Tab.says at h
  split at h
  · next is rs hi hr =>
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hf, ha⟩, hp⟩, hs⟩, hd⟩, hw⟩, ho⟩, hg⟩, hh⟩ := h
    refine ⟨is, _, hf, hi, hr.trans (congrArg some hw), fun i hm => ?_, hp, ⟨hs, hd⟩, fun x hm => ?_, fun d h1 r h2 => ?_, fun k hk => ?_, hh⟩
    · obtain ⟨k, -, h⟩ := List.mem_filterMap.mp (ha ▸ hm)
      exact List.mem_of_getElem? h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp hm
      exact mem_ownRows.mp (List.mem_of_getElem? h)
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem (mem_ownRows (x := (d, r)) |>.mpr ⟨h1, h2⟩)
      obtain ⟨j, hj, h⟩ := ho k (List.mem_range.mpr hk)
      exact List.mem_filterMap.mpr ⟨k, Nat.eq_of_beq_eq_true h ▸ hj, e ▸ List.getElem?_eq_getElem hk⟩
    · exact runOk.spec (hg _ (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk)))
  · cases h

theorem tellsA : ∃ is own, (tabU.append tabA).Tells dutyPlaces rowRests true is own := Tab.tells (by kernel_rfl)

theorem tellsB : ∃ is own, (tabU.append tabB).Tells dutyPlaces rowRests false is own := Tab.tells (by kernel_rfl)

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
