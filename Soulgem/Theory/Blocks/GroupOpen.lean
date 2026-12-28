module

public import Soulgem.Checker.Blocks.InCxt
public import Soulgem.Theory.Blocks.HypOpen
public import Soulgem.Checker.Blocks.InPlace

/-! The groups of the skeleton and the variables of its forms, opened. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ps : List Name} {ls : List RawLevel}

theorem newVars_fst (r : Nat → Nat) (Γ As : List Tree) :
    (newVars ps ls r Γ As).map Prod.fst = (List.range As.length).map fun f => r (Γ.length + f) := by
  refine List.ext_getElem? fun i => ?_
  by_cases h : i < As.length
  · rw [List.getElem?_map, newVars_get Γ As (List.getElem?_eq_getElem h)]
    simp [List.getElem?_range h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem newVars_nodup {r : Nat → Nat} (hr : Function.Injective r) (Γ As : List Tree) : (newVars ps ls r Γ As).Nodup := by
  refine .of_map Prod.fst ?_
  rw [newVars_fst]
  exact .map (fun a b h => by have := hr h; omega) List.nodup_range

theorem argsAt_varsAt {D k i : Nat} (hi : i < k) : argsAt (varsAt D 0 k) i = .bvar (D - 1 - (k - 1 - i)) := by
  have hl : (varsAt D 0 k).length = k := by simp [varsAt]
  rw [argsAt, List.getElem?_reverse (by omega), hl]
  simp [varsAt, List.getElem?_range (show k - 1 - i < k by omega)]

namespace DSkel

variable (S : DSkel) {b : RawBlock}

abbrev open_ : Skel := S.skel b.params (selfLevels b.params) b.params

structure InstsOK (S : DSkel) (Φ : Table) (b : RawBlock) : Prop where
  own : S.own.length = b.types.length
  params : ∀ J ∈ S.insts, ∀ t ∈ J.params, t.atoms = ∅ ∧ ∀ i, t.reads i → i < S.np + S.own.length

end DSkel

end Soulgem
