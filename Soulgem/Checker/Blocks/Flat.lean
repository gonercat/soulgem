module

public import Soulgem.Checker.Blocks.BlkMatch
public import Soulgem.Checker.Blocks.BlkSelf
public import Soulgem.Theory.Blocks.PlacedRecord
public import Soulgem.Theory.Blocks.OwnVars

@[expose] public section

namespace Soulgem

variable {Φ : Table} {D : Set Name} {pl : Place}

namespace DSkel

variable (F : DSkel) {Ss ps : List Name} {N : Name → Prop}

def ctorTree (s : Nat) (C : DCtor) : Tree := C.fields.foldr .pi ((Tree.bvar (C.fields.length + (F.own.length - 1 - s))).apps C.targets)

variable {F} {Y : Judgements Φ}

theorem ctorTree_consts (hG : F.Groups Y D ps (selfLevels ps)) {s i : Nat} {C} (hC : DGroup.ctor ⟨F.own, F.ctors⟩ s i = some C) :
    (F.ctorTree s C).consts Φ ⊆ D := by
  have hown := hG.own
  obtain ⟨φ, _, h2, _, h3, h4⟩ := (hown.fine hG.pars hG.types).ctor s i C hC
  have key : ∀ {As : List Tree} {t : Tree}, (∀ A ∈ As, A.consts Φ ⊆ D) → t.consts Φ ⊆ D → (As.foldr .pi t).consts Φ ⊆ D := by
    intro As t h h'
    induction As with
    | nil => exact h'
    | cons A As ih => exact Set.union_subset (h A (.head _)) (ih fun B hB => h B (.tail _ hB))
  refine key (fun A hA => ?_) ?_
  · obtain ⟨f, hf⟩ := List.getElem?_of_mem hA
    have hl := (List.getElem?_eq_some_iff.mp hf).1
    exact (h3 ((F.paramCxt ++ Cxt.types 0 F.own).length + f) _ ((List.getElem?_append_right (Nat.le_add_right ..)).trans (by
      rw [Nat.add_sub_cancel_left]; exact DCtor.fields_get hl hf (List.getElem?_eq_getElem (h2.symm ▸ hl))))).consts
  · rw [Tree.consts_apps]
    rintro x (h | ⟨a, ha, h⟩)
    · exact h.elim
    · exact (h4 a ha).consts h

end DSkel

end Soulgem
