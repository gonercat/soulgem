module

public import Soulgem.Theory.Blocks.Stored

/-! A generated minor premise, opened. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {ls : List RawLevel}

namespace DSkel

variable (S : DSkel) {b : RawBlock}

theorem baseAt_lift {D i : Nat} (hD : S.np ≤ D) (hi : i < S.np + b.types.length) (n : Nat) : S.baseAt b ls (D + n) i = (S.baseAt b ls D i).lift n 0 := by
  unfold baseAt
  split
  · rw [Tree.lift_apps, varsAt_lift (by omega)]; rfl
  · rw [argsAt_varsAt (by omega), argsAt_varsAt (by omega)]
    simp only [Tree.lift, Nat.not_lt_zero, ite_false]
    congr 1; omega

theorem groupAt_lift (h : S.InstsOK Φ b) {D : Nat} (hD : S.np ≤ D) (n g : Nat) :
    (S.groupAt Φ b ls (D + n) g).params = (S.groupAt Φ b ls D g).params.map (·.lift n 0) := by
  have h0 : varsAt (D + n) 0 S.np = (varsAt D 0 S.np).map (·.lift n 0) := varsAt_lift (by omega)
  cases g with
  | zero => exact h0
  | succ g =>
    simp only [groupAt]
    cases hJ : S.insts[g]? with
    | none => exact h0
    | some J =>
      simp only [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      refine Tree.lift_put n _ 0 fun i hi => S.baseAt_lift hD ?_ n
      rw [← h.own]
      exact (h.params J (List.mem_of_getElem? hJ) t ht).2 i (by simpa using (Tree.reads_instL ..).mp hi)

end DSkel

end Soulgem
