module

public import Soulgem.Rules.Connect.SameRecs

/-! The generated recursors: names, and the rule of each constructor. -/

@[expose] public section

set_option autoImplicit false
attribute [-instance] Soulgem.instDecidableNodupName_soulgem

namespace Port

open Lean (Name)
open LeanRules LeanRules.Term Laws
open Soulgem (RawLevel Tree RawBlock Table DSkel recNames)

variable {S : DSkel} {Φ : Table} {b : RawBlock} {B : Block}

/-- The names of the types and the number of nested ones are those of the block. -/
structure Heads (b : RawBlock) (B : Block) : Prop where
  names : b.types.map (·.name) = B.names
  nested : b.nnested = B.nested.length

/-- **The program's name of a recursor is the one of the rules.** -/
theorem recName_same (F : Fits S Φ b B) (H : Heads b B) {j : Nat} {k : Nat × Nat} (h : (S.classes Φ b)[j]? = some k) :
    S.recNameAt Φ b k = B.recName j := by
  have hj : j < B.own.length + B.nested.length := by
    have := F.nclasses ▸ (List.getElem?_eq_some_iff.1 h).1
    simpa [Block.fams] using this
  rw [DSkel.recNameAt, idxOf_get classes_nodup h, recNames, H.names, H.nested, Block.recName, List.getD_eq_getElem?_getD]
  by_cases h1 : j < B.own.length
  · rw [List.getElem?_append_left (by simpa [Block.names] using h1), List.getElem?_eq_getElem h1]
    simp [Block.names, h1]
  · rw [List.getElem?_append_right (by simp [Block.names]; omega), List.getElem?_eq_none (Nat.le_of_not_lt h1)]
    simp [Block.names, List.getElem?_range (show j - B.own.length < B.nested.length by omega)]

/-- The rule of constructor number `c` of class number `j`. -/
theorem rule_at (F : Fits S Φ b B) {j c : Nat} {k : Nat × Nat} {f : Family} {C : Ctor} (h1 : (S.classes Φ b)[j]? = some k)
    (h2 : B.fams[j]? = some f) (h3 : f.ctors[c]? = some C) : ∃ (i : Nat) (q : Eqn), (rules B)[i]? = some ((j, f, C), q) ∧ (S.minors Φ b)[i]? = some (k, c) := by
  obtain ⟨l, e1, e2, e3⟩ := minors_eq F
  have hc : c < (S.ctorsAt Φ b k).length := (F.classes j k f h1 h2).nctors ▸ (List.getElem?_eq_some_iff.1 h3).1
  have hm : (k, c) ∈ S.minors Φ b := List.mem_flatMap.2 ⟨k, List.mem_of_getElem? h1, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
  have hx := hi
  rw [e1, List.getElem?_map] at hx
  obtain ⟨⟨k', c', j', f', C'⟩, hl, hk⟩ := Option.map_eq_some_iff.1 hx
  cases hk
  obtain ⟨a1, a2, a3⟩ := e3 _ (List.mem_of_getElem? hl)
  cases (idxOf_get classes_nodup a1).symm.trans (idxOf_get classes_nodup h1)
  cases a2.symm.trans h2
  cases a3.symm.trans h3
  have ha : B.allCtors[i]? = some (j', f', C') := by rw [e2, List.getElem?_map, hl]; rfl
  obtain ⟨q, hq⟩ : ∃ q, B.iotaEqns[i]? = some q := by rw [Block.iotaEqns, List.getElem?_mapIdx, ha]; exact ⟨_, rfl⟩
  exact ⟨i, q, List.getElem?_zip_eq_some.2 ⟨ha, hq⟩, hi⟩

end Port
