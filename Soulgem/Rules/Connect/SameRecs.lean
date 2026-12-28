module

public import Soulgem.Rules.Connect.Same

/-! **The generated types of recursors and right sides of rules are `recConsts` and `iotaEqns`**. -/

@[expose] public section

set_option autoImplicit false
attribute [-instance] Soulgem.instDecidableNodupName_soulgem

namespace Port

open Lean (Name)
open LeanRules LeanRules.Term Laws
open Soulgem (RawLevel Tree RawBlock Table DSkel DForm GroupAt varsAt argsAt recRaw)

/-- The equations of the recursors, each with its class and constructor. -/
def rules (B : Block) : List ((Nat × Family × Ctor) × Eqn) := B.allCtors.zip B.iotaEqns

/-! ### The levels of a recursor -/

theorem params_of_nodup {ps : List Name} (h : ps.Nodup) : (ps.map .param).map (lv ps) = Level.params ps.length := by
  refine List.ext_getElem (by simp [Level.params]) fun i h1 h2 => ?_
  grind [Level.params, lv]

/-- The level parameters `ps` of a recursor of `B`. -/
structure RecLevels (B : Block) (n : Nat) (ps : List Name) (ls : List RawLevel) (u : RawLevel) : Prop where
  univs : B.univs = n
  nodup : ps.Nodup
  raw : recRaw n ps = some (ls, u)
  large : B.largeElim = true ↔ ps.length = n + 1

theorem RecLevels.spec {B : Block} {n : Nat} {ps : List Name} {ls : List RawLevel} {u : RawLevel} (h : RecLevels B n ps ls u) :
    ∃ rest, ls.length = n ∧ lv ps u = B.motiveLevel.inst (ls.map (lv ps) ++ rest) ∧ (∀ t : Term, t.instL (ls.map (lv ps) ++ rest) = B.motiveFirst t) ∧
      (ps.map .param).map (lv ps) = B.recLevels.map (·.inst (ls.map (lv ps) ++ rest)) ∧ ps.length = B.recUnivs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 := params_of_nodup h2
  simp only [recRaw] at h3
  split at h3
  · next h6 =>
    cases h3
    have hB := h4.2 h6
    obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_length_eq_add_one h6
    have h7 : ps.length = n := by simpa using h6
    have h8 : (ps.map .param).map (lv (p :: ps)) = (List.range n).map (.param <| · + 1) := by
      simp only [Level.params, List.map_cons, List.length_cons, List.range_succ_eq_map, List.cons.injEq, List.map_map] at h5
      rw [List.map_map, h5.2, h7]; rfl
    have h9 : lv (p :: ps) (.param p) = .param 0 := by simp [lv]
    refine ⟨[.param 0], by simpa using h7, ?_, fun t => ?_, ?_, ?_⟩
    · grind [Block.motiveLevel, Level.inst]
    · rw [List.tail_cons, h8, Block.motiveFirst, hB, ite_eq_left rfl, h1]
    · rw [h5, List.tail_cons, h8, Block.recLevels, hB, ite_eq_left rfl, h1]
      refine List.ext_getElem (by simp [Level.params, h7]) fun i h10 h11 => ?_
      cases i <;> grind [Level.params, Level.inst]
    · rw [Block.recUnivs, hB, ite_eq_left rfl, h1, h6]
  · next h6 =>
    split at h3
    · next h7 =>
      cases h3
      have hB : B.largeElim = false := by cases h8 : B.largeElim with | false => rfl | true => exact absurd (h4.1 h8) h6
      refine ⟨[], by simpa using h7, ?_, fun t => ?_, ?_, ?_⟩
      · simp [Block.motiveLevel, hB, lv, Level.inst]
      · rw [List.append_nil, h5, instL_params]; simp [Block.motiveFirst, hB]
      · rw [List.append_nil, h5, Block.recLevels, hB, h1, h7, Level.insts_params]; rfl
      · rw [Block.recUnivs, hB, h1, h7]; rfl
    · cases h3

/-! ### The theorems -/

section

variable {S : DSkel} {Φ : Table} {b : RawBlock} {B : Block} {ps : List Name} {ls : List RawLevel} {u : RawLevel}

/-- **The generated type of a recursor is the one of the rules.** -/
theorem recType_same (F : Fits S Φ b B) (h : RecLevels B b.params.length ps ls u) {j : Nat} {k : Nat × Nat} {c : Const}
    (hk : (S.classes Φ b)[j]? = some k) (hc : B.recConsts[j]? = some c) : tm ps (S.recType Φ b ls u k) = c.type := by
  obtain ⟨rest, h1, h2, h3, -, -⟩ := h.spec
  rw [Block.recConsts, List.getElem?_mapIdx] at hc
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hc
  rw [recType_eq F h1 h2 hk hf, h3]

/-- **The generated right side of a rule is the one of the rules**, for the constructor `c` of class number `j`. -/
theorem ruleTerm_same (F : Fits S Φ b B) (h : RecLevels B b.params.length ps ls u) {rn : Nat × Nat → Name}
    (hrn : ∀ (j : Nat) k, (S.classes Φ b)[j]? = some k → rn k = B.recName j) {i j : Nat} {f : Family} {C : Ctor} {q : Eqn}
    (hq : (rules B)[i]? = some ((j, f, C), q)) : ∃ k c, (S.minors Φ b)[i]? = some (k, c) ∧ (S.classes Φ b)[j]? = some k ∧ B.fams[j]? = some f ∧
      f.ctors[c]? = some C ∧ q.univs = ps.length ∧ tm ps (S.ruleTerm Φ b ls u rn (ps.map .param) k c) = q.rhs := by
  obtain ⟨rest, h1, h2, h3, h4, h5⟩ := h.spec
  obtain ⟨l, h6, h7, h8⟩ := minors_eq F
  rw [rules, List.getElem?_zip_eq_some] at hq
  obtain ⟨hq, hq'⟩ := hq
  have hi : i < B.minors.length := by
    simpa [Block.minors] using (List.getElem?_eq_some_iff.1 hq).1
  rw [Block.iotaEqns, List.getElem?_mapIdx, hq] at hq'
  have hx := hq
  rw [h7, List.getElem?_map] at hx
  obtain ⟨⟨k, c, y⟩, hl, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨e1, e2, e3⟩ := h8 _ (List.mem_of_getElem? hl)
  have h0 : (S.minors Φ b)[i]? = some (k, c) := by rw [h6, List.getElem?_map, hl]; rfl
  refine ⟨k, c, h0, e1, e2, e3, ?_, ?_⟩
  · cases hq'; exact h5.symm
  · rw [rule_eq F h1 h2 h0 e1 e2 e3 hi hrn h4, h3]
    grind

end

end Port
