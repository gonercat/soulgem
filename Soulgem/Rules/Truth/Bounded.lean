module

public import Soulgem.Rules.Truth.Numerals
public import Soulgem.Rules.Truth.MeaningFun
public import Soulgem.Rules.TVals
public import Soulgem.Rules.Budget

/-! What our rules prove within a fixed budget is true. A model of height `B` has `B + 1` universes and covers budgets up to `B - 3`.
A derivation within `m` is one of typed equality within `m + 2`. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules Inj

height_theorem 1000002

theorem trueJ_1000002 : TrueJ 1000002 := height_1000002.true

/-- Truth for typed equality is truth for the rules, with two more universes. -/
theorem TrueJ.rules {B : Nat} (hB : TrueJ (B + 2)) : TrueUpTo B := fun H m E o hE ha hc hm n ps φ hk ⟨e, h⟩ => by
  obtain ⟨H₀, hA, le⟩ := TE.costs_heights (fun _ => model) hE hc
  obtain ⟨S, T, low⟩ := hA H₀ fun _ _ => rfl
  obtain ⟨_, hR⟩ := model (H := H₀) E S T (m + 2)
  have key {B : Block} (h : .induct B ∈ E) {k : Nat} (hk : H (blockKey B) ≤ k) : H₀ (blockKey B) + 2 ≤ k + 2 := Nat.add_le_add_right (Nat.le_trans (S.key_le (d := .induct B) le h) hk) 2
  exact hB H₀ (m + 2) E S low ha (by omega) n ps φ (fun c hc => have ⟨h1, h2, h3⟩ := hk c hc
    ⟨fun h => ⟨(h1 h).1, (h1 h).1.elim fun _ h' => key h' (h1 h).2⟩, fun h => ⟨(h2 h).1, key (h2 h).1 (h2 h).2⟩, fun h => ⟨(h3 h).1, key (h3 h).1 (h3 h).2⟩⟩)
    ⟨e, (TE.bud_ty S T le hR h trivial).1⟩

theorem true_1000000 : TrueUpTo 1000000 := trueJ_1000002.rules

end OwnTheory
