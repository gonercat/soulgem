module

public import Soulgem.Theory.Truth.Axioms

/-! Environments of the file whose axioms are the three standard ones. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {E : Env ζ} {pl : Place}

def Clean (Φ : Table) (pl : Place) : Prop := ∀ c, (pl c).isSome → ¬ ExtraAxiom Φ c

theorem Builds.standard (hS : B.Std) (hE : Builds B E pl) (hc : Clean Φ pl) :
    StandardEnv (fun _ => False) E := by
  induction hE with
  | nil => exact .nil
  | @snoc ζ E pl c d sig e hE hn hd he hwf ih =>
    replace ih := ih fun a ha => hc a (by
      rw [Function.update_of_ne]
      · exact ha
      · rintro rfl; simp [hn] at ha)
    by_cases hx : Metalean.IsAxiom e
    · obtain ⟨A'⟩ := hx
      cases d <;> simp only [trEntry, Option.map_eq_some_iff, Option.bind_eq_some_iff] at he
      · obtain ⟨A₁, h1, h2⟩ := he
        cases h2
        exact .standard ih (standard_axiom hS hE
          (by_contra fun h => hc c (by simp) ⟨⟨_, _, hd⟩, h⟩) hd h1)
      all_goals first
        | (obtain ⟨_, _, _, _, h2⟩ := he; cases h2)
        | (obtain ⟨_, _, h2⟩ := he; cases h2)
        | (split at he <;> simp at he)
    · exact .other ih hx

end Soulgem
