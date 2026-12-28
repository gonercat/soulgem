module

public import Soulgem.Checker.Blocks.InGroup

@[expose] public section

namespace Soulgem

variable {Φ : Table} {D : Set Name} {ps : List Name} {ls : List RawLevel} {r r' : Nat → Nat}

theorem RRole.Plain.fixed {ρ : RRole} (h : ρ.Plain) : ρ.Fixed := by cases ρ <;> first | trivial | exact h.elim

def DForm.Clean (Φ : Table) (D : Set Name) : Cxt → DForm → Prop
  | _, .const => True
  | Δ, .pi A φ => Δ.Has Φ D A ∧ Δ.Only RRole.Fixed A ∧ φ.Clean Φ D (Δ ++ [(A, .plain)])
  | Δ, .recur _ is => ∀ i ∈ is, Δ.Has Φ D i ∧ Δ.Only RRole.Fixed i

theorem DForm.Holds.clean {Y : Judgements Φ} {F opens} : ∀ {ψ : DForm} {e : Nat} {Δ : Cxt} {t : Tree}, ψ.Holds Y D ps ls F opens e Δ t → ψ.Clean Φ D Δ
  | .const, _, _, _, _ => trivial
  | .pi A φ, _, _, _, ⟨b, h1, h2, h3⟩ => ⟨⟨fun i hi => h1.has.reads i (.inl hi), (Set.union_empty_iff.mp h1.has.atoms).1,
      fun c hc => h1.has.consts (.inl hc)⟩, fun i hi => have ⟨ρ, a, b⟩ := h2 i hi; ⟨ρ, a, b.fixed⟩, h3.clean⟩
  | .recur k is, _, _, _, ⟨h1, h2⟩ => fun i hi => by
    refine ⟨?_, h1 i hi⟩
    rcases h2 with ⟨_, _, h4⟩ | ⟨_, _, _, _, _, _, _, h5⟩
    · exact h4.has.args i hi
    · exact h5.has.args i (List.mem_append_right _ hi)

theorem withLevels_fst (xs : List (Nat × Tree)) (us : List RawLevel) : (withLevels ps ls xs us).map Prod.fst = xs := by
  refine List.ext_getElem? fun i => ?_
  simp [withLevels, List.getElem?_zipIdx, Option.map_map, Function.comp_def]

end Soulgem
