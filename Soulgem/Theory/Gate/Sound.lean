module

public import Soulgem.Theory.Gate.Link
public import Soulgem.Statement.Claim

/-! An admissible file is sound in the words of the claim: `File.Sound`. -/

@[expose] public section

universe u

namespace Soulgem

open File (standardAxioms)

open Metalean

variable {Φ : Table} {f : File}

theorem Decl.Proves.safe {d : Decl} (hd : d ∈ f.decls) {t : Name} {A : Tree} (h : d.Proves t A) :
    ∃ c r p, .plain c r p ∈ f.safe ∧ c.name = t ∧ c.type = A := by
  have mem {i : Info} (h : (true, i) ∈ d.infos) : i ∈ f.safe :=
    File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, hd, h⟩)
  unfold Decl.Proves at h
  split at h
  · exact ⟨_, _, _, mem (.head _), h⟩
  · exact ⟨_, _, _, mem (.head _), h⟩
  · exact ⟨_, _, _, mem (.head _), h⟩
  · cases h

theorem Admissible.sound (hκ : EachChain) (h : Admissible f) : f.Sound := by
  intro d hd t φ hp hu hn
  have hx : ∀ a, f.Needs t a → f.IsAxiom a → a ∈ File.standardAxioms := fun a h1 h2 =>
    Classical.byContradiction fun h3 => hn (.inr ⟨a, h1, h2, fun h4 => h3 h4.1⟩)
  obtain ⟨Φ, hP, hD⟩ := id h
  obtain ⟨c, r, p, hc, rfl, hφ⟩ := Decl.Proves.safe hd hp
  obtain ⟨h1, h2, h3⟩ := hP.statement hc
  refine h.truth hκ hP hc φ hφ (fun a ha => ?_) fun a ha hr => ?_
  · have h4 : Φ.home a ∈ c.type.consts Φ := hφ ▸ Tree.names_consts ha
    have h5 : Φ.home a ∈ r.consts Φ := by
      cases r <;> simp_all [RawDecl.statement, RawDecl.consts]
    obtain ⟨x, hx1, hx2⟩ := hP.declared hD.derivable h2 (.inl h5)
    exact hP.own_of_usual (hu a (Tree.names_uses ha)) hx1 hx2
  · have hd' : Φ.decl a.name = some (.axiom a.params a.type) :=
      (hP.plain (File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, ha, .head _⟩))).1
    have hs : a.name ∈ File.standardAxioms := by
      refine hx _ ?_ ⟨a, false, ha, rfl⟩
      rcases hP.needs_of_reaches (Φ.home_eq h2 h3) hr with ⟨n, hn, hh⟩ | ⟨he, h4⟩
      · have := hP.mem_declares hd' hh
        simp only [RawDecl.declares, List.mem_singleton] at this
        exact this ▸ hn
      · rw [← he, hd'] at h4
        simp [Table.fixed, fixedRecord, he] at h4
    simpa [StandardAxioms, File.standardAxioms] using hs

end Soulgem
