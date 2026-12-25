module

public import Soulgem.Statement.FormatFacts
public import Soulgem.Theory.Gate.Own
public import Soulgem.Theory.Gate.NoAtoms

/-! From the bytes of a file to the hypotheses of `truth` and `no_absurd`. -/

@[expose] public section

namespace Soulgem

open File (standardAxioms)

universe u

open Metalean

variable {Φ : Table}

variable {f : File}

namespace Passed

variable (hP : Passed f Φ)
include hP

end Passed

theorem Passed.statement (hP : Passed f Φ) {c : Const} {d : RawDecl} {p : Option Tree}
    (h : .plain c d p ∈ f.safe) :
    c.name ∈ Φ.safe ∧ Φ.decl c.name = some d ∧ d.statement = some (c.params, c.type) := by
  obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp (File.mem_safe.mp h)
  exact ⟨hP.plain_safe h, (hP.plain h).1, Decl.infos_statement h1⟩

theorem Admissible.truth (hκ : EachChain) (h : Admissible f)
    (hP : Passed f Φ) {c : Const}
    {d : RawDecl} {p : Option Tree} (hc : .plain c d p ∈ f.safe) (φ : Plain)
    (hφ : c.type = φ.tree) (ho : ∀ a ∈ φ.tree.names, Φ.Own a)
    (hx : ∀ a, .axiom a false ∈ f.decls → Reaches Φ f.proof c.name a.name →
      a.name ∈ StandardAxioms) : φ.Holds := by
  obtain ⟨Φ', h1, hA⟩ := h
  cases hP.unique_table h1.toIsTable
  obtain ⟨h2, h3, h4⟩ := hP.statement hc
  refine truth_plain hκ hA.laws.lawful hA.laws.std hA.derivable h2 φ h3 (hφ ▸ h4) ho fun a ha hex => ?_
  obtain ⟨⟨ps, A, hd⟩, h5⟩ := (extraAxiom_iff (hP.standardCopies hA.derivable) a).mp hex
  exact h5 (hx ⟨a, ps, A⟩ (hP.of_axiom hd) ha)

theorem Admissible.no_false (hκ : EachChain) (h : Admissible f)
    (hP : Passed f Φ) {c : Const}
    {d : RawDecl} {p : Option Tree} (hc : .plain c d p ∈ f.safe) (hF : c.type = falseTree) :
    ∃ a, .axiom a false ∈ f.decls ∧ Reaches Φ f.proof c.name a.name ∧ a.name ∉ StandardAxioms := by
  obtain ⟨Φ', h1, hA⟩ := h
  cases hP.unique_table h1.toIsTable
  obtain ⟨h2, h3, h4⟩ := hP.statement hc
  obtain ⟨a, h5, h6⟩ := no_absurd hκ hA.laws.lawful hA.laws.std hA.derivable h2 h3 (hF ▸ h4)
  obtain ⟨⟨ps, A, hd⟩, h7⟩ := (extraAxiom_iff (hP.standardCopies hA.derivable) a).mp h6
  exact ⟨⟨a, ps, A⟩, hP.of_axiom hd, h5, h7⟩

theorem File.thm_safe {c : Const} {v : Tree} {all : List Name} (h : .thm c v all ∈ f.decls) :
    .plain c (.thm c.params c.type) (some v) ∈ f.safe :=
  File.mem_safe.mpr (List.mem_flatMap.mpr ⟨_, h, by simp [Decl.infos]⟩)

theorem consistent (hκ : EachChain) {b : Bytes}
    (h : ∃ f, Denotes b f ∧ Admissible f) (hf : Denotes b f)
    (hx : ∀ a, .axiom a false ∈ f.decls → a.name ∈ StandardAxioms) {c : Const} {v : Tree}
    {all : List Name} (hc : .thm c v all ∈ f.decls) : c.type ≠ falseTree := by
  obtain ⟨f', h1, h2⟩ := h
  cases denotes_unique hf h1
  obtain ⟨Φ, hg, _⟩ := id h2
  intro hF
  obtain ⟨a, h3, _, h4⟩ := h2.no_false hκ hg (File.thm_safe hc) hF
  exact h4 (hx a h3)

end Soulgem
