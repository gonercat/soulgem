module

public import Soulgem.Theory.Typing.Laws

/-! Consistency, for a theorem of the file. -/

@[expose] public section

namespace Soulgem

open Metalean

def falseTree : Tree := .pi (.sort .zero) (.bvar 0)

variable {Φ : Table} (B : Blocks Φ)

def IsAxiom (Φ : Table) (c : Name) : Prop := ∃ ps A, Φ.decl c = some (.axiom ps A)

/-- The gate's name condition: the three axiom names mean Lean's axioms, with what they reach. -/
def StandardCopies (Φ : Table) : Prop := ∀ c ∈ StandardAxioms, IsAxiom Φ c → IsStandard Φ c

theorem extraAxiom_iff (h : StandardCopies Φ) (c : Name) :
    ExtraAxiom Φ c ↔ IsAxiom Φ c ∧ c ∉ StandardAxioms :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 (h c h3 h1)⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 h3.1⟩⟩

def forgedTable (v : Version) : Table where
  version := v
  lines := [(`propext, .axiom [] falseTree), (`t, .thm [] falseTree)]
  nodup := by simp [RawDecl.declares]

def forgedProof (c : Name) : Option Tree := if c = `t then some (.const `propext []) else none

theorem forged_checked {v : Version} (B : Blocks (forgedTable v)) (hB : B.Lawful) :
    AllChecked B forgedProof := by
  have d1 : (forgedTable v).decl `propext = some (.axiom [] falseTree) := by
    simp [Table.decl, forgedTable]
  have d2 : (forgedTable v).decl `t = some (.thm [] falseTree) := by
    simp [Table.decl, forgedTable]
  have hF : Typed B falseTree (.sort (.imax (.succ .zero) .zero)) :=
    pi_typed (k := 0) (C := .bvar 0) (sort_typed .zero) (atom_typed 0 _) (by simp [Tree.atoms])
  have hat : falseTree.atoms = ∅ := by simp [falseTree, Tree.atoms]
  have hc : Typed B (.const `propext []) falseTree := by
    have := const_typed hB (ls := []) d1 rfl hat rfl
    rwa [Tree.instL_nil] at this
  have e1 : ext (forgedTable v) `propext none = ∅ := by
    simp [ext, d1, RawDecl.consts, falseTree, Tree.consts]
  have e2 : ext (forgedTable v) `t (some (.const `propext [])) = {`propext} := by
    simp [ext, d2, RawDecl.consts, falseTree, Tree.consts, Table.home_eq _ d1 rfl]
  classical
  refine .of_marks (rank := fun c => if c = `t then 1 else 0)
    (out := fun _ => decide (ExtraAxiom (forgedTable v) `propext)) fun c hs => ?_
  have hs : c = `propext ∨ c = `t := by simpa [Table.safe, forgedTable] using hs
  have q1 : forgedProof `propext = none := by simp [forgedProof]
  have q2 : forgedProof `t = some (.const `propext []) := by simp [forgedProof]
  rcases hs with rfl | rfl
  · rw [q1]
    refine ⟨axiom_law hat (by rfl) .nil hF d1, ?_, ?_⟩ <;> simp [e1]
  · rw [q2]
    refine ⟨?_, ?_, ?_⟩
    · exact value_law hat (by rfl) .nil hF (by simp [Tree.atoms]) (by rfl) hc.check d2
        fun lv => by simp [RawLevel.eval, Level.imax_zero]
    · intro a ha
      rw [e2] at ha
      cases ha
      simp [forgedTable, Table.safe]
    · have : ¬ ExtraAxiom (forgedTable v) `t := by
        rintro ⟨⟨ps, A, h⟩, _⟩
        rw [d2] at h; cases h
      simp [e2, this]

theorem forged_reaches {v : Version} {a : Name} (h : Reaches (forgedTable v) forgedProof `t a)
    (ha : IsAxiom (forgedTable v) a) : a ∈ StandardAxioms := by
  obtain ⟨ps, A, ha⟩ := ha
  by_cases h1 : `propext = a
  · subst h1; simp [StandardAxioms]
  · by_cases h2 : `t = a <;> simp [Table.decl, forgedTable, h1, h2] at ha

end Soulgem
