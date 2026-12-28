module

public import Soulgem.Statement.Spells
public import Soulgem.Theory.Gate.Own
public import Soulgem.Theory.Gate.NoAtoms

/-! From the bytes of a file to the hypotheses of `truth` and `no_absurd`. -/

@[expose] public section

namespace Soulgem

open File (standardAxioms)

universe u

variable {Φ : Table}

variable {f : File}

theorem Passed.statement (hP : Passed f Φ) {c : Const} {d : RawDecl} {p : Option Tree}
    (h : .plain c d p ∈ f.safe) :
    c.name ∈ Φ.safe ∧ Φ.decl c.name = some d ∧ d.statement = some (c.params, c.type) := by
  obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp (File.mem_safe.mp h)
  exact ⟨hP.plain_safe h, (hP.plain h).1, Decl.infos_statement h1⟩

end Soulgem
