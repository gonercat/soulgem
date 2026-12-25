module

public import Soulgem.Theory.Blocks.TheBlocks

/-! Every constant of a table has the type it states, in every world that declares it. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table}

def RawDecl.trees : RawDecl → List Tree
  | .axiom _ A | .opaque _ A | .thm _ A => [A]
  | .def _ A v => [A, v]
  | .block b => b.trees
  | .quot => []

structure Table.Proper (Φ : Table) : Prop where
  own : ∀ x ∈ Φ.lines, x.1 ∈ x.2.declares x.1
  atoms : ∀ x ∈ Φ.lines, ∀ t ∈ x.2.trees, t.atoms = ∅

namespace Table.Proper

variable (h : Φ.Proper)
include h

theorem noAtoms : Φ.NoAtoms := fun _ _ hd => h.atoms _ (Φ.mem_of_decl hd)

theorem laws : (theBlocks Φ).Laws := theBlocks_laws h.noAtoms

theorem home_plain {c : Name} {d : RawDecl} {x} (hd : Φ.decl (Φ.home c) = some d) (hs : d.statement = some x) :
    Φ.home c = c := by
  have h1 := Φ.mem_of_decl hd
  unfold Table.home at h1 ⊢
  cases h2 : Φ.lines.find? fun x => decide (c ∈ x.2.declares x.1) with
  | none => rfl
  | some y =>
    simp only [h2, Option.map_some, Option.getD_some] at h1 ⊢
    have h3 := List.mem_of_find?_eq_some h2
    have h4 : c ∈ y.2.declares y.1 := by simpa using List.find?_some h2
    rw [← Table.eq_of_shared Φ.nodup h1 h3 (RawDecl.own_of_statement hs _) (h.own y h3)] at h4
    cases d <;> simp_all [RawDecl.statement, RawDecl.declares]

theorem typed (c : Name) (ps : List Name) (A : Tree) (ls : List RawLevel) (ht : Φ.typeOf c = some (ps, A))
    (hl : ls.length = ps.length) : Typed (theBlocks Φ) (.const c ls) (A.instL ps ls) := by
  have plain {d : RawDecl} (hd : Φ.decl (Φ.home c) = some d) (hs : d.statement = some (ps, A)) (hA : A ∈ d.trees) :
      Typed (theBlocks Φ) (.const c ls) (A.instL ps ls) := by
    have hh := h.home_plain hd hs
    rw [hh] at hd
    exact const_typed h.laws.lawful hd hs (h.atoms _ (Φ.mem_of_decl hd) A hA) hl
  unfold Table.typeOf at ht
  split at ht
  · next b hd =>
    exact h.laws.types c _ ps A ls hd ⟨b, rfl⟩ (by rw [Table.typeOf, hd]; exact ht) hl
  · next hd =>
    refine quot_typed h.laws.eqTerm hd ?_ ht hl
    simp only [quotType] at ht
    simp only [quotNames]
    repeat' split at ht
    all_goals simp_all
  · next d _ _ hd =>
    refine plain hd ht ?_
    cases d <;> simp_all [RawDecl.statement, RawDecl.trees]
  · cases ht

end Table.Proper


end Soulgem
