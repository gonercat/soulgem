module

public import Soulgem.Theory.Gate.Derived

/-! The table of a file finds exactly its lines: what follows from `File.Holds` alone. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {f : File}

abbrev File.proofs (f : File) (c : Name) : Option Tree := f.decls.findSome? (Decl.proof c)

theorem one_of_nodup {α β : Type} {g : α → List β} {l : List α} (h : (l.flatMap g).Nodup) {x y : α} {c : β}
    (hx : x ∈ l) (hy : y ∈ l) (h1 : c ∈ g x) (h2 : c ∈ g y) : x = y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨-, h3, h4⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd rfl (h4 c h1 c (List.mem_flatMap.mpr ⟨y, hy', h2⟩))
    · exact absurd rfl (h4 c h2 c (List.mem_flatMap.mpr ⟨_, hx', h1⟩))
    · exact ih h3 hx' hy'

namespace File.Holds

variable (hH : f.Holds Φ)
include hH

theorem own_name {c : Name} {r : RawDecl} (h : (c, r) ∈ Φ.lines) : c ∈ r.declares c := by
  obtain ⟨d, -, -, hL⟩ := hH.only c r h
  cases hL with
  | block _ _ _ _ _ h1 =>
    simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨_, List.mem_of_head? h1, rfl⟩)
  | quot => simp [RawDecl.declares, quotNames]
  | _ => simp [RawDecl.declares]

theorem decl_iff {c : Name} {r : RawDecl} : Φ.decl c = some r ↔ (c, r) ∈ Φ.lines := Table.decl_iff_of hH.own_name

theorem mem_declares {n : Name} {r : RawDecl} (h : Φ.decl (Φ.home n) = some r) : n ∈ r.declares (Φ.home n) :=
  Table.mem_declares_of hH.own_name h rfl

end File.Holds

end Soulgem
