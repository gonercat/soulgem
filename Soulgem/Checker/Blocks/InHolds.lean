module

public import Soulgem.Checker.Blocks.InPlace

@[expose] public section

namespace Soulgem

variable {Φ : Table} {D : Set Name} {ps qs : List Name} {ls : List RawLevel} {S : DSkel} {Δ : Cxt}

theorem Cxt.role_append_left {Ε : Cxt} {i : Nat} (h : i < Ε.length) : Cxt.role (Δ ++ Ε) i = Ε.role i := by
  rw [role, List.reverse_append, List.getElem?_append_left (by simpa using h), role]

theorem Cxt.role_append_right {Ε : Cxt} {i : Nat} (h : Ε.length ≤ i) : Cxt.role (Δ ++ Ε) i = Δ.role (i - Ε.length) := by
  rw [role, List.reverse_append, List.getElem?_append_right (by simpa using h), role, List.length_reverse]

theorem Cxt.role_mem {i : Nat} {ρ} (h : Δ.role i = some ρ) : ∃ x ∈ Δ, x.2 = ρ := by
  obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x, List.mem_reverse.mp (List.mem_of_getElem? h1), h2⟩

end Soulgem
