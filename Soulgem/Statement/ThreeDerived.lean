import Soulgem.Statement.ThreeText
import Soulgem.Theory.Blocks.ThreeFile
import Soulgem.Theory.Gate.Derived

/-! `three.ndjson`, from its bytes to `File.Derived`: a recursive type, two mutual ones and a nested one. -/

namespace Soulgem.Three

open File

theorem line {b : RawBlock} {c : Name} (h1 : ∀ t ∈ b.types, t.flags.version = .v320) (h2 : b.filled = b) (h4 : b.recs.map (·.name) = recNames (b.types.map (·.name)) b.nnested) (h3 : b.types.head?.map (·.name) = some c) :
    (decl b).Line .v320 c (.block b) := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h3
  exact .block h1 ⟨h2, h4⟩ (.refl _) (.refl _) (List.reverse_perm _).symm ht

theorem list_line : (decl listRaw).Line .v320 `Three.List (.block listRaw) := line (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
theorem tree_line : (decl treeRaw).Line .v320 `Three.Tree (.block treeRaw) := line (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
theorem rose_line : (decl roseRaw).Line .v320 `Three.Rose (.block roseRaw) := line (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

theorem holds_table : file.Holds table where
  version := by krfl
  once := by simp [file, decl, Decl.names, Decl.consts, listRaw, treeRaw, roseRaw]
  all d hd _ _ := by
    simp only [file, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨_, _, list_line, .head _⟩
    · exact ⟨_, _, tree_line, .tail _ (.head _)⟩
    · exact ⟨_, _, rose_line, .tail _ (.tail _ (.head _))⟩
  only c r h := by
    simp only [table, lines, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, .head _, by decide +kernel, list_line⟩
    · exact ⟨_, .tail _ (.head _), by decide +kernel, tree_line⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), by decide +kernel, rose_line⟩

theorem file_derived : file.Derived := by
  refine ⟨table, holds_table, (checked fun c hc => ?_).derivable⟩
  obtain ⟨d, hd⟩ := Table.mem_safe.mp hc
  simp only [table, lines, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
  rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> krfl

theorem three_from_bytes : ∃ f, Denotes (textBytes text) f ∧ f.Derived := ⟨_, file_denotes, file_derived⟩

end Soulgem.Three
