module

public import Soulgem.Theory.Blocks.BlockStd
public import Soulgem.Theory.Typing.Blocks

/-! The translation of blocks obeys the laws that the proofs ask, in each table whose blocks have no open variables. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table}

theorem theBlocks_eqTerm : EqTerm (theBlocks Φ) := by
  intro w η b i hi hη hb hd
  obtain ⟨ι, η', h1, _, h2, h3⟩ := w.builds.reads hi hd
  rw [hη] at h1
  cases h1
  have hn : (b.types[0]?).map (·.name) = some `Eq := h2.trans (congrArg some (h3 rfl rfl))
  have h4 : (η.formerTerm w.env 0 : Expr w.ζ 1 0) = qEq η (.param 0) := by
    refine (former_eq hb).trans (congrArg (fun e => Expr.lam _ (.lam _ (.lam _ e))) ?_)
    congr 1
    exact fin1_ext rfl
  refine (blockTerm_of (ι := Eq.sig) (Φ.names_nodup hd) (p := .type 0) hn _ η).trans ?_
  rw [← h4]
  rfl

theorem theBlocks_laws (hP : Φ.NoAtoms) : (theBlocks Φ).Laws where
  lawful := theBlocks_lawful
  std := theBlocks_std
  eqTerm := theBlocks_eqTerm
  types := theBlocks_types hP
  proj := theBlocks_proj
  iota := theBlocks_iota hP

theorem AllChecked.noAtoms {pf : Name → Option Tree} (h : AllChecked (theBlocks Φ) pf) : Φ.NoAtoms := by
  intro c b hd
  obtain ⟨hc, hS⟩ := h.derivable
  obtain ⟨ζ, E, pl, h1, h2⟩ := hS _ subset_rfl hc
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ((h2 c).mpr (Table.mem_safe.mpr ⟨_, Φ.mem_of_decl hd⟩))
  obtain ⟨_, _, _, h3, _⟩ := h1.builds.reads hi hd
  intro t ht
  simp only [RawBlock.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨m, hm, rfl⟩ | ⟨R, hR, u, hu, rfl⟩
  · obtain ⟨_, _, _, h4, _⟩ := h3.typed m hm
    exact closed_of_trClosed h4
  · obtain ⟨_, _, h5⟩ := h3.recs R hR
    obtain ⟨_, _, _, _, _, _, _, h6, _⟩ := h5.rules u hu
    exact closed_of_trClosed h6

theorem AllChecked.laws {pf : Name → Option Tree} (h : AllChecked (theBlocks Φ) pf) : (theBlocks Φ).Laws :=
  theBlocks_laws h.noAtoms

end Soulgem
