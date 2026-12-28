module

public import Soulgem.Rules.Connect.Reach

/-! What the program shows of a block is the walk that the rule asks for, up to the flags. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv)

variable {o : Bool}

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

theorem wf_ok (h : Env.WF o E) {B : Block} (hB : .induct B ∈ E) : ∃ E₀, Env.WF o E₀ ∧ (∀ d ∈ E₀, d ∈ E) ∧ Block.OK o E₀ B := by
  induction h with
  | nil => cases hB
  | @cons E d hE h _ ih =>
    rcases List.mem_cons.1 hB with rfl | hB
    · exact ⟨E, hE, fun d h => .tail _ h, h⟩
    · obtain ⟨E₀, h1, h2, h3⟩ := ih hB; exact ⟨E₀, h1, fun d h => .tail _ (h2 d h), h3⟩

theorem own_plain (K : Books E) {B : Block} (hB : .induct B ∈ E) {g : Family} (hg : g ∈ B.own) : g.outer = none :=
  have ⟨_, _, _, h⟩ := wf_ok K.wf.choose_spec hB; h.own g hg

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs) (T : Built Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D)
include H

theorem own_names : (blockOf Φ r S F).names = r.typeNames := by
  refine List.ext_getElem? fun s => ?_
  simp only [Block.names, blockOf, ownFams, RawBlock.typeNames, List.getElem?_map, List.getElem?_mapIdx]
  cases h : r.types[s]? with
  | none => rfl
  | some t => simp [famOf, DSkel.typeAt, DSkel.record, h, List.getD_eq_getElem?_getD]

theorem nonempty_ok : (blockOf Φ r S F).own ≠ [] := by
  obtain ⟨t, _, h, -⟩ := H.facts.record.first
  intro h1
  have : (blockOf Φ r S F).own.length = 0 := by rw [h1]; rfl
  simp only [blockOf, ownFams, List.length_mapIdx] at this
  rw [List.length_eq_zero_iff.1 this] at h
  cases h

include T hd hc in
theorem inst_walk {i : Nat} {f : Family} (hf : (blockOf Φ r S F).nested[i]? = some f) :
    ∃ ls Ds B₀ g, f.outer = some (ls, Ds.map (·.instMany (blockOf Φ r S F).ownTypes)) ∧ Own.InstWalk E (blockOf Φ r S F) ((blockOf Φ r S F).own.length + i) f ls Ds B₀ g := by
  have hl : (blockOf Φ r S F).own.length = r.types.length := by simp [blockOf, ownFams]
  have h1 : (blockOf Φ r S F).fams[(blockOf Φ r S F).own.length + i]? = some f := by
    rw [Block.fams, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hf]
  rcases fams_from H h1 with ⟨_, _, -, h2, -⟩ | ⟨g, s, J, h2, h3, hJ, -, h6, hs, h8, -⟩
  · omega
  obtain ⟨b', B₀, gF, t, A, P⟩ := place T H hJ hs
  have hn : f.name = gF.name := by
    rw [h8, (P.body.type s _ _ P.type P.fam).1]
    simp [famOf, DSkel.typeAt, h6, P.record, P.type]
  refine ⟨J.levels.map (lv r.params), J.params.map (tm r.params), B₀, gF, ?_, ?_⟩
  · rw [ownTypes_eq H, h8, List.map_map]; rfl
  · refine ⟨⟨P.block, List.mem_of_getElem? P.fam, hn.symm, by simp [P.nparams]⟩, fun X hX => ?_, inst_reads H hd hc (List.mem_of_getElem? hJ), reached_block H h1 h2 hJ P,
      together_ok H h1 h2 hJ P, by rw [List.length_map, P.nlevels], own_plain T.books P.block (List.mem_of_getElem? P.fam), hn ▸ nest_typed H T h1 h2 hJ P, nest_indices H T h1 h2 hJ P, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hX
      rw [own_names H]
      exact tm_clean hd ((inst_consts H hd hc (List.mem_of_getElem? hJ)).2 x hx)
    · have := nest_ctors H (h8 ▸ h1) h2 hJ P
      rw [← h8] at this
      exact this

include T hd hc in
/-- **The walk.** -/
theorem walk_of : Own.Walk E (blockOf Φ r S F) where
  level := Port.lv_scoped (level_in T.books H)
  params := tele_params H
  nonempty := nonempty_ok H
  indices _ hf := tele_indices H hf
  ctors _ _ hf _ hC := ctor_walk T H hf hC
  own f hf := by
    obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 hf; rfl
  nested _ _ hf := inst_walk H T hd hc hf

end

end Soulgem.Conn
