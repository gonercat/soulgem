module

public import Soulgem.Rules.Connect.Reach

/-! The declared types and the containers of the block that the program shows. -/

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

theorem own_plain (hE : Env.WF o E) {B : Block} (hB : .induct B ∈ E) {g : Family} (hg : g ∈ B.own) : g.outer = none :=
  have ⟨_, _, _, h⟩ := wf_ok hE hB; h.own g hg

section
variable {Y : Judgements Φ} (H : Delivered Y D c r S F Ms Gs)
include H

theorem own_names : (blockOf Φ r S F).names = r.typeNames := by
  refine List.ext_getElem? fun s => ?_
  grind [names, blockOf, ownFams, RawBlock.typeNames, famOf, DSkel.typeAt, DSkel.record]

theorem nonempty_ok : (blockOf Φ r S F).own ≠ [] := by
  obtain ⟨t, _, h, -⟩ := H.facts.record.first
  intro h1
  simp_all [blockOf, ownFams]

end

/-- Each nested family is a type of a container. -/
theorem Seen.nested {Ht : Name → Nat} {M : Nat} (Q : Seen Φ Ht M E D c r S F Ms Gs) {i : Nat} {f : Family} (hf : (blockOf Φ r S F).nested[i]? = some f) :
    ∃ ls Ds B₀ g, f.outer = some (ls, Ds.map (·.instMany (blockOf Φ r S F).ownTypes)) ∧ Own.InstWalk E (blockOf Φ r S F) ((blockOf Φ r S F).own.length + i) f ls Ds B₀ g := by
  have hl : (blockOf Φ r S F).own.length = r.types.length := by simp [blockOf, ownFams]
  have h1 : (blockOf Φ r S F).fams[(blockOf Φ r S F).own.length + i]? = some f := by
    rw [Block.fams, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hf]
  rcases fams_from Q.rules h1 with ⟨_, _, -, h2, -⟩ | ⟨g, s, J, h2, h3, hJ, -, h6, hs, h8, -⟩
  · omega
  obtain ⟨b', B₀, gF, t, A, P⟩ := place Q.built Q.rules hJ hs
  have hn : f.name = gF.name := by
    rw [h8, (P.body.type s _ _ P.type P.fam).1]
    simp [famOf, DSkel.typeAt, h6, P.record, P.type]
  refine ⟨J.levels.map (lv r.params), J.params.map (tm r.params), B₀, gF, ?_, ?_⟩
  · rw [ownTypes_eq Q.rules, h8, List.map_map]; rfl
  · refine ⟨⟨P.block, List.mem_of_getElem? P.fam, hn.symm, by simp [P.nparams]⟩, fun X hX => ?_, inst_reads Q.rules Q.decl Q.new (List.mem_of_getElem? hJ), reached_block Q.rules h1 h2 hJ P,
      together_ok Q.rules h1 h2 hJ P, by rw [List.length_map, P.nlevels], own_plain Q.built.ok P.block (List.mem_of_getElem? P.fam), nest_indices Q.rules Q.built h1 h2 hJ P, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hX
      rw [own_names Q.rules]
      exact tm_clean Q.decl ((inst_consts Q.rules Q.decl Q.new (List.mem_of_getElem? hJ)).2 x hx)
    · have := nest_ctors Q.rules (h8 ▸ h1) h2 hJ P
      grind

theorem own_none : ∀ f ∈ (blockOf Φ r S F).own, f.outer = none := fun f hf => by
  obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 hf; rfl

theorem Seen.firstReached {Ht : Name → Nat} {M : Nat} (Q : Seen Φ Ht M E D c r S F Ms Gs) : Port.FirstReached (blockOf Φ r S F) := fun f hf =>
  have ⟨ls, _, B₀, _, h1, h2⟩ := Q.nested hf; ⟨ls, _, B₀, h1, h2.mentions (own_none (S := S)), h2.reached⟩

end Soulgem.Conn
