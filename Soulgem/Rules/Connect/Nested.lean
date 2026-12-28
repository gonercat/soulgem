module

public import Soulgem.Rules.Connect.EqL
public import Soulgem.Rules.Connect.Respell
public import Soulgem.Rules.Connect.Recs

/-! A nested family of the spelled block is the container's type at the arguments of the occurrence. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_put0 tm_apps)

theorem subst_ext_var {t : Term} {as : List Term} : t.subst (pushes .var as) = t.instMany as := subst_congr fun _ => pushes_get

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {Y : Judgements Φ}

/-- Type `s` of the container `g`: its record, its block, its type in the first block of the program. -/
structure Place (E : LeanRules.Env) (Φ : Table) (D : Set Name) (r : RawBlock) (S : DSkel) (g s : Nat) (J : DInst) (b' : RawBlock) (B₀ : Block) (gF : Family) (t : IndType) (A : Tree) : Prop where
  decl : Φ.decl J.head = some (.block b')
  record : recordOf Φ r J.head = b'
  block : .induct B₀ ∈ E
  body : Body b' B₀
  type : b'.types[s]? = some t
  fam : B₀.own[s]? = some gF
  own : J.group.own[s]? = some A
  nparams : J.params.length = B₀.params.length
  nlevels : J.levels.length = B₀.univs
  spelt : (tm r.params A).EqUpToLevels (((B₀.famType gF).instL (J.levels.map (lv r.params))).instMany (J.params.map (tm r.params)))

theorem type_levels {b : RawBlock} (h : b.LevelsOK) {t : IndType} (ht : t ∈ b.types) : t.params.Nodup ∧ (b.rest t.type).levelsIn t.params := by
  have := h t.toConst (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht)))
  exact ⟨this.1, RawBlock.levelsIn_rest this.2⟩

theorem ctor_levels {b : RawBlock} (h : b.LevelsOK) {q : Soulgem.Ctor} (hq : q ∈ b.ctors) : q.params.Nodup ∧ (b.rest q.type).levelsIn q.params := by
  have := h q.toConst (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hq)))
  exact ⟨this.1, RawBlock.levelsIn_rest this.2⟩

theorem tm_args {ps : List Name} {Ds : List Tree} {t : Term} : t.subst (fun i => tm ps (argsAt Ds i)) = t.instMany (Ds.map (tm ps)) :=
  subst_congr fun i => by rw [Port.tm_argsAt]; simp

section
variable (T : Built Φ E D) (H : Delivered Y D c r S F Ms Gs)
include T H

theorem place {g s : Nat} {J : DInst} (hJ : S.insts[g]? = some J) (hs : s < (recordOf Φ r J.head).types.length) :
    ∃ b' B₀ gF t A, Place E Φ D r S g s J b' B₀ gF t A := by
  obtain ⟨h1, h2, -, h3⟩ := H.facts.groups.insts g J hJ
  obtain ⟨b', h4, h5, h6, h7, h8, -⟩ := h2.block
  have e : recordOf Φ r J.head = b' := by simp [recordOf, h4]
  rw [e] at hs
  obtain ⟨B₀, hB, B⟩ := T.blocks _ h1 b' h4
  have ht := List.getElem?_eq_getElem hs
  have hg := List.getElem?_eq_getElem (l := B₀.own) (i := s) (by rw [B.ntypes]; exact hs)
  have hA := List.getElem?_eq_getElem (l := J.group.own) (i := s) (by rw [← h6]; exact hs)
  refine ⟨b', B₀, _, _, _, h4, e, hB, B, ht, hg, hA, by rw [B.nparams, h5], by rw [B.univs, (h3 b' h4).1], ?_⟩
  obtain ⟨-, h9, h10⟩ := h8 s _ _ ht hA
  obtain ⟨nd, lin⟩ := type_levels B.levels (List.getElem_mem hs)
  obtain ⟨-, k2, k4⟩ := B.type s _ _ ht hg
  obtain ⟨x, l, hx⟩ := h7 _ (List.getElem_mem hs)
  have h11 : (b'.rest b'.types[s].type).cut b'.types[s].nindices = some (x, .sort l) := by
    rw [RawBlock.rest]
    cases hc : b'.types[s].type.cut b'.nparams with
    | none => rw [hc] at hx; cases hx
    | some y => rw [hc] at hx; exact hx
  have h12 := spelt_eqL (ps := r.params) h10
  simp only [RawLevel.subst_self, List.map_id', Tree.instL_self] at h12
  rw [tm_put0, Port.tm_instL (rest := []) (by rw [k2, ← B.univs.symm, (h3 b' h4).1]) lin, List.append_nil, tm_args] at h12
  exact eqL_trans (eqL_symm h12) (eqL_instMany (eqL_instL (eqL_symm (k4 ⟨x, l, h11⟩)) .rfl))

end

end Soulgem.Conn
