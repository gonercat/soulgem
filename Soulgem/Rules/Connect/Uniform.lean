module

public import Soulgem.Rules.Connect.Spelled

/-! The body of a block: its texts. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_put0)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {Y : Judgements Φ}

section
variable (H : Delivered Y D c r S F Ms Gs) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D)
include H hd hc

theorem names_far {t : Tree} (h : c ∉ t.consts Φ) : ∀ n ∈ r.typeNames, n ∉ t.names := fun n hn h1 => h (home_type hd hn ▸ Tree.names_consts h1)

theorem inst_consts {J : DInst} (hJ : J ∈ S.insts) : J.head ∈ D ∧ ∀ t ∈ J.params, c ∉ t.consts Φ := by
  obtain ⟨g, hg⟩ := List.getElem?_of_mem hJ
  obtain ⟨h1, h2, -⟩ := H.facts.groups.insts g J hg
  exact ⟨h1, fun t ht h => hc ((h2.has t ht).consts h)⟩

theorem own_ctor {s i : Nat} {t : IndType} {q : Soulgem.Ctor} (ht : r.types[s]? = some t) (hq : (r.ctorsOf t.name)[i]? = some q) :
    ∃ G, DGroup.ctor ⟨F.own, F.ctors⟩ s i = some G ∧ r.rest q.type = (F.ctorTree s G).put (S.flatPut F Φ r (S.nests Φ r)) 0 ∧ (S.ctorsAt Φ r (0, s))[i]? = some q := by
  have hs := (List.getElem?_eq_some_iff.1 ht).1
  have e : S.ctorsAt Φ r (0, s) = r.ctorsOf t.name := by simp [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht]
  obtain ⟨Cs, h1, h2⟩ := H.flat.nctors s _ (classes_own hs)
  have h3 : i < Cs.length := by rw [h2, e]; exact (List.getElem?_eq_some_iff.1 hq).1
  have hG : DGroup.ctor ⟨F.own, F.ctors⟩ s i = some Cs[i] := by simp [DGroup.ctor, h1, h3]
  exact ⟨_, hG, H.texts.own s i q _ hs (e ▸ hq) hG, e ▸ hq⟩

end

theorem rest_foldr {b : RawBlock} {As : List Tree} {R : Tree} (h : b.nparams = As.length) : b.rest (As.foldr .pi R) = R := by
  rw [RawBlock.rest, h, Tree.foldr_cut]; rfl

theorem body_ok (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (H : Delivered (rules Φ E) D c r S F Ms Gs)
    (hi : (∃ t ∈ r.types, t.predicative = true) → ¬ (blockOf Φ r S F).Impredicative) : Body r (blockOf Φ r S F) where
  univs := rfl
  nparams := by simp [blockOf, np_eq H]
  ntypes := by simp [blockOf, ownFams]
  type s t g ht hg := by
    have hs := (List.getElem?_eq_some_iff.1 ht).1
    have hg' := hg
    simp only [blockOf, ownFams, List.getElem?_mapIdx, ht, Option.map_some, Option.some.injEq] at hg'
    have hn : g.name = t.name := by rw [← hg']; simp [famOf, DSkel.typeAt, DSkel.record, ht]
    obtain ⟨hp, R, ⟨Ds, h1, h2, -⟩, h3, h4⟩ := H.facts.record.type s t ht
    have hR : r.rest t.type = R := by rw [h1]; exact rest_foldr (by rw [np_eq H, h2, List.length_map])
    refine ⟨hn, by rw [hp]; rfl, fun ⟨x, l, h5⟩ => ?_⟩
    rcases h4 with h4 | ⟨A, ix, l', h4, h6, -, -, -, -, h7⟩
    · have hf : (blockOf Φ r S F).fams[s]? = some g := by
        rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hg).1]; exact hg
      obtain ⟨A, h6, h7⟩ := famType_eq H hf
      rw [H.flat.own s hs, h4] at h6
      cases h6
      rw [h7, hR, hp]; exact LeanRules.Term.eqUp_refl
    · rw [hR, H.facts.nindices s t ix ht h6] at h5
      exact absurd h5 (h7.1 x l)
  nctors s t g ht hg := by
    simp only [blockOf, ownFams, List.getElem?_mapIdx, ht, Option.map_some, Option.some.injEq] at hg
    rw [← hg]; simp [famOf, DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht]
  ctor s i t g q C ht hg hq hC := by
    obtain ⟨G, h1, h2, h3⟩ := own_ctor H hd hc ht hq
    have hf : (blockOf Φ r S F).fams[s]? = some g := by
      rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hg).1]; exact hg
    simp only [blockOf, ownFams, List.getElem?_mapIdx, ht, Option.map_some, Option.some.injEq] at hg
    have e : C = ctorOf r F s i q G := by
      rw [← hg] at hC
      simp only [famOf, List.getElem?_mapIdx, h3, Option.map_some, h1, Option.getD_some, Option.some.injEq] at hC
      exact hC.symm
    refine ⟨by rw [e]; rfl, ?_⟩
    rw [e, ctorType_eq H hf h1, h2, (H.facts.record.ctor s t i q ht hq).1]
    exact LeanRules.Term.eqUp_refl
  levels := H.levels
  uniform s t ht q hq := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    exact (H.facts.record.ctor s t i q ht hi).1
  predicative := hi

end Soulgem.Conn
