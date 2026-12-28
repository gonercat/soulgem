module

public import Soulgem.Rules.Connect.RecsOk

/-! **The block of the rules reads the record**: names, types, constructors, recursors and flags. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)
open Inj (J)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env} {X X' : Inj.Sig} {Con : Inj.TyD → Prop}

section
variable {Y : Judgements Φ} (H : Delivered Y D c r S F Ms Gs)
include H

end

section
variable (T : Built Φ E D) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (H : Delivered (within Φ X) D c r S F Ms Gs) (H' : Delivered (rules Φ E) D c r S F Ms Gs)
  (Z : Sits E X X' Con (blockOf Φ r S F)) (W : Stood X' (blockOf Φ r S F))
include T hd hc H H' Z W

theorem member_agree {m : Soulgem.Const} (hp : m.params = r.params) {d : LeanRules.Const} (hd' : d ∈ (Decl.induct (blockOf Φ r S F)).consts) (hu : d.univs = r.params.length)
    (h : Near X' r.params.length ([]) d.type (tm r.params m.type)) : SameIn X' m.params m.type d.type := by
  obtain ⟨_, ht⟩ := W.const d hd'
  rw [hu] at ht
  rw [SameIn, hp]
  exact ⟨_, Near.eq Z.ready h trivial ht⟩

/-- A stored type spells the parameters of the block, up to conversion. -/
theorem pars_near (le : X.Le X') {t rest : Tree} {t' : Term} (h : ParsAt (within Φ X) D r.params (selfLevels r.params) (S.params.map Prod.fst) t rest)
    (hs : ∀ A ∈ (blockOf Φ r S F).params, A.LScoped r.params.length) (hX : Near X' r.params.length (blockOf Φ r S F).params.reverse t' (tm r.params rest)) :
    Near X' r.params.length ([]) (pis (blockOf Φ r S F).params t') (tm r.params t) := by
  obtain ⟨Ds, rfl, h1, h2⟩ := h
  have hp : (blockOf Φ r S F).params = (S.params.map Prod.fst).map (tm r.params) := by simp [blockOf]
  rw [Port.tm_foldr .pi]
  refine near_pis (by rw [hp]; simpa using h1.symm) (fun i A A' hA hA' => ?_) (by simpa using hX)
  have hA₀ := hs A (List.mem_of_getElem? hA)
  rw [hp, List.getElem?_map, Option.map_eq_some_iff] at hA
  rw [List.getElem?_map, Option.map_eq_some_iff] at hA'
  obtain ⟨P, hP, rfl⟩ := hA
  obtain ⟨X', hX', rfl⟩ := hA'
  rcases (h2 i X' P hX' hP).2 with rfl | ⟨-, -, l, -, h3⟩
  · exact .refl hA₀
  · refine .conv ?_
    have h3 : Eqv X r.params.length (((S.params.map Prod.fst).take i).map (tm r.params)).reverse (tm r.params X') (tm r.params P) := h3
    rw [List.append_nil, hp, ← List.map_take]
    have hΓ := tel_take (Γ := ([])) trivial Z.params i
    rw [List.append_nil, hp, ← List.map_take] at hΓ
    exact Eqv.symm Z.ready hΓ (h3.imp fun _ h => h.mono le)

theorem member_reads {m : Soulgem.Const} (hm : m ∈ r.types.map (·.toConst) ++ r.ctors.map (·.toConst)) :
    ConstOf X' (blockOf Φ r S F) m := by
  have hsc : ∀ A ∈ (blockOf Φ r S F).params, A.LScoped r.params.length := fun A hA => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
    obtain ⟨_, h1⟩ := Inj.IsTel.get Z.params hi
    exact h1.levels.1
  have own {i : Nat} {t : IndType} (ht : r.types[i]? = some t) : ∃ f, (blockOf Φ r S F).own[i]? = some f ∧ (blockOf Φ r S F).fams[i]? = some f ∧ f.name = t.name ∧
      f.ctors.map (·.name) = (r.ctorsOf t.name).map (·.name) ∧ S.ctorsAt Φ r (0, i) = r.ctorsOf t.name := by
    have h1 : (blockOf Φ r S F).own[i]? = some (famOf Φ r S F none (projOf Φ r S F i t) (etaOf Φ r S F i t) i (0, i)) := by simp [blockOf, ownFams, ht]
    have h2 : S.ctorsAt Φ r (0, i) = r.ctorsOf t.name := by simp [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht]
    refine ⟨_, h1, ?_, by simp [famOf, DSkel.typeAt, DSkel.record, ht], ?_, h2⟩
    · rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1
    · simp only [famOf, h2]
      refine List.ext_getElem? fun j => ?_
      simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]; rfl
  rcases List.mem_append.1 hm with h | h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    obtain ⟨i, ht⟩ := List.getElem?_of_mem ht
    obtain ⟨f, h1, h2, h3, -⟩ := own ht
    obtain ⟨h4, R', h5, -, h6⟩ := H.facts.record.type i t ht
    have hi := (List.getElem?_eq_some_iff.1 ht).1
    have h7 : (⟨f.name, r.params.length, pis (blockOf Φ r S F).params ((blockOf Φ r S F).famType f)⟩ : LeanRules.Const) ∈ (Decl.induct (blockOf Φ r S F)).consts :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨f, List.mem_of_getElem? h1, rfl⟩))
    refine ⟨_, h7, h3, (congrArg List.length h4).symm, member_agree T hd hc H H' Z W h4 h7 rfl (pars_near T hd hc H H' Z W Z.le h5 hsc ?_)⟩
    obtain ⟨A, h8, h9⟩ := Conn.famType_eq H h2
    rw [h9]
    rw [H.flat.own i hi] at h8
    rcases h6 with h6 | ⟨A', ix, l, h6, -, -, -, -, h10, -⟩
    · cases h8.symm.trans h6
      exact .refl (Port.tm_lscoped (H.flatOwn _ (List.mem_of_getElem? ((H.flat.own i hi).trans h8))))
    · cases h8.symm.trans h6
      refine .conv ?_
      have h10 : Eqv X r.params.length ((S.params.map Prod.fst).map (tm r.params)).reverse (tm r.params R') (tm r.params A) := h10
      rw [show (blockOf Φ r S F).params = (S.params.map Prod.fst).map (tm r.params) by simp [blockOf]]
      have hΓ := Z.ctx
      rw [show (blockOf Φ r S F).params = (S.params.map Prod.fst).map (tm r.params) by simp [blockOf]] at hΓ
      exact Eqv.symm Z.ready hΓ (h10.imp fun _ h => h.mono Z.le)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    rw [H.grouped] at hq
    obtain ⟨t, ht, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨i, ht⟩ := List.getElem?_of_mem ht
    obtain ⟨j, hq⟩ := List.getElem?_of_mem hq
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := own ht
    have hi := (List.getElem?_eq_some_iff.1 ht).1
    obtain ⟨h6, h7, -⟩ := H.facts.record.ctor i t j q ht hq
    have h8 := congrArg (·[j]?) h4
    simp only [List.getElem?_map, hq, Option.map_some] at h8
    obtain ⟨C, hC, h9⟩ := Option.map_eq_some_iff.1 h8
    have h10 : (⟨C.name, r.params.length, pis (blockOf Φ r S F).params ((blockOf Φ r S F).ctorType f C)⟩ : LeanRules.Const) ∈ (Decl.induct (blockOf Φ r S F)).consts :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, List.mem_of_getElem? h1, List.mem_map.2 ⟨C, List.mem_of_getElem? hC, rfl⟩⟩))
    refine ⟨_, h10, h9, (congrArg List.length h6).symm, member_agree T hd hc H H' Z W h6 h10 rfl (pars_near T hd hc H H' Z W Z.le h7 hsc ?_)⟩
    have h11 := ctorText_block H' (classes_own hi) h2 (h5 ▸ hq) hC
    rw [ctorText_own H' hi (h5 ▸ List.mem_of_getElem? hq)] at h11
    have h12 := (ctor_levels H.levels (List.mem_filter.1 (List.mem_of_getElem? hq)).1).2
    rw [h6] at h12
    exact .lev h11 (Port.tm_lscoped h12)

/-- **Every constant of the record is one of the block of the rules.** -/
theorem members_read (U : Unfolds (.induct (blockOf Φ r S F) :: E) X')
    (cnt : ∀ {n : Nat} {e T : Term}, J X' n ([]) e e T → Cnt (.induct (blockOf Φ r S F) :: E) n e) {m : Soulgem.Const} (hm : m ∈ r.members) : ConstOf X' (blockOf Φ r S F) m := by
  rcases List.mem_append.1 hm with h | h
  · exact member_reads T hd hc H H' Z W h
  · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 h
    have ⟨_, _, h⟩ := rec_reads T hd hc H H' Z U cnt W hQ
    exact h.const

end

end Soulgem.Conn
