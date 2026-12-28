module

public import Soulgem.Rules.Connect.Lev

/-! The spelled block, closed, is the text of the file. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_put tm_put0 tm_apps)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {Y : Judgements Φ} {ps : List Name}

theorem ups_shift {d i : Nat} {σ : Nat → Term} (h : ¬ i < d) : upn d σ i = (σ (i - d)).shift d 0 := by simp [upn_eq, h]

theorem tm_agree {t : Tree} : ∀ {σ τ : Nat → Term}, (∀ i, t.reads i → σ i = τ i) → (tm ps t).subst σ = (tm ps t).subst τ := by
  have up {t : Tree} {σ τ : Nat → Term} (h : ∀ i, t.reads (i + 1) → σ i = τ i) : ∀ i, t.reads i → Term.up σ i = Term.up τ i := fun i hi => by
    cases i with
    | zero => rfl
    | succ i => simp only [Term.up, h i hi]
  induction t with
  | atom | sort | const => intros; rfl
  | lit => intros; rfl
  | bvar i => intro σ τ h; exact h i rfl
  | app f a h1 h2 => intro σ τ h; simp only [tm, Term.subst, h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr hi)]
  | lam A b h1 h2 | pi A b h1 h2 => intro σ τ h; simp only [tm, Term.subst, h1 fun i hi => h i (.inl hi), h2 (up fun i hi => h i (.inr hi))]
  | letE A v b h1 h2 h3 =>
    intro σ τ h
    simp only [tm, Term.subst, h1 fun i hi => h i (.inl hi), h2 fun i hi => h i (.inr (.inl hi)), h3 (up fun i hi => h i (.inr (.inr hi)))]
  | proj _ _ e h1 => intro σ τ h; simp only [tm, Term.subst, h1 h]

section
variable (H : Delivered Y D c r S F Ms Gs)
include H

theorem np_eq : r.nparams = S.params.length := H.facts.record.nparams

/-- Where family `p` comes from. -/
theorem fams_from {p : Nat} {f : Family} (h : (blockOf Φ r S F).fams[p]? = some f) :
    (∃ a e, (S.classes Φ r)[p]? = some (0, p) ∧ p < r.types.length ∧ f = famOf Φ r S F none a e p (0, p) ∧ f ∈ (blockOf Φ r S F).own) ∨
    ∃ g s J, (S.classes Φ r)[p]? = some (g + 1, s) ∧ r.types.length ≤ p ∧ S.insts[g]? = some J ∧ (S.nests Φ r)[g]? = some ⟨recordOf Φ r J.head, J.levels, J.params.map (·.put (ownPut r.typeNames r.params S.np) 0)⟩ ∧
      S.record Φ r (g + 1) = recordOf Φ r J.head ∧ s < (recordOf Φ r J.head).types.length ∧
      f = famOf Φ r S F (some (J.levels.map (lv r.params), J.params.map fun t => (tm r.params t).instMany (selves r S))) false false p (g + 1, s) ∧
      (blockOf Φ r S F).nested[p - r.types.length]? = some f := by
  have hl : (ownFams Φ r S F).length = r.types.length := by simp [ownFams]
  simp only [Block.fams, blockOf] at h
  by_cases hp : p < r.types.length
  · left
    rw [List.getElem?_append_left (hl ▸ hp)] at h
    have hm := List.mem_of_getElem? h
    simp only [ownFams, List.getElem?_mapIdx, List.getElem?_eq_getElem hp, Option.map_some, Option.some.injEq] at h
    exact ⟨_, _, classes_own hp, hp, h.symm, hm⟩
  · right
    rw [List.getElem?_append_right (by omega), hl] at h
    have hn := h
    simp only [nestedFams, List.getElem?_map, List.getElem?_drop, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at h
    obtain ⟨⟨g, s⟩, h1, h2⟩ := h
    rw [show r.types.length + (p - r.types.length) = p by omega] at h1
    obtain ⟨h3, h4, h5⟩ := DSkel.class_pos h1
    cases g with
    | zero =>
      have h4 : s < r.types.length := h4
      have : p = 0 + s := h5
      omega
    | succ g =>
      have hg : g < S.insts.length := h3
      have hJ := List.getElem?_eq_getElem hg
      have hr : S.record Φ r (g + 1) = recordOf Φ r S.insts[g].head := by simp [DSkel.record, hJ]
      refine ⟨g, s, _, h1, by omega, hJ, by simp [DSkel.nests, hJ], hr, hr ▸ h4, ?_, hn⟩
      rw [← h2]
      simp only [Function.comp_apply, Nat.add_sub_cancel, hJ, Option.map_some]
      congr 1; omega

theorem ownTypes_eq : (blockOf Φ r S F).ownTypes = selves r S := by
  refine List.ext_getElem? fun i => ?_
  simp only [Block.ownTypes, blockOf, ownFams, selves, List.getElem?_map, List.getElem?_mapIdx]
  cases h : r.types[i]? with
  | none => rfl
  | some t => simp [famOf, Family.at, DSkel.typeAt, DSkel.record, h, List.getD_eq_getElem?_getD]

theorem range_vars {n : Nat} : (List.range n).map (fun i => Term.var (n - 1 - i)) = vars n 0 := by
  refine List.ext_getElem (by simp [vars]) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp [vars]

theorem tm_ownApp {n : Name} : tm r.params (Tree.ownApp n r.params r.nparams r.nparams) = apps (.const n (Level.params r.params.length)) (vars S.params.length 0) := by
  rw [Tree.ownApp, tm_apps, tm, Port.params_of_nodup H.facts.names, List.map_map, np_eq H]
  congr 1
  exact range_vars H

theorem tm_ownPut {t : Tree} : tm r.params (t.put (ownPut r.typeNames r.params S.np) 0) = (tm r.params t).instMany (selves r S) := by
  rw [tm_put0, instMany]
  refine subst_congr fun i => ?_
  have hl : (selves r S).length = r.types.length := by simp [selves]
  have hn : r.typeNames.length = r.types.length := by simp [RawBlock.typeNames]
  unfold ownPut
  by_cases hi : i < r.types.length
  · rw [ite_eq_left (hn ▸ hi), show S.np = r.nparams from (np_eq H).symm, tm_ownApp H, List.getElem?_reverse (hl ▸ hi), hl, hn]
    have hj : r.types.length - 1 - i < r.types.length := by omega
    simp [selves, RawBlock.typeNames, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · rw [ite_eq_right (hn ▸ hi), List.getElem?_eq_none (by simp [hl]; omega), hn, hl]; rfl

/-- **A family at the block's arguments is the text for its variable.** -/
theorem at_eq {p : Nat} {f : Family} (h : (blockOf Φ r S F).fams[p]? = some f) :
    f.at (blockOf Φ r S F) f.name = tm r.params (S.standsFor Φ r (S.nests Φ r) p) := by
  rcases fams_from H h with ⟨a, e, h1, h2, rfl, -⟩ | ⟨g, s, J, h1, h2, h3, h4, h5, h6, rfl, -⟩
  · rw [DSkel.standsFor, h1]
    simp only [tm_ownApp H, famOf, Family.at, blockOf, List.length_map]
    simp [DSkel.typeAt, DSkel.record, RawBlock.typeNames, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · rw [DSkel.standsFor, h1]
    simp only [h4, Option.map_some, Option.getD_some, Nest.type, tm_apps, tm, famOf, Family.at, List.map_map]
    congr 1
    · simp [DSkel.typeAt, h5, RawBlock.typeNames, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h6]
    · exact List.map_congr_left fun t _ => (tm_ownPut H).symm

theorem close_eq {p : Nat} {t : Term} : (blockOf Φ r S F).close p t = t.subst (upn p fun i => tm r.params (S.flatPut F Φ r (S.nests Φ r) i)) := by
  unfold Block.close
  have hl := fams_length H
  refine subst_congr fun v => ?_
  simp only [upn_eq, hl]
  split
  · rfl
  · next hv =>
    unfold DSkel.flatPut
    by_cases h1 : v - p < F.own.length
    · obtain ⟨f, hf⟩ : ∃ f, (blockOf Φ r S F).fams[F.own.length - 1 - (v - p)]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hf]
      simp only [show v < p + F.own.length by omega, ite_true, h1, at_eq H hf]
    · rw [ite_eq_right h1]
      cases (blockOf Φ r S F).fams[F.own.length - 1 - (v - p)]? <;>
        simp only [show ¬ v < p + F.own.length by omega, ite_false, tm, Term.shift, Nat.not_lt_zero] <;> congr 1 <;> omega

/-- **A constructor of the spelled block, closed, is the closed text.** -/
theorem ctorType_eq {p i : Nat} {f : Family} {q : Soulgem.Ctor} {G : DCtor} (h : (blockOf Φ r S F).fams[p]? = some f) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) :
    (blockOf Φ r S F).ctorType f (ctorOf r F p i q G) = tm r.params ((F.ctorTree p G).put (S.flatPut F Φ r (S.nests Φ r)) 0) := by
  have hp : p < F.own.length := by rw [← fams_length H]; exact (List.getElem?_eq_some_iff.1 h).1
  have h4 := H.flatGroups.own
  obtain ⟨φ, h5, h6, h7, h7'⟩ := h4 p i G hG
  have hR := base_roles (F := F) (C := G) h6 (Nat.le_refl _)
  rw [tm_put0, DSkel.ctorTree, foldr_pis H, subst_pis]
  unfold Block.ctorType
  congr 1
  · refine List.ext_getElem? fun j => ?_
    simp only [Block.types, ctorOf, List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
    cases G.fields[j]? <;> simp [close_eq H]
  · simp only [List.length_map, tm_apps, tm, subst_apps, Term.subst, ctorOf, List.length_mapIdx, List.map_map]
    congr 1
    · rw [ups_shift (by omega), at_eq H h]
      congr 2
      rw [show G.fields.length + (F.own.length - 1 - p) - G.fields.length = F.own.length - 1 - p by omega, DSkel.flatPut, ite_eq_left (by omega)]
      congr 1; omega
    · refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply, lower]
      refine tm_agree fun v hv => ?_
      have := hR.free (P := RRole.Fixed) (fun _ h => h) (h7' t ht).2 v hv
      simp only [upn_eq]
      split
      · rfl
      · rw [DSkel.flatPut, ite_eq_right (by omega)]
        simp only [tm, Term.shift, Nat.not_lt_zero, ite_false]
        congr 1; omega

end

end Soulgem.Conn
