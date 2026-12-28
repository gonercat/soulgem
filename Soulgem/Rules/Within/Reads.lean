module

public import Soulgem.Rules.Within.Join
public import Soulgem.Rules.Within.Texts
public import Soulgem.Checker.Blocks.FlatMutual
public import Soulgem.Checker.Blocks.Delivered
public import Soulgem.Checker.Blocks.IsRec

/-! The block of the rules is what the record of the file states, in the words of the claim. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs)
include H

/-! ### The types and constructors -/

theorem params_ok : CtxOK E r.params.length (blockOf Φ r S F).params.reverse := by
  have := isTele_ctx .nil (tele_params H); rwa [List.append_nil] at this

theorem own_get {s : Nat} {t : IndType} (ht : r.types[s]? = some t) : (blockOf Φ r S F).own[s]? = some (famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s)) := by
  simp [blockOf, ownFams, ht]

theorem own_fams {s : Nat} {f : Family} (h : (blockOf Φ r S F).own[s]? = some f) : (blockOf Φ r S F).fams[s]? = some f := by
  rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem own_here {s : Nat} {t : IndType} (ht : r.types[s]? = some t) : S.typeAt Φ r (0, s) = t ∧ S.ctorsAt Φ r (0, s) = r.ctorsOf t.name := by
  simp [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht]

theorem rest_eq {s : Nat} {t : IndType} (ht : r.types[s]? = some t) (T : Built Φ E D) :
    LeanRules.SameType E r.params.length (blockOf Φ r S F).params.reverse (tm t.params (r.rest t.type)) ((blockOf Φ r S F).famType (famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s))) := by
  have hf := own_fams H (own_get H ht)
  have hs := (List.getElem?_eq_some_iff.1 ht).1
  obtain ⟨l, hl⟩ := fam_type H T (List.mem_of_getElem? hf)
  obtain ⟨A, h1, h2⟩ := famType_eq H hf
  rw [H.flat.own s hs] at h1
  obtain ⟨hp, R, ⟨Ds, e1, e2, -⟩, -, h4⟩ := H.facts.record.type s t ht
  have hR : r.rest t.type = R := by rw [e1]; exact rest_foldr (by rw [np_eq H, e2, List.length_map])
  have e : ((S.params.map Prod.fst).map (tm r.params)).reverse = (blockOf Φ r S F).params.reverse := by simp [blockOf]
  rw [hp, hR]
  rcases h4 with h4 | ⟨A', ix, l', h4, -, -, -, h5, h6, -⟩
  · cases h1.symm.trans h4
    rw [← h2]
    exact ⟨l, hl, hl, .refl hl⟩
  · cases h1.symm.trans h4
    simp only [rules, e, ← h2] at h5 h6
    exact ⟨l, .conv h5 (_root_.Laws.unique T.books T.regular T.inj (params_ok H) h5 hl h6), hl, h6⟩

/-- What every reading of the type of a family gives. -/
theorem flags_ok' (T : Built Φ E D) (hF : r.filled = r) (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (B : Body r (blockOf Φ r S F))
    {s : Nat} {t : IndType} {f : Family} (ht : r.types[s]? = some t) (hf : (blockOf Φ r S F).own[s]? = some f) : Soulgem.Own.ReadsType E r (blockOf Φ r S F) t f := by
  cases (own_get H ht).symm.trans hf
  refine ⟨?_, type_flags H T hd hc hF ht, rest_eq H ht T, fun g l h => (B.type s t _ ht hf).2.2 ?_⟩
  · obtain ⟨ix, h1, h2⟩ := H.flat.indices s (0, s) (classes_own (List.getElem?_eq_some_iff.1 ht).1)
    rw [(own_here H ht).1] at h2
    simp [famOf, List.getD_eq_getElem?_getD, h1, h2]
  · obtain ⟨⟨g', x⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨g, l, ?_⟩
    rw [RawBlock.rest, h1]; exact h2

theorem reads_ctor (hd : Φ.decl c = some (.block r)) (hc : c ∉ D) (B : Body r (blockOf Φ r S F)) {s i : Nat} {t : IndType} {f : Family} {k : Soulgem.Ctor} {C : LeanRules.Ctor} (ht : r.types[s]? = some t) (hf : (blockOf Φ r S F).own[s]? = some f)
    (hk : (r.ctorsOf t.name)[i]? = some k) (hC : f.ctors[i]? = some C) : Soulgem.Own.ReadsCtor r (blockOf Φ r S F) t f k C := by
  refine ⟨?_, ?_, (B.ctor s i t f k C ht hf hk hC).2⟩
  · cases (own_get H ht).symm.trans hf
    obtain ⟨G, hG, -, hk'⟩ := own_ctor H hd hc ht hk
    simp only [famOf, List.getElem?_mapIdx, hk', hG, Option.map_some, Option.some.injEq, Option.getD_some] at hC
    subst hC
    simp only [ctorOf, List.length_mapIdx]
    exact (H.flat.ctors s (0, s) i k G (classes_own (List.getElem?_eq_some_iff.1 ht).1) hk' hG).1.symm
  · obtain ⟨-, -, -, -, g, as, -, h⟩ := (H.records.record 0).ctor t (List.mem_of_getElem? ht) k (List.mem_of_getElem? hk)
    have h : (r.rest k.type).cut k.nfields = _ := h
    obtain ⟨-, ⟨Ds, e1, e2, -⟩, -⟩ := H.facts.record.ctor s t i k ht hk
    have hn : r.nparams = Ds.length := by rw [np_eq H, e2, List.length_map]
    obtain ⟨x₀, h0⟩ : ∃ x₀, k.type.cut r.nparams = some (x₀, r.rest k.type) :=
      ⟨_, (congrArg (·.cut r.nparams) e1).trans (by rw [hn]; exact Tree.foldr_cut ..)⟩
    obtain ⟨x, hx, -⟩ := Tree.cut_names h h0
    exact ⟨x, _, hx⟩

/-! ### The containers -/

theorem flat_at {names : List Name} {p : Nat} {f : Family} (h : ((blockOf Φ r S F).flat names).fams[p]? = some f) (hp : p < names.length) :
    f.at ((blockOf Φ r S F).flat names) f.name = tm r.params (Tree.ownApp (names.getD p .anonymous) r.params r.nparams r.nparams) := by
  simp only [Block.fams, Block.flat, List.append_nil, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨f, -, rfl⟩ := h
  rw [tm_ownApp H]
  simp [Family.at, Block.flat, blockOf]

theorem flat_close {names : List Name} (hn : names.length = F.own.length) {p : Nat} {t : Term} :
    ((blockOf Φ r S F).flat names).close p t = t.subst (upn p fun i => tm r.params (ownPut names r.params r.nparams i)) := by
  unfold Block.close
  have hl : ((blockOf Φ r S F).flat names).fams.length = F.own.length := by rw [← fams_length H]; simp [Block.fams, Block.flat]
  refine subst_congr fun v => ?_
  simp only [upn_eq, hl]
  split
  · rfl
  · next hv =>
    unfold ownPut
    rw [hn]
    by_cases h1 : v - p < F.own.length
    · obtain ⟨f, hf⟩ : ∃ f, ((blockOf Φ r S F).flat names).fams[F.own.length - 1 - (v - p)]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hf]
      simp only [show v < p + F.own.length by omega, ite_true, h1, flat_at H hf (by omega)]
    · rw [ite_eq_right h1]
      cases ((blockOf Φ r S F).flat names).fams[F.own.length - 1 - (v - p)]? <;>
        simp only [show ¬ v < p + F.own.length by omega, ite_false, tm, Term.shift, Nat.not_lt_zero] <;> congr 1 <;> omega

/-- A constructor, closed by the types' names, is the text closed by them. -/
theorem flat_ctorType {names : List Name} (hn : names.length = F.own.length) {p i : Nat} {f : Family} {q : Soulgem.Ctor} {G : DCtor}
    (h : ((blockOf Φ r S F).flat names).fams[p]? = some f) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) :
    ((blockOf Φ r S F).flat names).ctorType f (ctorOf r F p i q G) = tm r.params ((F.ctorTree p G).put (ownPut names r.params r.nparams) 0) := by
  have hl : ((blockOf Φ r S F).flat names).fams.length = F.own.length := by rw [← fams_length H]; simp [Block.fams, Block.flat]
  have hp : p < F.own.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 h).1
  have h4 := H.flatGroups.own
  obtain ⟨φ, h5, h6, h7, h7'⟩ := h4 p i G hG
  have hR := base_roles (F := F) (C := G) h6 (Nat.le_refl _)
  rw [tm_put0, DSkel.ctorTree, foldr_pis H, subst_pis]
  unfold Block.ctorType
  congr 1
  · refine List.ext_getElem? fun j => ?_
    simp only [Block.types, ctorOf, List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
    cases G.fields[j]? <;> simp [flat_close H hn]
  · simp only [List.length_map, tm_apps, tm, subst_apps, Term.subst, ctorOf, List.length_mapIdx, List.map_map]
    congr 1
    · rw [ups_shift (by omega), flat_at H h (hn ▸ hp)]
      congr 2
      rw [show G.fields.length + (F.own.length - 1 - p) - G.fields.length = F.own.length - 1 - p by omega, ownPut, ite_eq_left (by omega)]
      congr 2; omega
    · refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply, lower]
      refine tm_agree fun v hv => ?_
      have := hR.free (P := RRole.Fixed) (fun _ h => h) (h7' t ht).2 v hv
      simp only [upn_eq]
      split
      · rfl
      · rw [ownPut, ite_eq_right (by omega)]
        simp only [tm, Term.shift, Nat.not_lt_zero, ite_false]
        congr 1; omega

theorem nests_at : (blockOf Φ r S F).nested.map (fun f => f.at (blockOf Φ r S F) f.name) =
    ((S.nests Φ r).flatMap fun K => (List.range K.block.types.length).map K.type).map (tm r.params) := by
  obtain ⟨g, hgd⟩ : ∃ g : Nest → List Tree, g = fun K => (List.range K.block.types.length).map K.type := ⟨_, rfl⟩
  rw [← hgd]
  have hg : ∀ K, (g K).length = K.block.types.length := fun K => by simp [hgd]
  have h0 : (S.groups Φ r).flatMap g = g r.self ++ (S.nests Φ r).flatMap g := List.flatMap_cons ..
  have h1 : (g r.self).length = r.types.length := hg _
  have h2 : ((S.groups Φ r).flatMap g).length = (S.classes Φ r).length := by
    rw [← DSkel.first_last, DSkel.first, List.take_of_length_le (by simp [DSkel.groups, DSkel.nests]), List.length_flatMap]
    simp only [hg]
  have h3 := nested_length H
  have h4 := H.facts.nested
  rw [h0, List.length_append, h1] at h2
  refine List.ext_getElem (by simp only [List.length_map]; omega) fun i h5 h6 => ?_
  simp only [List.length_map] at h5 h6
  have hf : (blockOf Φ r S F).fams[r.types.length + i]? = some (blockOf Φ r S F).nested[i] := by
    have : (blockOf Φ r S F).own.length = r.types.length := by simp [blockOf, ownFams]
    rw [Block.fams, List.getElem?_append_right (by omega), this, Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem _
  rcases fams_from H hf with ⟨_, _, _, h, _⟩ | ⟨g', s, J, k1, -, k2, k3, k4, k5, -⟩
  · omega
  · rw [List.getElem_map, List.getElem_map, at_eq H hf, DSkel.standsFor, k1]
    simp only [k3, Option.map_some, Option.getD_some]
    congr 1
    have := DSkel.groups_flat g hg k1 (K := _) (show (S.groups Φ r)[g' + 1]? = _ from k3)
    rw [h0, List.getElem?_append_right (by omega), h1, Nat.add_sub_cancel_left, List.getElem?_eq_getElem h6] at this
    simp only [hgd, List.getElem?_map, List.getElem?_range k5, Option.map_some, Option.some.injEq] at this
    subst hgd
    exact this.symm

variable (hd : Φ.decl c = some (.block r))
include hd

theorem flat_ctors : let B' := (blockOf Φ r S F).flat ((r.unnestedTypes (S.nests Φ r)).map (·.1))
    B'.own.map (fun f => f.ctors.map (B'.ctorType f)) =
      (((List.range' 0 (Ms.length + 1)).flatMap (S.flatCtors Φ r F.ctorTrees)).map (·.map (·.put (ownPut (S.flatNames Φ r) r.params r.nparams) 0))).map (·.map (tm r.params)) := by
  have hS := H.facts
  intro B'
  have hn : (S.flatNames Φ r).length = F.own.length := hS.flatNames_length.trans H.flat.count.symm
  have e : B' = (blockOf Φ r S F).flat (S.flatNames Φ r) := by simp only [B', hS.names_unnested]
  clear_value B'
  subst e
  have hl : Ms.length = (S.nests Φ r).length := H.flat.marks.length_eq
  rw [hl]
  refine List.ext_getElem? fun p => ?_
  simp only [List.getElem?_map]
  cases h : (S.classes Φ r)[p]? with
  | none =>
    have h1 : ((blockOf Φ r S F).flat (S.flatNames Φ r)).own[p]? = none := by
      simp only [Block.flat, List.getElem?_mapIdx, Option.map_eq_none_iff, List.getElem?_eq_none_iff, fams_length H, H.flat.count]
      exact List.getElem?_eq_none_iff.1 h
    have h2 : ((List.range' 0 ((S.nests Φ r).length + 1)).flatMap (S.flatCtors Φ r F.ctorTrees))[p]? = none := by
      have e1 : List.range' 0 ((S.nests Φ r).length + 1) = List.range (S.insts.length + 1) := by rw [← List.range_eq_range']; simp [DSkel.nests]
      rw [List.getElem?_eq_none_iff] at h ⊢
      rw [e1, List.length_flatMap]
      rw [DSkel.classes, List.length_flatMap] at h
      simpa [DSkel.flatCtors] using h
    rw [h1, h2]; rfl
  | some k =>
    have hp := (List.getElem?_eq_some_iff.1 h).1
    obtain ⟨Cs, h1, h2⟩ := H.flat.nctors p k h
    rw [DSkel.flatCtors_get h]
    have hf := List.getElem?_eq_getElem (l := (blockOf Φ r S F).fams) (i := p) (by rw [fams_length H, H.flat.count]; exact hp)
    obtain ⟨k', o, a, e, h3, h4⟩ := fams_get H hf
    cases h.symm.trans h3
    have h5 : ((blockOf Φ r S F).flat (S.flatNames Φ r)).own[p]? = some { famOf Φ r S F o a e p k with name := (S.flatNames Φ r).getD p .anonymous, outer := none } := by
      simp only [Block.flat, List.getElem?_mapIdx, hf, h4, Option.map_some]
    have h6 : ((blockOf Φ r S F).flat (S.flatNames Φ r)).fams[p]? = some { famOf Φ r S F o a e p k with name := (S.flatNames Φ r).getD p .anonymous, outer := none } := by
      rw [← h5]; simp [Block.fams, Block.flat]
    rw [h5]
    simp only [Option.map_some, Option.some.injEq, famOf, DSkel.ctorTrees, List.getD_eq_getElem?_getD, h1, Option.getD_some, List.map_map]
    refine List.ext_getElem (by simp [h2]) fun i h7 h8 => ?_
    simp only [List.length_map, List.length_mapIdx] at h7 h8
    have hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some Cs[i] := by simp [DGroup.ctor, h1, h8]
    simp only [List.getElem_map, List.getElem_mapIdx, hG, Option.getD_some, Function.comp_apply]
    have := flat_ctorType H hn (q := (S.ctorsAt Φ r k)[i]) h6 hG
    simpa only [famOf, List.getD_eq_getElem?_getD] using this

theorem split_type (T : Built Φ E D) {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) :
    ∃ t, (r.unnestedTypes (S.nests Φ r))[p]? = some t ∧ LeanRules.SameType E r.params.length (blockOf Φ r S F).params.reverse (tm r.params t.2) ((blockOf Φ r S F).famType f) := by
  have hS := H.facts
  rcases fams_from H hf with ⟨a, e, h1, h2, rfl, -⟩ | ⟨g, s, J, h1, h2, h3, h4, h5, h6, -, -⟩
  · have ht := List.getElem?_eq_getElem h2
    refine ⟨_, DSkel.unnested_get hS.types_pos h1 (K := r.self) rfl ht, ?_⟩
    have := rest_eq H ht T
    rw [(H.facts.record.type p _ ht).1] at this
    dsimp only
    rw [Soulgem.self_rest (b := r) (((H.records.record 0).type _ (List.getElem_mem h2)).2)]
    exact this
  · have ht := List.getElem?_eq_getElem h6
    refine ⟨_, DSkel.unnested_get hS.types_pos h1 (K := _) (show (S.groups Φ r)[g + 1]? = _ from h4) ht, ?_⟩
    obtain ⟨b', B₀, gF, t', A, P⟩ := place T H h3 h6
    have ht' : (recordOf Φ r J.head).types[s]? = some t' := P.record ▸ P.type
    cases ht.symm.trans ht'
    have h7 := hS.group_type h3 h4 P.own ht
    obtain ⟨l, hl⟩ := fam_type H T (List.mem_of_getElem? hf)
    obtain ⟨A', h8, h9⟩ := famType_eq H hf
    cases h8.symm.trans (H.flat.types p g s J A h1 h3 P.own)
    have h10 := eqL_symm (spelt_eqL (ps := r.params) h7)
    rw [← h9] at h10
    have hm := List.mem_of_getElem? P.type
    have h11 := P.body.levels _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm)))
    have h12 := hS.group_levels h4 (t := ((recordOf Φ r J.head).types[s]).toConst) (by rw [show ((recordOf Φ r J.head).types[s]).toConst.params.length = _ from (P.body.type s _ gF P.type P.fam).2.1, P.body.univs]; dsimp only; rw [P.record]) h11.2
    obtain ⟨h13, h14⟩ := _root_.Main.levels_typed T.books.wf.choose_spec (params_ok H) hl h10 (Port.tm_lscoped h12)
    exact ⟨l, h13, hl, .symm h14⟩

/-- **The containers of the record are the nested families.** -/
theorem unnested_ok (T : Built Φ E D) {pl : Soulgem.Place} (h1 : ∀ a ∈ D, (pl a).isSome) (h2 : pl c = none) :
    Soulgem.Own.Unnested E r (blockOf Φ r S F) (Φ.recordAt pl) := by
  have hS := H.facts
  refine ⟨S.marked F Φ r Ms Gs, Ms, _, H.flat.marked_unmark hS hd, H.flat.unnests hS hd H.flatGroups h2 h1, ?_⟩
  rw [H.flat.nests_unmark hS fun J hJ k hk => ?_, H.flat.ctors_unmark hS hd H.flatGroups hS.record.fresh]
  · exact {
      nests := nests_at H
      types := fun p f hf => split_type H hd T hf
      ctors := flat_ctors H hd
      shown := fun p f hf C hC => openCtor_shown H T hf hC
      noK := fun K hK => by
        simp only [DSkel.nests, List.mem_map] at hK
        obtain ⟨J, hJ, rfl⟩ := hK
        exact H.noK J hJ }
  · have hr : recordOf Φ r J.head = k := by simp [recordOf, hk]
    refine congrArg (fun cs => { k with ctors := cs }) ((List.map_congr_left fun q hq => ?_).trans (List.map_id _))
    rw [Tree.unmarkRest_self _ fun hn => ?_, id]
    exact H.texts.old J hJ q (hr ▸ hq) (hS.mark_home hd ▸ Tree.names_consts hn)

end

/-! ### The constants and the recursors -/

theorem pis_types {n : Nat} {Y : Term} : ∀ {Δ : LeanRules.Tele} {Γ : Ctx}, IsType E n Γ (pis Δ Y) → IsTele E n Γ Δ ∧ IsType E n (Δ.reverse ++ Γ) Y
  | [], _, h => ⟨trivial, h⟩
  | A :: Δ, Γ, ⟨_, h⟩ => by
    obtain ⟨h1, h2⟩ := pi_inv' h rfl
    obtain ⟨h3, h4⟩ := pis_types (Δ := Δ) h2
    exact ⟨⟨h1, h3⟩, by simpa using h4⟩

theorem apps_type {n : Nat} {Γ : Ctx} {f : Term} : ∀ {as : List Term} {T : Term}, HasType E n Γ (apps f as) T → ∃ T', HasType E n Γ f T'
  | [], T, h => ⟨T, h⟩
  | a :: as, _, h => by
    obtain ⟨_, h⟩ := apps_type (as := as) h
    obtain ⟨_, _, h, -⟩ := app_ty h rfl
    exact ⟨_, h⟩

theorem args_type {n : Nat} {Γ : Ctx} {f : Term} : ∀ {as : List Term} {T : Term}, HasType E n Γ (apps f as) T → ∀ a ∈ as, ∃ A, HasType E n Γ a A
  | [], _, _ => nofun
  | a :: as, _, h => by
    refine List.forall_mem_cons.2 ⟨?_, args_type (as := as) h⟩
    obtain ⟨_, h⟩ := apps_type (as := as) h
    obtain ⟨_, _, -, h, -⟩ := app_ty h rfl
    exact ⟨_, h⟩

namespace Met
variable {H : Name → Nat} {V : LeanRules.Env} (Q : Met Φ H V c r S F Ms Gs)
include Q

theorem whole' : Books (.induct (blockOf Φ r S F) :: V) ∧ Regular (.induct (blockOf Φ r S F) :: V) ∧ Injective (.induct (blockOf Φ r S F) :: V) :=
  whole _ (.cons (d := .induct _) Q.kept.wf Q.fits.1 Q.names)

/-- A stored closed term is the term of the rules that it equals. -/
theorem same {ps : List Name} {s : Tree} {t A : Term} (h : SameIn (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) ps s t)
    (ht : Inj.J (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) ps.length ([]) t t A) :
    HasType (.induct (blockOf Φ r S F) :: V) ps.length ([]) (tm ps s) A ∧ HasType (.induct (blockOf Φ r S F) :: V) ps.length ([]) t A ∧
      DefEq (.induct (blockOf Φ r S F) :: V) ps.length ([]) (tm ps s) t := by
  have h1 := h.at_ Q.ready' (Γ := ([])) trivial ht
  have h2 := _root_.Main.back Q.ready'.cl Q.steps.keys ((Eqv.symm Q.ready' (Γ := ([])) trivial h).at_ Q.ready' (Γ := ([])) trivial (h.typed Q.ready' (Γ := ([])) trivial ht))
  exact ⟨h2.1, (_root_.Main.back Q.ready'.cl Q.steps.keys h1).1, h2.2⟩

theorem typed_member {m : Soulgem.Const} (hm : m ∈ r.members) : ∃ k ∈ (LeanRules.Decl.induct (blockOf Φ r S F)).consts, k.name = m.name ∧ k.univs = m.params.length ∧
    LeanRules.SameType (.induct (blockOf Φ r S F) :: V) k.univs ([]) (tm m.params m.type) k.type := by
  obtain ⟨d, h1, h2, h3, h4⟩ := Q.member hm
  obtain ⟨l, h5⟩ := Q.stood.const d h1
  refine ⟨d, h1, h2, h3, l, ?_⟩
  rw [h3] at h5 ⊢
  exact Q.same h4 h5

theorem fam_typed {j : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[j]? = some f) : ∃ A, HasType (.induct (blockOf Φ r S F) :: V) (blockOf Φ r S F).recUnivs (blockOf Φ r S F).recCtx
    ((blockOf Φ r S F).motiveFirst ((f.at (blockOf Φ r S F) f.name).shift ((blockOf Φ r S F).fams.length + (blockOf Φ r S F).minors.length) 0)) A := by
  obtain ⟨K, -, -⟩ := Q.whole'
  generalize hB : blockOf Φ r S F = B at *
  have hO : Block.OK Φ.version.legacy V B := hB ▸ Q.fits.1
  have hj := (List.getElem?_eq_some_iff.1 hf).1
  have h1 := fam_maps K (.head _) (fun d h => .tail _ h) hO ⟨.anonymous, ([]), ([])⟩ (B.fams.length - 1 - j) _ (by
    simp only [Block.ctorCtx, List.take_zero, List.map_nil, List.append_nil, List.reverse_append]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by simp; omega)]
    exact List.getElem?_eq_getElem (by simp; omega))
  simp only [TE.clo, show B.fams.length - 1 - (B.fams.length - 1 - j) = j by omega, hf, show B.fams.length - 1 - j < B.fams.length by omega, ite_true] at h1
  have hP : CtxOK (.induct B :: V) B.univs B.params.reverse := by
    have := isTele_ctx (E := .induct B :: V) .nil (isTele_mono (Sub.of fun d h => .tail _ h) hO.params); rwa [List.append_nil] at this
  have hu : ∀ l ∈ Level.params B.univs, l.Scoped B.recUnivs := fun l hl => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have := List.mem_range.1 hi
    simp only [Level.Scoped, Block.recUnivs]; split <;> omega
  have hC : CtxCnt (.induct B :: V) B.recUnivs B.params.reverse := fun A hA => by
    have := (ctxOK_cnt K.levels hP A hA).instL (by simp [Level.params]) hu; rwa [Port.instL_id] at this
  have h1 := hasType_instL (m := B.recUnivs) K.levels (by simp [Level.params]) hu (ctxOK_cnt K.levels hP) h1
  have id : (fun t : Term => t.instL (Level.params B.univs)) = _root_.id := funext fun _ => Port.instL_id
  rw [id, List.map_id, Port.instL_id, Port.instL_id] at h1
  have h2 := hasType_instL (m := B.recUnivs) K.levels TE.mL_len TE.mL_sc hC h1
  have ups : ∀ (Δ : Ctx) {Γ : Ctx} {e A : Term}, HasType (.induct B :: V) B.recUnivs Γ e A → HasType (.induct B :: V) B.recUnivs (Δ ++ Γ) (e.shift Δ.length 0) (A.shift Δ.length 0) := by
    intro Δ
    induction Δ with
    | nil => intro _ _ _ h; rw [List.length_nil, Term.shift_zero, Term.shift_zero]; exact h
    | cons C Δ ih =>
      intro _ _ _ h
      have := hasType_shift K.closed (B := C) (ih h)
      rwa [Inj.shift_shift (k := 0) (c := 0) (Nat.le_refl _) (Nat.zero_le _), Inj.shift_shift (k := 0) (c := 0) (Nat.le_refl _) (Nat.zero_le _)] at this
  have h3 := ups ((B.motives ++ B.minors).map B.motiveFirst).reverse h2
  refine ⟨_, (congr (congrArg (fun Γ t => HasType (.induct B :: V) B.recUnivs Γ t _) ?_) ?_).mp h3⟩
  · simp only [Block.recCtx, Block.recPrefix, List.append_assoc, List.map_append, List.reverse_append, List.map_reverse]
    congr 3; exact List.map_congr_left fun _ _ => TE.mL_first.symm
  · rw [TE.mL_first, instL_shift]; congr 1; simp [Block.motives, Nat.add_comm]

theorem major {R : Soulgem.Recursor} {j : Nat} {f : Family} (h : RecOf Φ (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) (blockOf Φ r S F) R j f) :
    Soulgem.Own.ReadsMajor (.induct (blockOf Φ r S F) :: V) (blockOf Φ r S F) f R := by
  obtain ⟨g, us, as, js, C, ws, ts, ls, ps, h1, h2, h3, rfl, h5, h6, ⟨h7, h8⟩, h9⟩ := h.major
  obtain ⟨K, Rg, Jn⟩ := Q.whole'
  obtain ⟨d, h10, -, -, -⟩ := h.type
  obtain ⟨l, h11⟩ := Q.stood.const d (List.mem_append_right _ (List.mem_of_getElem? h10))
  have h12 : IsType _ _ _ _ := ⟨l, (_root_.Main.back Q.ready'.cl Q.steps.keys h11).1⟩
  simp only [Block.recConsts, List.getElem?_mapIdx, h.fam, Option.map_some, Option.some.injEq] at h10
  subst h10
  have hp {Δ : LeanRules.Tele} {X : Term} : (blockOf Φ r S F).motiveFirst (pis Δ X) = pis (Δ.map (blockOf Φ r S F).motiveFirst) ((blockOf Φ r S F).motiveFirst X) := by
    induction Δ with
    | nil => rfl
    | cons A Δ ih =>
      rw [TE.mL_first] at ih ⊢
      rw [List.map_cons, TE.mL_first (t := A)]
      exact congrArg (Term.pi _) ih
  dsimp only at h12
  rw [List.append_assoc, pis_append, hp] at h12
  have hΓ := isTele_ctx .nil (pis_types h12).1
  rw [List.append_nil] at hΓ
  obtain ⟨A, hA⟩ := Q.fam_typed h.fam
  rw [h3] at hA
  have hc := ctxOK_cnt K.levels hΓ
  obtain ⟨h13, h14⟩ := Tree.levelsIn_args h9
  have lev : LevelsEquiv (us.map (lv R.params)) (ws.map (lv R.params)) := by
    obtain ⟨A', h15⟩ := apps_type hA
    have h16 := sim_respell Q.built.toBuilt Q.decl Q.new Q.rules h6 h13 (h.univs ▸ (hasType_cnt K.levels hc h15).1)
    simp only [tm] at h16
    generalize e : us.map (lv R.params) = x at h16 ⊢
    cases h16 with
    | refl => exact fun _ => rfl
    | const h _ => exact fun v => (h v).symm
  refine ⟨g, us, as, js, C, _, ps, h1, h2, h3, lev, ?_, fun i a p ha hp' => ?_⟩
  · have := congrArg List.length h5; simp only [List.length_map] at this; omega
  have hi := (List.getElem?_eq_some_iff.1 ha).1
  have ht : ts[i]? = some ts[i] := List.getElem?_eq_getElem (by omega)
  have h17 : tm R.params ts[i] = p.shift f.indices.length 0 := by
    have := congrArg (·[i]?) h5
    simpa only [List.getElem?_map, ht, hp', Option.map_some, Option.some.injEq] using this
  obtain ⟨A', h18⟩ := args_type hA _ (List.mem_of_getElem? hp')
  have h19 : Cnt (.induct (blockOf Φ r S F) :: V) R.params.length (tm R.params ts[i]) := by
    rw [h17, h.univs]; exact (hasType_cnt K.levels hc h18).1.shift
  have h20 := sim_respell Q.built.toBuilt Q.decl Q.new Q.rules (h8 i _ a ht ha) (h14 a (List.mem_of_getElem? ha)) h19
  rw [h17] at h20
  obtain ⟨t, h21, h22⟩ := h20.unshift
  rw [h.univs] at h22
  obtain ⟨h23, h24⟩ := respell_typed K.wf.choose_spec h22 hΓ h18
  exact ⟨t, by rw [h21, h.nums.2.2.2], A', h23, h18, .symm h24⟩

theorem reads_rec {R : Soulgem.Recursor} (hR : R ∈ r.recs) : ∃ j f, (blockOf Φ r S F).fams[j]? = some f ∧
    Soulgem.Own.ReadsRec (.induct (blockOf Φ r S F) :: V) (blockOf Φ r S F) j f R := by
  obtain ⟨j, f, h⟩ := Q.recursor hR
  refine ⟨j, f, h.fam, h.name.symm, h.nums.1, by rw [h.nums.2.1]; simp [Block.motives], by rw [h.nums.2.2.1]; simp [Block.minors], h.nums.2.2.2, h.univs, Q.major h, h.isK, h.count, fun i u hu => ?_⟩
  obtain ⟨q, C, e, h1, h2⟩ := h.rules i u hu
  have h3 : e.univs = R.params.length := by
    have := h2.eqn
    rw [Block.iotaEqns, List.getElem?_mapIdx, h2.ctor] at this
    cases this; exact h.univs.symm
  obtain ⟨A, h4⟩ := Q.stood.rhs e (List.mem_of_getElem? h2.eqn)
  refine ⟨q, C, e, h1, h2.ctor, h2.eqn, h2.cname.symm, h2.nfields, A, ?_⟩
  rw [h3] at h4 ⊢
  exact Q.same h2.rhs h4

/-- **The record of the file states the block of the rules.** -/
theorem reads (hv : ∀ t ∈ r.types, t.flags.version = Φ.version) {pl : Soulgem.Place}
    (h1 : ∀ a, Rules.Holds Φ V a → (pl a).isSome) (h2 : pl c = none) : Soulgem.Own.ReadsBlock (Φ.recordAt pl) V r (blockOf Φ r S F) := by
  have T := Q.built.toBuilt
  have R := Q.rules
  have B := Q.fits.2.1
  have hown : (blockOf Φ r S F).own.length = r.types.length := B.ntypes
  exact {
    names := block_names R
    univs := B.univs.symm
    nparams := B.nparams.symm
    ntypes := hown.symm
    nested := by rw [Block.fams, List.length_append, hown, nested_length R]
    isRec := R.facts.isRec
    params := fun t ht => by
      obtain ⟨t', P, h3, -, h4⟩ := R.facts.record.first
      cases ht.symm.trans h3
      refine ⟨tm r.params P, ?_⟩
      rw [(R.facts.record.type 0 t ht).1, h4, Port.tm_foldr .pi, List.map_map]; rfl
    types := fun s t f ht hf => ⟨flags_ok' R T Q.beside.file Q.decl Q.new B ht hf, (B.nctors s t f ht hf).symm,
      fun i k C hk hC => reads_ctor R Q.decl Q.new B ht hf hk hC⟩
    unnested := unnested_ok R Q.decl T h1 h2
    typed := fun m hm => Q.typed_member hm
    recs := fun R hR => Q.reads_rec hR
    eqName := fun h1 h2 => by
      obtain ⟨t, _, h3, h4, -⟩ := R.facts.record.first
      rw [List.head?_eq_getElem?, h3, Option.map_some, h4]
      exact congrArg some ((R.facts.eqName (Φ.home_of_declares Q.decl h1)).resolve_right (absurd h2))
    iff := fun e => by
      obtain ⟨t, _, h3, -⟩ := R.facts.record.first
      have h4 := hv t (List.mem_of_getElem? h3)
      obtain ⟨v, e⟩ := e
      have h5 : Φ.version = v := by rw [← h4]; subst e; cases h3; cases v <;> rfl
      obtain ⟨l, h6⟩ := fixed_iff R B T Q.decl Q.new (by rw [h5]; cases v <;> exact e)
      rw [h6]
      intro f hf C hC a ha
      simp only [Block.fams, iffBlock, List.append_nil, List.mem_singleton] at hf
      subst hf
      simp only [List.mem_singleton] at hC
      subst hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> rfl }

end Met

end Soulgem.Conn
