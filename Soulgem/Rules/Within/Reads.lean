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

theorem own_get {s : Nat} {t : IndType} (ht : r.types[s]? = some t) : (blockOf Φ r S F).own[s]? = some (famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s)) := by
  simp [blockOf, ownFams, ht]

theorem own_fams {s : Nat} {f : Family} (h : (blockOf Φ r S F).own[s]? = some f) : (blockOf Φ r S F).fams[s]? = some f := by
  rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem own_here {s : Nat} {t : IndType} (ht : r.types[s]? = some t) : S.typeAt Φ r (0, s) = t ∧ S.ctorsAt Φ r (0, s) = r.ctorsOf t.name := by
  simp [DSkel.ctorsAt, DSkel.typeAt, DSkel.record, ht]

omit H in
theorem rest_eq {Ht : Name → Nat} {M : Nat} (Q : Seen Φ Ht M E D c r S F Ms Gs) {s : Nat} {t : IndType} (ht : r.types[s]? = some t) :
    LeanRules.SameType E r.params.length (blockOf Φ r S F).params.reverse (tm t.params (r.rest t.type)) ((blockOf Φ r S F).famType (famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s))) := by
  have hf := own_fams Q.rules (own_get Q.rules ht)
  have hs := (List.getElem?_eq_some_iff.1 ht).1
  obtain ⟨l, hl⟩ := Q.famType (List.mem_of_getElem? hf)
  obtain ⟨A, h1, h2⟩ := famType_eq Q.rules hf
  rw [Q.rules.flat.own s hs] at h1
  obtain ⟨hp, R, ⟨Ds, e1, e2, -⟩, -, h4⟩ := Q.rules.facts.record.type s t ht
  have hR : r.rest t.type = R := by rw [e1]; exact rest_foldr (by rw [np_eq Q.rules, e2, List.length_map])
  have e : ((S.params.map Prod.fst).map (tm r.params)).reverse = (blockOf Φ r S F).params.reverse := by simp [blockOf]
  rw [hp, hR]
  rcases h4 with h4 | ⟨A', ix, l', h4, -, -, -, h5, h6, -⟩
  · cases h1.symm.trans h4
    rw [← h2]
    exact ⟨l, hl, hl, .refl hl⟩
  · cases h1.symm.trans h4
    simp only [rules, e, ← h2] at h5 h6
    exact ⟨l, .conv h5 (Q.built.ok.unique ((ctx_back Q.ready.cl (params_ctx Q.run))) h5 hl h6), hl, h6⟩

omit H in
/-- What every reading of the type of a family gives. -/
theorem flags_ok' {Ht : Name → Nat} {M : Nat} (Q : Seen Φ Ht M E D c r S F Ms Gs) (hF : r.filled = r) (B : Body r (blockOf Φ r S F))
    {s : Nat} {t : IndType} {f : Family} (ht : r.types[s]? = some t) (hf : (blockOf Φ r S F).own[s]? = some f) : Soulgem.Own.ReadsType E r (blockOf Φ r S F) t f := by
  cases (own_get Q.rules ht).symm.trans hf
  refine ⟨?_, type_flags Q hF ht, rest_eq Q ht, fun g l h => (B.type s t _ ht hf).2.2 ?_⟩
  · obtain ⟨ix, h1, h2⟩ := Q.rules.flat.indices s (0, s) (classes_own (List.getElem?_eq_some_iff.1 ht).1)
    rw [(own_here Q.rules ht).1] at h2
    simp [famOf, List.getD_eq_getElem?_getD, h1, h2]
  · obtain ⟨⟨g', x⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    grind [RawBlock.rest]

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

/-- A constructor, closed by the types' names, is the text closed by them. -/
theorem flat_ctorType {names : List Name} (hn : names.length = F.own.length) {p i : Nat} {f : Family} {q : Soulgem.Ctor} {G : DCtor}
    (h : ((blockOf Φ r S F).flat names).fams[p]? = some f) (hG : DGroup.ctor ⟨F.own, F.ctors⟩ p i = some G) :
    ((blockOf Φ r S F).flat names).ctorType f (ctorOf r F p i q G) = tm r.params ((F.ctorTree p G).put (ownPut names r.params r.nparams) 0) := by
  have hl : ((blockOf Φ r S F).flat names).fams.length = F.own.length := by rw [← fams_length H]; simp [Block.fams, Block.flat]
  refine ctorType_put H hl (fun i hi => by grind [ownPut]) (fun {p f} h => ?_) h hG
  have hp : p < names.length := by rw [hn, ← hl]; exact (List.getElem?_eq_some_iff.1 h).1
  rw [flat_at H h hp]
  grind [ownPut]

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
    grind [blockOf, ownFams, fams]
  rcases fams_from H hf with ⟨_, _, _, h, _⟩ | ⟨g', s, J, k1, -, k2, k3, k4, k5, -⟩
  · omega
  · rw [List.getElem_map, List.getElem_map, at_eq H hf, DSkel.standsFor, k1]
    simp only [k3, Option.map_some, Option.getD_some]
    congr 1
    have := DSkel.groups_flat g hg k1 (K := _) (show (S.groups Φ r)[g' + 1]? = _ from k3)
    grind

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
      simp_all [DSkel.classes, DSkel.flatCtors]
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
    grind [DGroup.ctor, flat_ctorType, famOf]

omit H hd in
theorem split_type {Ht : Name → Nat} {M : Nat} (Q : Seen Φ Ht M E D c r S F Ms Gs) {p : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[p]? = some f) :
    ∃ t, (r.unnestedTypes (S.nests Φ r))[p]? = some t ∧ LeanRules.SameType E r.params.length (blockOf Φ r S F).params.reverse (tm r.params t.2) ((blockOf Φ r S F).famType f) := by
  have hS := Q.rules.facts
  rcases fams_from Q.rules hf with ⟨a, e, h1, h2, rfl, -⟩ | ⟨g, s, J, h1, h2, h3, h4, h5, h6, -, -⟩
  · have ht := List.getElem?_eq_getElem h2
    refine ⟨_, DSkel.unnested_get hS.types_pos h1 (K := r.self) rfl ht, ?_⟩
    have := rest_eq Q ht
    rw [(Q.rules.facts.record.type p _ ht).1] at this
    dsimp only
    rw [Soulgem.self_rest (b := r) (((Q.rules.records.record 0).type _ (List.getElem_mem h2)).2)]
    exact this
  · have ht := List.getElem?_eq_getElem h6
    refine ⟨_, DSkel.unnested_get hS.types_pos h1 (K := _) (show (S.groups Φ r)[g + 1]? = _ from h4) ht, ?_⟩
    obtain ⟨b', B₀, gF, t', A, P⟩ := place Q.built Q.rules h3 h6
    have ht' : (recordOf Φ r J.head).types[s]? = some t' := P.record ▸ P.type
    cases ht.symm.trans ht'
    have h7 := hS.group_type h3 h4 P.own ht
    obtain ⟨l, hl⟩ := Q.famType (List.mem_of_getElem? hf)
    obtain ⟨A', h8, h9⟩ := famType_eq Q.rules hf
    cases h8.symm.trans (Q.rules.flat.types p g s J A h1 h3 P.own)
    have h10 := eqL_symm (spelt_eqL (ps := r.params) h7)
    rw [← h9] at h10
    have hm := List.mem_of_getElem? P.type
    have h11 := P.body.levels _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm)))
    have h12 := hS.group_levels h4 (t := ((recordOf Φ r J.head).types[s]).toConst) (by rw [show ((recordOf Φ r J.head).types[s]).toConst.params.length = _ from (P.body.type s _ gF P.type P.fam).2.1, P.body.univs]; dsimp only; rw [P.record]) h11.2
    obtain ⟨h13, h14⟩ := Q.built.ok.levels ((ctx_back Q.ready.cl (params_ctx Q.run))) hl h10 (Port.tm_lscoped h12)
    exact ⟨l, h13, hl, .symm h14⟩

omit H hd in
/-- **The containers of the record are the nested families.** -/
theorem unnested_ok {Ht : Name → Nat} {M : Nat} (Q : Seen Φ Ht M E D c r S F Ms Gs) {pl : Soulgem.Place} (h1 : ∀ a ∈ D, (pl a).isSome) (h2 : pl c = none) :
    Soulgem.Own.Unnested E r (blockOf Φ r S F) (Φ.recordAt pl) := by
  have hS := Q.rules.facts
  refine ⟨S.marked F Φ r Ms Gs, Ms, _, Q.rules.flat.marked_unmark hS Q.decl, Q.rules.flat.unnests hS Q.decl Q.rules.flatGroups h2 h1, ?_⟩
  rw [Q.rules.flat.nests_unmark hS fun J hJ k hk => ?_, Q.rules.flat.ctors_unmark hS Q.decl Q.rules.flatGroups hS.record.fresh]
  · exact {
      nests := nests_at Q.rules
      types := fun p f hf => split_type Q hf
      ctors := flat_ctors Q.rules Q.decl
      shown := fun p f hf C hC => openCtor_shown Q hf hC
      noK := fun K hK => by
        simp only [DSkel.nests, List.mem_map] at hK
        obtain ⟨J, hJ, rfl⟩ := hK
        exact Q.rules.noK J hJ }
  · have hr : recordOf Φ r J.head = k := by simp [recordOf, hk]
    refine congrArg (fun cs => { k with ctors := cs }) ((List.map_congr_left fun q hq => ?_).trans (List.map_id _))
    rw [Tree.unmarkRest_self _ fun hn => ?_, id]
    exact Q.rules.texts.old J hJ q (hr ▸ hq) (hS.mark_home Q.decl ▸ Tree.names_consts hn)

end

/-! ### The constants and the recursors -/

theorem pis_types {n : Nat} {Y : Term} : ∀ {Δ : LeanRules.Tele} {Γ : Ctx}, IsType E n Γ (pis Δ Y) → IsTele E n Γ Δ ∧ IsType E n (Δ.reverse ++ Γ) Y
  | [], _, h => ⟨trivial, h⟩
  | A :: Δ, Γ, ⟨_, h⟩ => by
    obtain ⟨h1, h2⟩ := pi_inv' h rfl
    obtain ⟨h3, h4⟩ := pis_types (Δ := Δ) h2
    exact ⟨⟨h1, h3⟩, by simpa using h4⟩

namespace Met
variable {H : Name → Nat} {V : LeanRules.Env} (Q : Met Φ H V c r S F Ms Gs)
include Q

theorem wf : Env.WF Φ.version.legacy (.induct (blockOf Φ r S F) :: V) := .cons (d := .induct _) Q.kept.wf Q.ok Q.names

/-- A stored closed term is the term of the rules that it equals. -/
theorem same {ps : List Name} {s : Tree} {t A : Term} (h : SameIn (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) ps s t)
    (ht : Inj.J (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) ps.length ([]) t t A) :
    HasType (.induct (blockOf Φ r S F) :: V) ps.length ([]) (tm ps s) A ∧ HasType (.induct (blockOf Φ r S F) :: V) ps.length ([]) t A ∧
      DefEq (.induct (blockOf Φ r S F) :: V) ps.length ([]) (tm ps s) t :=
  ((Eqv.symm Q.ready' (Γ := ([])) trivial h).at_ Q.ready' (Γ := ([])) trivial (h.typed Q.ready' (Γ := ([])) trivial ht)).back Q.ready'.cl

theorem typed_member {m : Soulgem.Const} (hm : m ∈ r.members) : ∃ k ∈ (LeanRules.Decl.induct (blockOf Φ r S F)).consts, k.name = m.name ∧ k.univs = m.params.length ∧
    LeanRules.SameType (.induct (blockOf Φ r S F) :: V) k.univs ([]) (tm m.params m.type) k.type := by
  obtain ⟨d, h1, h2, h3, h4⟩ := Q.member hm
  obtain ⟨l, h5⟩ := Q.stood.const d h1
  refine ⟨d, h1, h2, h3, l, ?_⟩
  grind [same]

theorem fam_typed {j : Nat} {f : Family} (hf : (blockOf Φ r S F).fams[j]? = some f) : ∃ A, HasType (.induct (blockOf Φ r S F) :: V) (blockOf Φ r S F).recUnivs (blockOf Φ r S F).recCtx
    ((blockOf Φ r S F).motiveFirst ((f.at (blockOf Φ r S F) f.name).shift ((blockOf Φ r S F).fams.length + (blockOf Φ r S F).minors.length) 0)) A := by
  have hW := Q.wf
  generalize hB : blockOf Φ r S F = B at *
  have hO : Block.OK Φ.version.legacy V B := hB ▸ Q.ok
  have hj := (List.getElem?_eq_some_iff.1 hf).1
  have h1 := fam_maps hW (.head _) (fun d h => .tail _ h) hO ⟨.anonymous, ([]), ([])⟩ (B.fams.length - 1 - j) _ (by
    simp only [Block.ctorCtx, List.take_zero, List.map_nil, List.append_nil, List.reverse_append]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by simp; omega)]
    exact List.getElem?_eq_getElem (by simp; omega))
  simp only [TE.clo, show B.fams.length - 1 - (B.fams.length - 1 - j) = j by omega, hf, show B.fams.length - 1 - j < B.fams.length by omega, ite_true] at h1
  have hP : CtxOK (.induct B :: V) B.univs B.params.reverse := by
    have := isTele_ctx (E := .induct B :: V) .nil (tele_up (Into.of fun d h => .tail _ h) hO.params); rwa [List.append_nil] at this
  have h1 := hasType_univs hW recUnivs_le hP h1
  have h2 := hW.instL (m := B.recUnivs) (ctxOK_univs hW recUnivs_le hP) TE.mL_len TE.mL_sc h1
  have ups : ∀ (Δ : Ctx) {Γ : Ctx} {e A : Term}, HasType (.induct B :: V) B.recUnivs Γ e A → HasType (.induct B :: V) B.recUnivs (Δ ++ Γ) (e.shift Δ.length 0) (A.shift Δ.length 0) := by
    intro Δ
    induction Δ with
    | nil => intro _ _ _ h; rw [List.length_nil, Term.shift_zero, Term.shift_zero]; exact h
    | cons C Δ ih =>
      intro _ _ _ h
      have := hasType_shift hW.closed.sig (B := C) (ih h)
      rwa [Inj.shift_shift (k := 0) (c := 0) (Nat.le_refl _) (Nat.zero_le _), Inj.shift_shift (k := 0) (c := 0) (Nat.le_refl _) (Nat.zero_le _)] at this
  have h3 := ups ((B.motives ++ B.minors).map B.motiveFirst).reverse h2
  refine ⟨_, (congr (congrArg (fun Γ t => HasType (.induct B :: V) B.recUnivs Γ t _) ?_) ?_).mp h3⟩
  · simp only [Block.recCtx, Block.recPrefix, List.append_assoc, List.map_append, List.reverse_append, List.map_reverse]
    congr 3; exact List.map_congr_left fun _ _ => TE.mL_first.symm
  · rw [TE.mL_first, instL_shift]; congr 1; simp [Block.motives, Nat.add_comm]

theorem major {R : Soulgem.Recursor} {j : Nat} {f : Family} (h : RecOf Φ (TE.sg H (H c + 2) (.induct (blockOf Φ r S F) :: V)) (blockOf Φ r S F) R j f) :
    Soulgem.Own.ReadsMajor (.induct (blockOf Φ r S F) :: V) (blockOf Φ r S F) f R := by
  obtain ⟨g, us, as, js, C, ws, ts, ls, ps, h1, h2, h3, rfl, h5, h6, ⟨h7, h8⟩, h9⟩ := h.major
  obtain ⟨d, h10, -, -, -⟩ := h.type
  obtain ⟨l, h11⟩ := Q.stood.const d (List.mem_append_right _ (List.mem_of_getElem? h10))
  have h12 : IsType _ _ _ _ := ⟨l, (h11.back Q.ready'.cl).1⟩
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
  obtain ⟨h13, h14⟩ := Tree.levelsIn_args h9
  have lev : LevelsEquiv (us.map (lv R.params)) (ws.map (lv R.params)) := by
    obtain ⟨⟨A', h15⟩, -⟩ := apps_type hA
    have h16 := sim_respell Q.built Q.decl Q.new Q.rules h6 h13 (h.univs ▸ (Q.wf.cnt hΓ h15).1)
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
  obtain ⟨A', h18⟩ := (apps_type hA).2 _ (List.mem_of_getElem? hp')
  have h19 : Cnt (.induct (blockOf Φ r S F) :: V) R.params.length (tm R.params ts[i]) := by
    rw [h17, h.univs]; exact (Q.wf.cnt hΓ h18).1.shift
  have h20 := sim_respell Q.built Q.decl Q.new Q.rules (h8 i _ a ht ha) (h14 a (List.mem_of_getElem? ha)) h19
  rw [h17] at h20
  obtain ⟨t, h21, h22⟩ := h20.unshift
  rw [h.univs] at h22
  obtain ⟨h23, h24⟩ := respell_typed Q.wf h22 hΓ h18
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
  have T := Q.built
  have R := Q.rules
  have B := Q.body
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
    types := fun s t f ht hf => ⟨flags_ok' Q.seen Q.beside.file B ht hf, (B.nctors s t f ht hf).symm,
      fun i k C hk hC => reads_ctor R Q.decl Q.new B ht hf hk hC⟩
    unnested := unnested_ok Q.seen h1 h2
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
      obtain ⟨l, h6⟩ := fixed_iff R B Q.seen (by rw [h5]; cases v <;> exact e)
      simp_all [fams, iffBlock] }

end Met

end Soulgem.Conn
