import Sgcheck.U.Walk
import Sgcheck.U.EtaT2

/-! # The plain block step of the walk (`PlainStepOwed`, `PlainStageOwed`)

A plain block adds its types, constructors and recursors as constants, then its ι rules and η rules (`plainGen`). With
`Kind.block b` in the table, each rule is a rule of that kind at its stage (`Kind.block.rule`), and the table
invariant `Inv0` extends step by step. Two refusals of the sweep are premises here: the block has no `etaRuleM` rule,
and no hidden-projection site (`piGen = []`). -/

namespace Sgcheck.U.Walk
open Lean Lean4Lean Soulgem Soulgem.Core Soulgem.Spec Soulgem.Nested Soulgem.BlockModel Soulgem.SpecK Lean4Lean.VEnv
  Lean4Lean.VEnv.Glued

theorem ordS_mono_rule {S S' : VEnv → VDefEq → Prop} (hS : ∀ E df, S E df → S' E df) {E : VEnv} (h : OrdS S E) :
    OrdS S' E := by
  induction h with
  | base => exact .base
  | const _ hci hadd ih => exact .const ih hci hadd
  | defeq _ hdf hr ih => exact .defeq ih hdf (hS _ _ hr)

theorem RuleAt.mono_tbl {tbl tbl' : List Kind} (hs : ∀ k ∈ tbl, k ∈ tbl') {E : VEnv} {df : VDefEq}
    (h : RuleAt tbl E df) : RuleAt tbl' E df := by
  rcases h with h | ⟨k, hk, hr⟩
  · exact .inl h
  · exact .inr ⟨k, hs k hk, hr⟩

/-- A constant fold whose items are typed at its start keeps the invariant. -/
theorem Inv0.addFold {tbl : List Kind} :
    ∀ (cs : List (Name × VConstant)) {env env' : VEnv}, Inv0 tbl env → (∀ x ∈ cs, x.2.WF env) →
      addFold env cs = some env' → Inv0 tbl env'
  | [], env, env', h, _, he => by
    have he' : (some env : Option VEnv) = some env' := he
    cases he'; exact h
  | x :: cs, env, env', h, hT, he => by
    rw [addFold_cons, Option.bind_eq_some_iff] at he
    obtain ⟨e1, h1, h2⟩ := he
    have h' := h.addConst (hT x (List.mem_cons_self ..)) h1
    exact Inv0.addFold cs h' (fun y hy => VEnv.IsType.mono (addConst_le h1) (hT y (List.mem_cons_of_mem _ hy))) h2

theorem lamTel_ne_const {n : Name} {ls : List VLevel} :
    ∀ (tel : List VExpr) (body : VExpr), (∀ m l, body ≠ .const m l) → Spec.lamTel tel body ≠ .const n ls
  | [], body, hb => fun h => hb n ls h
  | _ :: _, _, _ => nofun

/-- A rule of the kind `k` at its stage, typed there and not a delta row, extends the invariant. -/
theorem Inv0.addKindRule {tbl : List Kind} {env : VEnv} {df : VDefEq} {k : Kind} (hk : k ∈ tbl) (h : Inv0 tbl env)
    (hwf : df.WF env) (hr : k.rule env df) (hnd : ∀ c, ¬DeltaRow df c) : Inv0 tbl (env.addDefEq df) := by
  have hr' : RuleAt tbl env df := .inr ⟨k, hk, hr⟩
  refine ⟨h.ord.defeq hwf hr', ⟨h.ok.disj, h.ok.core, fun k' hk' c' hc' df' hdf' => ?_, fun df' hdf' => ?_, ?_,
    h.ok.dep_owner⟩, h.fresh, h.nolit, fun df' hdf' c' hrow => ?_, fun df' hdf' s => ?_⟩
  · rcases hdf' with rfl | hdf'
    · exact hnd c'
    · exact h.ok.noDelta k' hk' c' hc' df' hdf'
  · rcases hdf' with rfl | hdf'
    · exact fun c' hrow => (hnd c' hrow).elim
    · exact h.ok.coreNoDelta df' hdf'
  · intro df1 df2 c' h1 h2 r1 r2
    rcases h1 with rfl | h1
    · exact (hnd c' r1).elim
    · rcases h2 with rfl | h2
      · exact (hnd c' r2).elim
      · exact h.ok.deltaUniq df1 df2 c' h1 h2 r1 r2
  · rcases hdf' with rfl | hdf'
    · exact (hnd c' hrow).elim
    · exact h.delta df' hdf' c' hrow
  · rcases hdf' with rfl | hdf'
    · exact ⟨fun r => (hnd _ r).elim, fun r => (hnd _ r).elim⟩
    · exact h.lits df' hdf' s

/-- Adding a kind whose names are declared, fresh before the step, not literal, and carry no delta row. -/
theorem Inv0.addKind {tbl : List Kind} {env : VEnv} (h : Inv0 tbl env) (k : Kind) (hdeps : k.deps = [])
    (hdecl : ∀ c ∈ k.names, env.constants c ≠ none) (hcore : ∀ c ∈ k.names, c ∉ coreNames)
    (hnew : ∀ c ∈ k.names, ∀ k' ∈ tbl, c ∉ k'.names) (hlit : ∀ c ∈ k.names, IsLitNameG c = false)
    (hdelta : ∀ df, env.defeqs df → ∀ c ∈ k.names, ¬DeltaRow df c) : Inv0 (k :: tbl) env := by
  have hsub : ∀ k' ∈ tbl, k' ∈ k :: tbl := fun k' hk' => List.mem_cons_of_mem _ hk'
  refine ⟨ordS_mono_rule (fun E df hr => RuleAt.mono_tbl hsub hr) h.ord, ⟨?_, ?_, ?_, h.ok.coreNoDelta, h.ok.deltaUniq, ?_⟩,
    ?_, ?_, h.delta, h.lits⟩
  · intro k1 hk1 k2 hk2 c h1 h2
    rcases List.mem_cons.1 hk1 with rfl | hm1
    · rcases List.mem_cons.1 hk2 with rfl | hm2
      · rfl
      · exact (hnew c h1 k2 hm2 h2).elim
    · rcases List.mem_cons.1 hk2 with rfl | hm2
      · exact (hnew c h2 k1 hm1 h1).elim
      · exact h.ok.disj k1 hm1 k2 hm2 c h1 h2
  · intro k1 hk1 c hc
    rcases List.mem_cons.1 hk1 with rfl | hk1
    · exact hcore c hc
    · exact h.ok.core k1 hk1 c hc
  · intro k1 hk1 c hc df hdf
    rcases List.mem_cons.1 hk1 with rfl | hk1
    · exact hdelta df hdf c hc
    · exact h.ok.noDelta k1 hk1 c hc df hdf
  · intro k1 hk1 c hc
    rcases List.mem_cons.1 hk1 with rfl | hk1
    · rw [hdeps] at hc; cases hc
    · obtain ⟨k', hk', rest⟩ := h.ok.dep_owner k1 hk1 c hc
      exact ⟨k', hsub k' hk', rest⟩
  · intro k1 hk1 c hc
    rcases List.mem_cons.1 hk1 with rfl | hk1
    · exact hdecl c hc
    · exact h.fresh k1 hk1 c hc
  · intro k1 hk1 c hc
    rcases List.mem_cons.1 hk1 with rfl | hk1
    · exact hlit c hc
    · exact h.nolit k1 hk1 c hc


open Sgcheck.U in
theorem typed_append : ∀ {g1 g2 : List Gen} {e e'' : VEnv}, Typed e (g1 ++ g2) e'' →
    ∃ em, Typed e g1 em ∧ Typed em g2 e''
  | [], _, e, _, h => ⟨e, .nil, h⟩
  | _ :: g1, _, _, _, .const hwf hadd h => by
    obtain ⟨em, h1, h2⟩ := typed_append h
    exact ⟨em, .const hwf hadd h1, h2⟩
  | _ :: g1, _, _, _, .rule hwf h => by
    obtain ⟨em, h1, h2⟩ := typed_append h
    exact ⟨em, .rule hwf h1, h2⟩

open Sgcheck.U in
theorem typed_nil {e e' : VEnv} (h : Typed e [] e') : e' = e := by cases h; rfl

open Sgcheck.U in
theorem typed_consts_fold : ∀ (cs : List (Name × VConstant)) {e e' : VEnv}, Typed e (constGens cs) e' →
    addFold e cs = some e'
  | [], e, e', h => by cases h; rfl
  | x :: cs, e, e', h => by
    cases h with
    | const _ hadd h' => rw [addFold_cons, hadd]; exact typed_consts_fold cs h'

open Sgcheck.U in
theorem inv0_typed_consts {tbl : List Kind} : ∀ (gs : List Gen) {e e' : VEnv}, Typed e gs e' →
    (∀ g ∈ gs, ∃ n ci, g = Gen.const n ci) → Inv0 tbl e → Inv0 tbl e'
  | [], _, _, h, _, hI => by cases h; exact hI
  | _ :: gs, _, _, .const hwf hadd h, hc, hI =>
    inv0_typed_consts gs h (fun g hg => hc g (List.mem_cons_of_mem _ hg)) (hI.addConst hwf hadd)
  | _ :: gs, _, _, .rule _ _, hc, _ => by
    obtain ⟨n, ci, h⟩ := hc _ (List.mem_cons_self ..); cases h

open Sgcheck.U in
theorem typed_rules_eq : ∀ (ds : List VDefEq) {e e' : VEnv}, Typed e (ruleGens ds) e' →
    e' = ds.foldl VEnv.addDefEq e
  | [], e, e', h => by cases h; rfl
  | d :: ds, e, e', h => by
    cases h with
    | rule _ h' => exact typed_rules_eq ds h'

open Sgcheck.U in
theorem inv0_typed_rules {tbl : List Kind} {k : Kind} (hk : k ∈ tbl) {E0 : VEnv} :
    ∀ (ds : List VDefEq) {e e' : VEnv}, Typed e (ruleGens ds) e' → Inv0 tbl e → E0 ≤ e →
      (∀ df ∈ ds, ∀ E, E0 ≤ E → k.rule E df) → (∀ df ∈ ds, ∀ c, ¬DeltaRow df c) → Inv0 tbl e'
  | [], _, _, h, hI, _, _, _ => by cases h; exact hI
  | d :: ds, e, e', h, hI, hle, hr, hnd => by
    cases h with
    | rule hwf h' =>
      exact inv0_typed_rules hk ds h'
        (hI.addKindRule hk hwf (hr d (List.mem_cons_self ..) e hle) (hnd d (List.mem_cons_self ..)))
        (hle.trans addDefEq_le) (fun df hdf => hr df (List.mem_cons_of_mem _ hdf))
        (fun df hdf => hnd df (List.mem_cons_of_mem _ hdf))


section Block
variable {b : SBlock}


theorem iota_not_delta (d q : Nat) (c : Name) : ¬DeltaRow (b.iota d q) c := by
  intro h
  unfold DeltaRow SBlock.iota at h
  generalize b.rulePieces d q = p at h
  obtain ⟨fs, a, idxP, intro, rhs⟩ := p
  dsimp only [DeltaRow] at h
  refine lamTel_ne_const _ _ ?_ h
  intro m l h; cases h

theorem etaRuleS_not_delta {rS : VDefEq} {c : SCtor} (hc : b.etaCtor? = some c) (hS : b.etaRuleS = some rS) (n : Name) :
    ¬DeltaRow rS n := by
  intro h
  have h2 := SBlock.etaRuleS_eq hc
  rw [hS] at h2
  obtain rfl := Option.some.inj h2
  dsimp only [DeltaRow] at h
  refine lamTel_ne_const _ _ ?_ h
  intro m l h; cases h

theorem etaRule_not_delta {rO : VDefEq} {c : SCtor} (hc : b.etaCtor? = some c) (hO : b.etaRule = some rO) (n : Name) :
    ¬DeltaRow rO n := by
  intro h
  have h2 := etaRule_eq hc
  rw [hO] at h2
  obtain rfl := Option.some.inj h2
  dsimp only [DeltaRow] at h
  refine lamTel_ne_const _ _ ?_ h
  intro m l h; cases h

end Block


theorem prefix_append_cases {α : Type} {l a b : List α} (h : l <+: a ++ b) :
    (l <+: a ∧ l.length < a.length) ∨ ∃ t, l = a ++ t ∧ t <+: b := by
  obtain ⟨s, hs⟩ := h
  rcases List.append_eq_append_iff.1 hs with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · cases a' with
    | nil => exact .inr ⟨[], by simpa using h1.symm, by simp⟩
    | cons x a' =>
      refine .inl ⟨⟨x :: a', h1.symm⟩, ?_⟩
      rw [h1]; simp
  · exact .inr ⟨c', h1, ⟨s, h2.symm⟩⟩

theorem prefix_map {α β : Type} (f : α → β) {t : List β} {ds : List α} (h : t <+: ds.map f) :
    ∃ ds', ds' <+: ds ∧ t = ds'.map f := by
  have h1 := List.prefix_iff_eq_take.1 h
  exact ⟨ds.take t.length, List.take_prefix .., by rw [List.map_take, ← h1]⟩

/-- The η rules a plain step adds, with `etaRuleM` refused: none, or `rS` then `rO`. -/
theorem plainEtas_cases (tys : List InductiveType) {b : SBlock}
    (hM : (List.range b.ntypes).filterMap b.etaRuleM = []) :
    Soulgem.SpecK.Transfer.plainEtas tys b = [] ∨ ∃ c rS rO, b.etaCtor? = some c ∧ b.etaRuleS = some rS ∧ b.etaRule = some rO ∧
      Soulgem.SpecK.Transfer.plainEtas tys b = [rS, rO] := by
  unfold Soulgem.SpecK.Transfer.plainEtas
  split
  · exact .inl rfl
  · unfold SBlock.etaRules
    rw [hM]
    cases hc : b.etaCtor? with
    | none => left; simp [SBlock.etaRuleS, SBlock.etaRule, hc]
    | some c =>
      obtain ⟨rO, rS, hO, hS, -⟩ := SBlock.etaRuleS_shape (b := b) hc
      right
      exact ⟨c, rS, rO, rfl, hS, hO, by simp [hS, hO]⟩



/-- The block's iota rules are rules of its kind at every stage holding its constants. -/
theorem block_iota_rule {b : SBlock} {df : VDefEq} (hdf : df ∈ Soulgem.SpecK.Transfer.iotaList b) {E : VEnv}
    (hB : BlockAt b E) : (Kind.block b).rule E df := by
  obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 hdf
  obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hm
  exact .inr (.inr ⟨d, q, List.mem_range.1 hd, List.mem_range.1 hq', rfl, hB⟩)

theorem iota00_mem {b : SBlock} {c : SCtor} (hc : b.etaCtor? = some c) (e : VEnv) :
    (iotaFold b e).defeqs (b.iota 0 0) := by
  obtain ⟨t, ht, -, -, hcs, -⟩ := SBlock.etaCtor_facts hc
  exact iota_mem_iotaFold b e (d := 0) (q := 0) (by simp [SBlock.ntypes, ht]) (by simp [ht, hcs])


/-- Once the block's recursors are declared, its kind joins the table. -/
theorem block_kind_ok {tbl : List Kind} {env e₁ e₂ e₃ : VEnv} {b : SBlock} (hI : Inv0 tbl env)
    (h1 : addFold env (typeConsts b) = some e₁) (h2 : addFold e₁ (ctorConsts b) = some e₂)
    (h3 : addFold e₂ (recConsts b) = some e₃)
    (hlit : ∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1), IsLitNameG x = false)
    (hI3 : Inv0 tbl e₃) : Inv0 (Kind.block b :: tbl) e₃ := by
  obtain ⟨hf1, hd1, hl1, -, -, -⟩ := addFold_spec h1
  obtain ⟨hf2, hd2, hl2, -, -, -⟩ := addFold_spec h2
  obtain ⟨hf3, hd3, hl3, -, -, -⟩ := addFold_spec h3
  have hfresh : ∀ c ∈ (Kind.block b).names, env.constants c = none := by
    intro c hc
    rw [block_names] at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hf1 x hx
      · exact fresh_of_le hl1 (hf2 x hx)
    · exact fresh_of_le (hl1.trans hl2) (hf3 x hx)
  have hdecl : ∀ c ∈ (Kind.block b).names, e₃.constants c ≠ none := by
    intro c hc
    rw [block_names] at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · rw [(hl2.trans hl3).constants (addFold_get h1 hx)]; simp
      · rw [hl3.constants (addFold_get h2 hx)]; simp
    · rw [addFold_get h3 hx]; simp
  have hbase := hI.ord.base_le
  refine hI3.addKind _ rfl hdecl (fun c hc => (hI.free_of_fresh (hfresh c hc) hbase).1)
    (fun c hc => (hI.free_of_fresh (hfresh c hc) hbase).2) (fun c hc => ?_) (fun df hdf c hc hr => ?_)
  · apply hlit; rw [← block_names]; exact hc
  · rw [hd3, hd2, hd1] at hdf
    exact hdecl c hc |> fun _ => (hI.delta df hdf c hr) (hfresh c hc)


theorem mem_iotaList {b : SBlock} {df : VDefEq} (h : df ∈ Soulgem.SpecK.Transfer.iotaList b) :
    ∃ d q, d < b.ntypes ∧ q < (b.types[d]!).ctors.length ∧ df = b.iota d q := by
  obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
  exact ⟨d, q, List.mem_range.1 hd, List.mem_range.1 hq, rfl⟩

open Sgcheck.U in
/-- The η rules of a plain step, a prefix of `[rS, rO]`, extend the invariant. -/
theorem inv0_etas {tbl : List Kind} {b : SBlock} {c : SCtor} {rS rO : VDefEq} (hk : Kind.block b ∈ tbl)
    (hc : b.etaCtor? = some c) (hS : b.etaRuleS = some rS) (hO : b.etaRule = some rO) {em : VEnv}
    (hB : ∀ E, em ≤ E → BlockAt b E) (hi : em.defeqs (b.iota 0 0)) {ds : List VDefEq} (hpre : ds <+: [rS, rO])
    {e' : VEnv} (hT : Typed em (ruleGens ds) e') (hI : Inv0 tbl em) : Inv0 tbl e' := by
  have hrS : ∀ E, em ≤ E → (Kind.block b).rule E rS := fun E hE =>
    .inl ⟨hS, hB E hE, hE.2 hi⟩
  have hrO : ∀ E, em.addDefEq rS ≤ E → (Kind.block b).rule E rO := fun E hE =>
    .inr (.inl ⟨hO, hB E (addDefEq_le.trans hE), hE.2 (hi |> fun h => (Or.inr h : (em.addDefEq rS).defeqs _)),
      rS, hS, hE.2 (Or.inl rfl)⟩)
  obtain ⟨s, hs⟩ := hpre
  rcases ds with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · exact (typed_nil hT) ▸ hI
  · simp at hs
    obtain ⟨rfl, -⟩ := hs
    exact inv0_typed_rules hk (E0 := em) [x] hT hI .rfl (fun df hdf E hE => by simp at hdf; subst hdf; exact hrS E hE)
      (fun df hdf n => by simp at hdf; subst hdf; exact etaRuleS_not_delta hc hS n)
  · simp at hs
    obtain ⟨rfl, rfl, -⟩ := hs
    have hT' : Typed em (ruleGens [x] ++ ruleGens [y]) e' := hT
    obtain ⟨e5, hT1, hT2⟩ := typed_append hT'
    have hI5 := inv0_typed_rules hk (E0 := em) [x] hT1 hI .rfl (fun df hdf E hE => by simp at hdf; subst hdf; exact hrS E hE)
      (fun df hdf n => by simp at hdf; subst hdf; exact etaRuleS_not_delta hc hS n)
    have he5 := typed_rules_eq [x] hT1
    refine inv0_typed_rules hk [y] hT2 hI5 (E0 := e5) .rfl (fun df hdf E hE => by
      simp at hdf; subst hdf; rw [he5] at hE; exact hrO E hE)
      (fun df hdf n => by simp at hdf; subst hdf; exact etaRule_not_delta hc hO n)
  · simp at hs


open Sgcheck.U Soulgem.SpecK.Transfer in
/-- The plain step at every typed prefix of what it generates: the invariant, the block's kind once its recursors
are declared, and the step's environment `env'` once its ι rules are. -/
theorem plain_stage {tbl : List Kind} {env e₁ e₂ e₃ env' : VEnv} {b : SBlock} {tys : List InductiveType}
    (hI : Inv0 tbl env) (hwf : b.WF env) (h1 : b.withTypes env = some e₁)
    (h2 : addFold e₁ (ctorConsts b) = some e₂) (h3 : addFold e₂ (recConsts b) = some e₃)
    (hadd : b.add env = some env')
    (hlit : ∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1), IsLitNameG x = false)
    (hM : (List.range b.ntypes).filterMap b.etaRuleM = []) (hπ : piGen tys (RBlock.plain b) = [])
    {gs : List Gen} {envm : VEnv} (hp : gs <+: plainGen tys b) (hT : Typed e₂ gs envm) :
    ∃ tbl', (∀ k ∈ tbl, k ∈ tbl') ∧ Inv0 tbl' envm ∧
      (constGens (recConsts b) <+: gs → Kind.block b ∈ tbl') ∧
      (constGens (recConsts b) ++ ruleGens (iotaList b) <+: gs → env' ≤ envm) := by
  have h1' := h1
  rw [withTypes_eq] at h1'
  have hI1 : Inv0 tbl e₁ := by
    refine Inv0.addFold _ hI (fun x hx => ?_) h1'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (show x ∈ b.types.map _ from hx)
    obtain ⟨-, u, hu⟩ := hwf.types t ht
    exact ⟨u, hu.hasType.1⟩
  have hI2 : Inv0 tbl e₂ := by
    refine Inv0.addFold _ hI1 (fun x hx => ?_) h2
    obtain ⟨e₁', he₁, hct⟩ := hwf.ctors
    obtain rfl : e₁' = e₁ := Option.some.inj (he₁.symm.trans h1)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (show x ∈ b.ctors.map _ from hx)
    obtain ⟨t, ht, hct'⟩ := List.mem_flatMap.1 (show c ∈ b.types.flatMap (·.ctors) from hc)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
    exact (hct j hj c (by rw [getElem!_pos b.types j hj]; exact hct')).typed
  have henv' : env' = iotaFold b e₃ := by
    obtain ⟨a1, a2, a3, k1, k2, k3, hh⟩ := add_spec hadd
    obtain rfl : a1 = e₁ := Option.some.inj (k1.symm.trans h1)
    have e2 : a2 = e₂ := Option.some.inj (k2.symm.trans h2)
    subst e2
    have e3 : a3 = e₃ := Option.some.inj (k3.symm.trans h3)
    subst e3
    exact hh
  have hE : plainGen tys b = (constGens (recConsts b) ++ ruleGens (iotaList b)) ++ ruleGens (plainEtas tys b) := by
    unfold plainGen; rw [hπ]; simp
  rw [hE] at hp
  have hB : ∀ E, e₃ ≤ E → BlockAt b E := fun E hE => ⟨env, e₁, e₂, e₃, hwf, h1, h2, h3, hE⟩
  have hIota : ∀ {tbl' : List Kind}, Kind.block b ∈ tbl' → ∀ (ds : List VDefEq), ds <+: iotaList b →
      ∀ {e e' : VEnv}, e₃ ≤ e → Typed e (ruleGens ds) e' → Inv0 tbl' e → Inv0 tbl' e' := by
    intro tbl' hk ds hds e e' hle hT hI'
    exact inv0_typed_rules hk (E0 := e₃) ds hT hI' hle
      (fun df hdf E hE => by
        obtain ⟨d, q, hd, hq, rfl⟩ := mem_iotaList (hds.subset hdf)
        exact .inr (.inr ⟨d, q, hd, hq, rfl, hB E hE⟩))
      (fun df hdf n => by
        obtain ⟨d, q, -, -, rfl⟩ := mem_iotaList (hds.subset hdf)
        exact iota_not_delta d q n)
  rcases prefix_append_cases hp with ⟨hA, hlen⟩ | ⟨t, rfl, ht⟩
  · rcases prefix_append_cases hA with ⟨hA1, hlen1⟩ | ⟨t, rfl, ht⟩
    · refine ⟨tbl, fun _ h => h, inv0_typed_consts gs hT ?_ hI2, fun hh => ?_, fun hh => ?_⟩
      · intro g hg
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 (hA1.subset hg)
        exact ⟨_, _, rfl⟩
      · have := hh.length_le; omega
      · have := hh.length_le; simp only [List.length_append] at this; omega
    · obtain ⟨em, hT1, hT2⟩ := typed_append hT
      obtain rfl : em = e₃ := Option.some.inj ((typed_consts_fold _ hT1).symm.trans h3)
      have hI3 : Inv0 tbl em := inv0_typed_consts _ hT1 (fun g hg => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg; exact ⟨_, _, rfl⟩) hI2
      have hK := block_kind_ok hI h1' h2 h3 hlit hI3
      obtain ⟨ds, hds, rfl⟩ := prefix_map Gen.rule (show t <+: (iotaList b).map Gen.rule from ht)
      refine ⟨Kind.block b :: tbl, fun k hk => List.mem_cons_of_mem _ hk,
        hIota (List.mem_cons_self ..) ds hds .rfl hT2 hK, fun _ => List.mem_cons_self .., fun hh => ?_⟩
      have hh' := List.prefix_append_right_inj _ |>.1 hh
      have hl := (show ruleGens (iotaList b) <+: ds.map Gen.rule from hh').length_le
      simp only [ruleGens, List.length_map] at hl
      have hds' : ds = iotaList b := hds.eq_of_length (Nat.le_antisymm hds.length_le hl)
      subst hds'
      rw [henv', iotaFold_eq, typed_rules_eq _ hT2]
      exact .rfl
  · obtain ⟨em, hT1, hT2⟩ := typed_append hT
    obtain ⟨eA, hT1a, hT1b⟩ := typed_append hT1
    obtain rfl : eA = e₃ := Option.some.inj ((typed_consts_fold _ hT1a).symm.trans h3)
    have hI3 : Inv0 tbl eA := inv0_typed_consts _ hT1a (fun g hg => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg; exact ⟨_, _, rfl⟩) hI2
    have hK := block_kind_ok hI h1' h2 h3 hlit hI3
    have hKm : Kind.block b ∈ Kind.block b :: tbl := List.mem_cons_self
    have hI4 : Inv0 (Kind.block b :: tbl) em := hIota hKm _ (List.prefix_refl _) .rfl hT1b hK
    have hem : em = env' := by
      rw [henv', iotaFold_eq]; exact typed_rules_eq _ hT1b
    have hle4 : env' ≤ em := hem ▸ .rfl
    have hsub : ∀ k ∈ tbl, k ∈ Kind.block b :: tbl := fun k hk => List.mem_cons_of_mem _ hk
    refine (?_ : ∃ tbl', (∀ k ∈ tbl, k ∈ tbl') ∧ Inv0 tbl' envm ∧ _ ∧ _) 
    refine ⟨Kind.block b :: tbl, hsub, ?_, fun _ => hKm, fun _ => hle4.trans (typed_le hT2)⟩
    rcases plainEtas_cases tys hM with hE0 | ⟨c, rS, rO, hc, hS, hO, hE2⟩
    · rw [hE0] at ht
      have : t = [] := List.prefix_nil.1 ht
      subst this
      exact (typed_nil hT2) ▸ hI4
    · rw [hE2] at ht
      obtain ⟨ds, hds, rfl⟩ := prefix_map Gen.rule (show t <+: [rS, rO].map Gen.rule from ht)
      refine inv0_etas hKm hc hS hO (em := em) (fun E hE => hB E ((typed_le hT1b).trans hE)) ?_ hds hT2 hI4
      rw [hem, henv']
      exact iota00_mem hc _


open Sgcheck.U Soulgem.SpecK.Transfer in
/-- What the sweep refuses so that `Kind.block` covers every rule a plain step adds: no `etaRuleM` rule (a
non-recursive block of two or more members with a one-constructor, index-free member) and no hidden-projection site
(`piGen = []`). Decidable. -/
def PlainRefused (tys : List InductiveType) (b : SBlock) : Prop :=
  (List.range b.ntypes).filterMap b.etaRuleM = [] ∧ piGen tys (RBlock.plain b) = []

open Sgcheck.U Soulgem.SpecK.Transfer in
/-- `PlainStepOwed`, proved under `PlainRefused`. -/
theorem plainStep_proved {tbl : List Kind} {E : List KDecl} {envP env env' envπ : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {n : Nat} {b : SBlock}
    (hA : AdmitsKT Sgcheck.U.baseU E envP rec) (hI : Inv0 tbl env)
    (hP : PlainPrem Sgcheck.U.baseU E envP env env' envπ rec lps nps tys recs n b)
    (hT : ∃ env₁ env₂, b.withTypes env = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧
      Typed env₂ (plainGen tys b) envπ)
    (hR : PlainRefused tys b) :
    ∃ tbl', (∀ k ∈ tbl, k ∈ tbl') ∧ Kind.block b ∈ tbl' ∧ Inv0 tbl' envπ ∧ env' ≤ envπ := by
  obtain ⟨-, -, hwf, hadd, -, -, -, -, -, hlit, -⟩ := hP
  obtain ⟨e₁, e₂, h1, h2, hTy⟩ := hT
  have hE : plainGen tys b = (constGens (recConsts b) ++ ruleGens (iotaList b)) ++ ruleGens (plainEtas tys b) := by
    unfold plainGen; rw [hR.2]; simp
  obtain ⟨em, hT1, -⟩ := typed_append (show Typed e₂ ((constGens (recConsts b) ++ ruleGens (iotaList b)) ++
    ruleGens (plainEtas tys b)) envπ by rw [← hE]; exact hTy)
  obtain ⟨e₃, hT1a, -⟩ := typed_append hT1
  have h3 := typed_consts_fold _ hT1a
  obtain ⟨tbl', hsub, hI', hK, hle⟩ := plain_stage hI hwf h1 h2 h3 hadd hlit hR.1 hR.2 (List.prefix_refl _) hTy
  refine ⟨tbl', hsub, hK ?_, hI', hle ?_⟩
  · rw [hE]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  · rw [hE]; exact List.prefix_append _ _

open Sgcheck.U Soulgem.SpecK.Transfer in
/-- `PlainStageOwed`, proved under `PlainRefused`. -/
theorem plainStage_proved {tbl : List Kind} {E : List KDecl} {envP env env' envπ env₁ env₂ envm : VEnv}
    {rec : List RBlock} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {n : Nat}
    {b : SBlock} {gs : List Gen}
    (hA : AdmitsKT Sgcheck.U.baseU E envP rec) (hI : Inv0 tbl env)
    (hP : PlainPrem Sgcheck.U.baseU E envP env env' envπ rec lps nps tys recs n b)
    (h1 : b.withTypes env = some env₁) (h2 : addFold env₁ (ctorConsts b) = some env₂)
    (hp : gs <+: plainGen tys b) (hT : Typed env₂ gs envm) (hR : PlainRefused tys b) :
    ∃ tbl', (∀ k ∈ tbl, k ∈ tbl') ∧ Inv0 tbl' envm := by
  obtain ⟨-, -, hwf, hadd, -, -, -, -, -, hlit, -⟩ := hP
  obtain ⟨a1, a2, a3, k1, k2, k3, -⟩ := add_spec hadd
  obtain rfl : a1 = env₁ := Option.some.inj (k1.symm.trans h1)
  obtain rfl : a2 = env₂ := Option.some.inj (k2.symm.trans h2)
  obtain ⟨tbl', hsub, hI', -, -⟩ := plain_stage hI hwf h1 h2 k3 hadd hlit hR.1 hR.2 hp hT
  exact ⟨tbl', hsub, hI'⟩

#print axioms plainStep_proved
#print axioms plainStage_proved

end Sgcheck.U.Walk
