import Sgcheck.U.WalkPlain
import Sgcheck.U.NestedKindL
import Sgcheck.U.NestedContView

/-! # The nested block step of the walk (`NestedStepOwed`, `NestedStageOwed`)

A large or small nested block adds its user types, constructors and every restored recursor as constants, then the
restored ι rules (`nestedGen`; the sweep refuses certified typings and hidden projections, `NestedRefused`). With
`Kind.nested tr b nuser rec fams conts` in the table, `conts` the walk's plain blocks, each rule is a rule of that
kind at its stage. The kind's `deps` are the containers' names, owned by their `Kind.block`s (`dep_owner`); the
walk's name disjointness (`PlainDisj`) gives the one-owner facts. The facts that no premise of `AdmitsKT` gives come
from `NestedExtra` (`nestedAuxB`, the user view's constructor facts), asked of U by the sweep. -/

namespace Sgcheck.U.Walk
open Lean Lean4Lean Soulgem Soulgem.Core Soulgem.Spec Soulgem.Nested Soulgem.BlockModel Soulgem.SpecK Lean4Lean.VEnv
  Lean4Lean.VEnv.Glued Sgcheck.U

/-! ## Small lemmas -/

theorem addFold_append' (env : VEnv) (l1 l2 : List (Name × VConstant)) :
    addFold env (l1 ++ l2) = (addFold env l1).bind (fun e => addFold e l2) := by
  simp only [addFold, List.foldlM_append]
  rfl

/-- A fold over `l1 ++ l2` passes through the fold over `l1`. -/
theorem addFold_prefix {env e' : VEnv} {l1 l2 : List (Name × VConstant)} (h : addFold env (l1 ++ l2) = some e') :
    ∃ e1, addFold env l1 = some e1 ∧ e1 ≤ e' := by
  rw [addFold_append', Option.bind_eq_some_iff] at h
  obtain ⟨e1, h1, h2⟩ := h
  exact ⟨e1, h1, (addFold_spec h2).2.2.1⟩

theorem typed_consts_wf : ∀ {cs : List (Name × VConstant)} {e e' : VEnv}, Typed e (constGens cs) e' →
    ∀ x ∈ cs, x.2.WF e'
  | [], _, _, _, _, hx => nomatch hx
  | x :: cs, e, e', h, y, hy => by
    cases h with
    | const hwf hadd h' =>
      rcases List.mem_cons.1 hy with rfl | hy
      · exact VConstant.WF.mono ((typed_le h')) (VConstant.WF.mono (addConst_le hadd) hwf)
      · exact typed_consts_wf h' y hy


theorem getElem!_mem_types {b : SBlock} {j : Nat} (hj : j < b.ntypes) : b.types[j]! ∈ b.types := types_mem hj

/-- `BlockHas` from membership in the names of a block's types and constructors. -/
theorem blockHas_of_names {b : SBlock} {c : Name} (h : c ∈ (Kind.block b).names) : BlockHas b c := by
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
      exact .inl ⟨j, hj, by rw [getElem!_pos b.types j hj]⟩
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 h
      obtain ⟨t, ht, hc''⟩ := List.mem_flatMap.1 (show c' ∈ b.types.flatMap (·.ctors) from hc')
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
      exact .inr (.inl ⟨j, hj, c', by rw [getElem!_pos b.types j hj]; exact hc'', rfl⟩)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact .inr (.inr ⟨d, List.mem_range.1 hd, rfl⟩)

theorem restoredIota_not_delta (tr : Translated) (ar : List (Name × Name)) (b : SBlock) {d q : Nat}
    (hd : d < b.ntypes) (c : Name) : ¬DeltaRow (restoredIota tr ar b d q) c := by
  intro h
  rw [restoredIota_eq tr ar b hd] at h
  have hne : iotaTel b d q ≠ [] := by
    intro h'
    have := iotaTel_length b d q
    rw [h'] at this
    simp only [SBlock.pre, SBlock.ntypes] at this hd
    simp at this; omega
  have hlen : b.nparams ≤ (iotaTel b d q).length := by
    rw [iotaTel_length]; have := nparams_le_pre b; omega
  have hr := Translated.rtelP_length tr ar b.nparams (iotaTel b d q) hlen
  unfold DeltaRow at h
  generalize hq : tr.rtelP ar b.nparams (iotaTel b d q) = tel at h hr
  cases tel with
  | nil => exact hne (List.length_eq_zero_iff.1 hr.symm)
  | cons A As => simp [lamTelE] at h

/-- `Inv0.addKind` for a kind with dependencies: each is owned by a kind already in the table. -/
theorem Inv0.addKindDeps {tbl : List Kind} {env : VEnv} (h : Inv0 tbl env) (k : Kind)
    (hown : ∀ c ∈ k.deps, ∃ k' ∈ tbl, c ∈ k'.names ∧ (∀ K O ls, k.rows K O c ls = k'.rows K O c ls) ∧
      ∀ env, k.depEta env c ↔ k'.eta env c)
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
    · obtain ⟨k', hk', rest⟩ := hown c hc
      exact ⟨k', hsub k' hk', rest⟩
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


/-! ## The stage facts of a nested step -/

/-- The constants a nested step declares, in `addNested`'s order. -/
abbrev nCs (tr : Translated) (b : SBlock) (nu : Nat) : List (Name × VConstant) :=
  nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts tr b nu

section Stage
variable {tr : Translated} {b : SBlock} {nu : Nat} {rec : List RBlock} {env env₃ E : VEnv}

/-- The user view's constructor facts at a stage `E` that holds the step's constants. -/
theorem nestedUF (hext : NestedExtra tr b nu rec env) (hl : b.large = true)
    (hT : Typed env (constGens (nCs tr b nu)) env₃) (hle : env₃ ≤ E) :
    ∀ d q, d < nu → d < b.ntypes → q < (b.types[d]!).ctors.length →
      CtorFacts E (userView tr b nu (srtB b)) d q := by
  have hfold := typed_consts_fold _ hT
  obtain ⟨-, env₁, h1, hCF⟩ := hext hl
  obtain ⟨e2, h2, h2le⟩ := addFold_prefix hfold
  obtain ⟨e1, h3, h3le⟩ := addFold_prefix h2
  obtain rfl : e1 = env₁ := Option.some.inj (h3.symm.trans h1)
  exact fun d q hd hdb hq => (hCF d q hd hdb hq).mono ((h3le.trans h2le).trans hle)

/-- `NestedStage` at a stage `E` that holds the step's constants. -/
theorem nestedStage_of (hwb : b.WF env) (hext : NestedExtra tr b nu rec env) (hl : b.large = true)
    (hT : Typed env (constGens (nCs tr b nu)) env₃) (hle : env₃ ≤ E) : NestedStage tr b nu E := by
  have hfold := typed_consts_fold _ hT
  exact ⟨⟨env, hwb, (typed_le hT).trans hle⟩, ⟨srtB b, nestedUF hext hl hT hle⟩,
    fun x hx => ⟨hle.constants (addFold_get hfold hx), VConstant.WF.mono hle (typed_consts_wf hT x hx)⟩⟩

variable {tbl : List Kind}

/-- The kind's containers: the walk's plain blocks and the user views of its large nested blocks, `isPlain` the
plain ones. -/
abbrev nestedKind (tr : Translated) (b : SBlock) (nu : Nat) (rec : List RBlock) (fams : List Fam) : Kind :=
  Kind.nested tr b nu rec fams (allConts rec) (fun x => x ∈ plainConts rec)

/-- Every auxiliary member's rules have their container among the walk's containers. -/
theorem auxFacts_of (hI : Inv0 tbl env) (hW : WInv tbl rec env) (hwb : b.WF env)
    (hfresh : ∀ c ∈ nestedNames tr b nu, env.constants c = none) (hext : NestedExtra tr b nu rec env)
    (hl : b.large = true) (hAM : AuxMembers tr b nu = true) (hkeys : ∀ a ∈ tr.aux, a.key.ClosedN b.nparams)
    (hle : env ≤ E) : NestedAuxFacts tr b nu (allConts rec) E := by
  intro d q hu hdb hq
  obtain ⟨hAuxB, -⟩ := hext hl
  obtain ⟨bJ, hbJ, jJ, hL, hcl⟩ := nestedAuxB_sound hAuxB hu hdb
  have hq' : q < (bJ.types[jJ]!).ctors.length := hL.nq ▸ hq
  have hTh : BlockHas bJ (bJ.types[jJ]!).name := .inl ⟨jJ, hL.jj, rfl⟩
  have hCh : BlockHas bJ (iCtor bJ jJ q).name := .inr (.inl ⟨jJ, hL.jj, iCtor bJ jJ q, iCtor_mem hq', rfl⟩)
  have hlen : d - nu < tr.aux.length := by
    simp only [AuxMembers, beq_iff_eq] at hAM
    have := congrArg List.length hAM
    simp only [List.length_map, List.length_drop] at this
    simp only [SBlock.ntypes] at hdb
    omega
  have hCont : ContAt bJ E := by
    rcases List.mem_append.1 hbJ with hp | hn
    · obtain ⟨hp1, hp2⟩ := mem_plainConts hp
      exact ContAt.of_blockAt (blockAt_mono (hW.plain bJ hp1 hp2).2 hle)
    · obtain ⟨r, hr, hra, hrl, rfl⟩ := mem_nestedUserConts hn
      obtain ⟨-, hD1, hS1, hU1⟩ := hW.nested r hr hra hrl
      exact contAt_userView (srtB r.b) hD1 (hS1.mono hle) (fun d q hd hdb hq => (hU1 d q hd hdb hq).mono hle)
  refine ⟨bJ, jJ, hu, hbJ, hL, hcl q hq, hCont, ?_, ?_, ?_, ?_, ?_, ⟨env, hwb⟩⟩
  · have hmem : tr.aux[d - nu] ∈ tr.aux := List.getElem_mem hlen
    have e : (auxOf tr b nu d).key = b.sh (tr.aux[d - nu]'hlen).key := by
      simp only [auxOf, nestedTr]
      rw [getElem!_pos _ _ (by simpa using hlen)]
      simp
    rw [e]
    exact VExpr.ClosedN.instL (hkeys _ hmem)
  · intro hm; exact conts_declared hI hW bJ hbJ _ hTh (hfresh _ hm)
  · intro hm; exact conts_declared hI hW bJ hbJ _ hCh (hfresh _ hm)
  · exact fun b' hb' h => hW.disj.1 b' hb' bJ hbJ _ h hTh
  · exact fun b' hb' h => hW.disj.1 b' hb' bJ hbJ _ h hCh

end Stage


/-- A nested block's user view as a container: the rows of the nested kind at the view's names are the view's block
rows. -/
theorem nestedRows_userView_conts {tr : Translated} {b : SBlock} {nu : Nat} {conts : List SBlock} {K : Base}
    (hN : UNames b nu) (hu : nu ≤ b.ntypes) (hBN : BlockNames (userView tr b nu (srtB b))) {c : Name}
    (hc : c ∈ (userView tr b nu (srtB b)).types.map (·.name) ++ (userView tr b nu (srtB b)).ctors.map (·.name))
    (O : Oracle) (ls : List VLevel) :
    nestedRows tr b nu conts K O c ls = blockRows K [userView tr b nu (srtB b)] O c ls := by
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
    have hjn : j < nu := by
      have := userView_ntypes (tr := tr) (b := b) (nuser := nu) (srt := srtB b) hu
      simp only [SBlock.ntypes] at this; omega
    have hjb : j < b.ntypes := by omega
    have e : (userView tr b nu (srtB b)).types[j] = (userView tr b nu (srtB b)).types[j]! := by
      rw [getElem!_pos _ j hj]
    have hn : ((userView tr b nu (srtB b)).types[j]).name = (b.types[j]!).name := by
      rw [e, userView_type hjn hjb]
    rw [hn]
    have := nestedRows_userView_type (tr := tr) (conts := conts) (K := K) (srt := srtB b) hN hu hBN hjn hjb O ls
    rw [this, show ((userView tr b nu (srtB b)).types[j]!).name = (b.types[j]!).name by rw [userView_type hjn hjb]]
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 h
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.1 (show c' ∈ (userView tr b nu (srtB b)).types.flatMap (·.ctors) from hc')
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hct
    have hjn : j < nu := by
      have := userView_ntypes (tr := tr) (b := b) (nuser := nu) (srt := srtB b) hu
      simp only [SBlock.ntypes] at this; omega
    have hjb : j < b.ntypes := by omega
    have e : (userView tr b nu (srtB b)).types[j] = (userView tr b nu (srtB b)).types[j]! := by
      rw [getElem!_pos _ j hj]
    have hq' : q < (b.types[j]!).ctors.length := by
      have h2 : q < ((userView tr b nu (srtB b)).types[j]).ctors.length := hq
      rw [e, userView_type hjn hjb] at h2; simpa using h2
    have hqU : q < ((userView tr b nu (srtB b)).types[j]!).ctors.length := by rw [← e]; exact hq
    have hc2 : ((userView tr b nu (srtB b)).types[j]).ctors[q] = iCtor (userView tr b nu (srtB b)) j q := by
      unfold iCtor; rw [← e, getElem!_pos _ q (by rw [e]; exact hqU)]
    rw [hc2]
    have := nestedRows_userView_ctor (tr := tr) (conts := conts) (K := K) (srt := srtB b) hN hu hBN hjn hjb hq' O ls
    rw [← this, userView_iCtor hjn hjb hq']
    rfl

section Stage2
variable {tr : Translated} {b : SBlock} {nu : Nat} {rec : List RBlock} {env env₃ E : VEnv} {tbl : List Kind}

/-- The rules of a nested step are rules of `Kind.nested` at every stage holding the step's constants. -/
theorem nestedRule_stage (hwb : b.WF env) (hext : NestedExtra tr b nu rec env)
    (hD : NestedUserData tr b nu) (hfa : ∀ E, env₃ ≤ E → b.large = true → NestedAuxFacts tr b nu (allConts rec) E)
    (hT : Typed env (constGens (nCs tr b nu)) env₃) {fams : List Fam} {df : VDefEq}
    (hdf : df ∈ Soulgem.SpecK.Transfer.nestedIotas tr b nu) {E : VEnv} (hle : env₃ ≤ E) :
    (nestedKind tr b nu rec fams).rule E df := by
  by_cases hl : b.large = true
  · exact nestedLargeRule_addNested rec fams (allConts rec) hl hD (nestedStage_of hwb hext hl hT hle)
      (hfa E hle hl) hdf
  · have hl' : b.large = false := by simpa using hl
    exact nestedRule_addNested_prop rec fams (allConts rec) hl' ⟨env, hwb⟩ hdf

theorem blockHas_of_conts {c : Name} {b' : SBlock} (h : c ∈ b'.types.map (·.name) ++ b'.ctors.map (·.name)) :
    BlockHas b' c := blockHas_of_names (b := b') (List.mem_append_left _ h)

end Stage2

/-- The nested step at every typed prefix of what it generates: the invariant, with the step's kind once its constants
are declared. -/
theorem nested_stage {tbl : List Kind} {E : List KDecl} {envP env env' envπ envm : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {n : Nat} {ud : UDecl} {b : SBlock}
    {tr : Translated} {fams : List Fam} {gs : List Gen}
    (hI : Inv0 tbl env) (hW : WInv tbl rec env)
    (hpr : NestedPrem Sgcheck.U.baseU E envP env env' envπ rec lps nps tys recs n ud b tr fams)
    (hdata : nestedDataB tr b ud.types.length = true) (hRef : NestedRefused tys tr b ud.types.length rec fams)
    (hExt : NestedExtra tr b ud.types.length rec env)
    (hp : gs <+: nestedGen tys tr b ud.types.length rec fams) (hT : Typed env gs envm) :
    ∃ tbl', (∀ k ∈ tbl, k ∈ tbl') ∧ Inv0 tbl' envm ∧
      (constGens (nCs tr b ud.types.length) <+: gs → nestedKind tr b ud.types.length rec fams ∈ tbl') := by
  obtain ⟨-, -, -, hWF, -, -, -, -, -, -, -, -, hlit, -⟩ := hpr
  obtain ⟨-, hwb, -, -, hAM, -, -⟩ := hWF
  have hND := nestedData_of_B hdata
  have hUD : NestedUserData tr b ud.types.length := ⟨hND.1, hND.2.1, hND⟩
  have hE : nestedGen tys tr b ud.types.length rec fams =
      constGens (nCs tr b ud.types.length) ++ ruleGens (Soulgem.SpecK.Transfer.nestedIotas tr b ud.types.length) := by
    unfold nestedGen; rw [hRef.2, hRef.1]; simp [ruleGens]
  rw [hE] at hp
  rcases prefix_append_cases hp with ⟨hA, hlen⟩ | ⟨t, rfl, ht⟩
  · refine ⟨tbl, fun _ h => h, inv0_typed_consts gs hT (fun g hg => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 (hA.subset hg); exact ⟨_, _, rfl⟩) hI, fun hh => ?_⟩
    have := hh.length_le; have := hA.length_le; omega
  · obtain ⟨env₃, hT1, hT2⟩ := typed_append hT
    have hfold := typed_consts_fold _ hT1
    obtain ⟨hfr, hdef, hle3, -, -, -⟩ := addFold_spec hfold
    have hI3 : Inv0 tbl env₃ := inv0_typed_consts _ hT1 (fun g hg => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg; exact ⟨_, _, rfl⟩) hI
    have hfreshN : ∀ c ∈ nestedNames tr b ud.types.length, env.constants c = none := fun c hc => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact hfr x hx
    have hbase := hI.ord.base_le
    have hkeys := hND.2.2.1
    have hfa : ∀ E, env₃ ≤ E → b.large = true → NestedAuxFacts tr b ud.types.length (allConts rec) E :=
      fun E hE hl => auxFacts_of hI hW hwb hfreshN hExt hl hAM hkeys ((typed_le hT1).trans hE)
    have hown : ∀ c ∈ (nestedKind tr b ud.types.length rec fams).deps, ∃ k' ∈ tbl, c ∈ k'.names ∧
        (∀ K O ls, (nestedKind tr b ud.types.length rec fams).rows K O c ls = k'.rows K O c ls) ∧
        ∀ envv, (nestedKind tr b ud.types.length rec fams).depEta envv c ↔ k'.eta envv c := by
      intro c hc
      have hc' : c ∈ contNames (allConts rec) := hc
      obtain ⟨b', hb', hcb⟩ := List.mem_flatMap.1 hc'
      have hBH := blockHas_of_conts hcb
      have hn : c ∉ nestedNames tr b ud.types.length := fun hm =>
        conts_declared hI hW b' hb' c hBH (hfreshN c hm)
      have hrows : ∀ K O ls, (nestedKind tr b ud.types.length rec fams).rows K O c ls = blockRows K [b'] O c ls :=
        fun K O ls => by
          show nestedRows tr b ud.types.length (allConts rec) K O c ls = _
          rw [nestedRows_dep hn]
          exact blockRows_conts hb' (fun b'' hb'' h => hW.disj.1 b'' hb'' b' hb' c h hBH) O ls
      rcases List.mem_append.1 hb' with hp | hnu
      · obtain ⟨hp1, hp2⟩ := mem_plainConts hp
        obtain ⟨hk, -⟩ := hW.plain b' hp1 hp2
        have hnm : c ∈ (Kind.block b').names := List.mem_append_left _ hcb
        refine ⟨Kind.block b', hk, hnm, fun K O ls => hrows K O ls, fun envv => ?_⟩
        refine ⟨fun ⟨b'', hb'', _, he⟩ => ?_, fun he => ⟨b', hb', hp, he⟩⟩
        have hh : BlockHas b'' c := blockHas_of_names ((Kind.block b'').eta_names envv c he)
        obtain rfl := hW.disj.1 b'' hb'' b' hb' c hh hBH
        exact he
      · obtain ⟨r, hr, hra, hrl, rfl⟩ := mem_nestedUserConts hnu
        obtain ⟨⟨r0, f0, c0, p0, hk⟩, hD1, -, -⟩ := hW.nested r hr hra hrl
        have hu1 := Nat.le_of_lt hD1.members.2
        have hN1 := UNames.of_nodup hu1 hD1.names
        have hBN1 := userView_blockNames (tr := r.tr) (b := r.b) (nuser := r.nuser) (srt := srtB r.b) hu1 hD1.names
        have hnm : c ∈ (Kind.nested r.tr r.b r.nuser r0 f0 c0 p0).names := userView_names_sub hu1 hBH
        refine ⟨_, hk, hnm, fun K O ls => ?_, fun envv => ?_⟩
        · rw [hrows K O ls]
          show _ = nestedRows r.tr r.b r.nuser c0 K O c ls
          exact (nestedRows_userView_conts hN1 hu1 hBN1 hcb O ls).symm
        · refine ⟨fun ⟨b'', hb'', hpl, he⟩ => ?_, fun he => he.elim⟩
          have hh : BlockHas b'' c := blockHas_of_names ((Kind.block b'').eta_names envv c he)
          obtain rfl := hW.disj.1 b'' hb'' _ hb' c hh hBH
          exact absurd hnu (hW.disj.2 _ hpl)
    have hK := hI3.addKindDeps (nestedKind tr b ud.types.length rec fams) hown
      (fun c hc => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
        rw [addFold_get hfold hx]; simp)
      (fun c hc => (hI.free_of_fresh (by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact hfr x hx) hbase).1)
      (fun c hc => (hI.free_of_fresh (by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact hfr x hx) hbase).2)
      (fun c hc => hlit c hc)
      (fun df hdf c hc hr => by
        rw [hdef] at hdf
        exact hI.delta df hdf c hr (by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact hfr x hx))
    obtain ⟨ds, hds, rfl⟩ := prefix_map Gen.rule (show t <+: (Soulgem.SpecK.Transfer.nestedIotas tr b
      ud.types.length).map Gen.rule from ht)
    refine ⟨nestedKind tr b ud.types.length rec fams :: tbl, fun k hk => List.mem_cons_of_mem _ hk,
      inv0_typed_rules (List.mem_cons_self ..) (E0 := env₃) ds hT2 hK .rfl ?_ ?_, fun _ => List.mem_cons_self ..⟩
    · intro df hdf E hE
      exact nestedRule_stage hwb hExt hUD hfa hT1 (hds.subset hdf) hE
    · intro df hdf c
      obtain ⟨d, q, hd, hq, rfl⟩ := mem_nestedRecs_iota tr b ud.types.length (hds.subset hdf)
      exact restoredIota_not_delta _ _ b hd c

/-- `NestedStepOwed`, proved. -/
theorem nestedStep_proved : NestedStepOwed := by
  intro tbl E envP env env' envπ rec lps nps tys recs n ud b tr fams hA hI hW hpr hty hdata hRef hExt
  obtain ⟨-, -, -, hWF, -, -, -, -, -, -, -, -, hlit, -⟩ := id hpr
  obtain ⟨-, hwb, -, -, hAM, -, -⟩ := hWF
  have hND := nestedData_of_B hdata
  have hE : nestedGen tys tr b ud.types.length rec fams =
      constGens (nCs tr b ud.types.length) ++ ruleGens (Soulgem.SpecK.Transfer.nestedIotas tr b ud.types.length) := by
    unfold nestedGen; rw [hRef.2, hRef.1]; simp [ruleGens]
  have hty' := hty
  rw [hE] at hty'
  obtain ⟨env₃, hT1, hT2⟩ := typed_append hty'
  have hfold := typed_consts_fold _ hT1
  obtain ⟨hfr, -⟩ := addFold_spec hfold
  have hfreshN : ∀ c ∈ nestedNames tr b ud.types.length, env.constants c = none := fun c hc => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact hfr x hx
  obtain ⟨tbl', hs, hI', hkind⟩ := nested_stage hI hW hpr hdata hRef hExt (List.prefix_refl _) hty
  have hK := hkind (by rw [hE]; exact List.prefix_append _ _)
  refine ⟨tbl', hs, hI', typed_le hty, hfreshN, fun hl => ?_⟩
  have hle3 : env₃ ≤ envπ := typed_le hT2
  exact ⟨⟨rec, fams, allConts rec, fun x => x ∈ plainConts rec, hK⟩, ⟨hND.1, hND.2.1, hND⟩,
    nestedStage_of hwb hExt hl hT1 hle3, nestedUF hExt hl hT1 hle3⟩

/-- `NestedStageOwed`, proved. -/
theorem nestedStage_proved : NestedStageOwed := by
  intro tbl E envP env env' envπ envm rec lps nps tys recs n ud b tr fams gs hA hI hW hpr hp hT hdata hRef hExt
  obtain ⟨tbl', hs, hI', -⟩ := nested_stage hI hW hpr hdata hRef hExt hp hT
  exact ⟨tbl', hs, hI'⟩

#print axioms nestedStep_proved
#print axioms nestedStage_proved

end Sgcheck.U.Walk
