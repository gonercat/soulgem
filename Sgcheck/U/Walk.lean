import Sgcheck.U.GenAdm
import Sgcheck.U.GluedFormer

/-! # The walk: `AdmitsK` states carry the staged derivation `OrdS` and a table of kinds

`Inv0 tbl env` is the Π-injectivity line's walk invariant (`OrdS (RuleAt tbl) env`, `TableOK tbl env`) with the
facts the checker's own steps need to extend it: every kind's names are declared constants and no literal roots,
every delta row is on a declared constant, and a delta row on a literal root is that literal's rule.

This file proves the steps that are not a block's: base, core, definitions, theorems, opaque constants, the
literal introduction and equations (`LitsPre`, `LitsEq`), the quotient steps. A plain block and a nested block are
the Π-injectivity line's kinds: their steps are the hypotheses `PlainStepOwed` and `NestedStepOwed`, stated here as
Lean signatures. -/

namespace Sgcheck.U.Walk
open Lean Lean4Lean Soulgem Soulgem.Core Soulgem.Spec Soulgem.Nested Soulgem.BlockModel Soulgem.SpecK Lean4Lean.VEnv Lean4Lean.VEnv.Glued

/-- A delta row on a literal root is that literal's own rule. -/
def LitRows (env : VEnv) : Prop :=
  ∀ df, env.defeqs df → ∀ s, (DeltaRow df (litName s) → df = litRule s) ∧ (DeltaRow df (litNameQ s) → df = litRuleQ s)

structure Inv0 (tbl : List Kind) (env : VEnv) : Prop where
  ord : OrdS (RuleAt tbl) env
  ok : TableOK tbl env
  fresh : ∀ k ∈ tbl, ∀ c ∈ k.names, env.constants c ≠ none
  nolit : ∀ k ∈ tbl, ∀ c ∈ k.names, IsLitNameG c = false
  delta : ∀ df, env.defeqs df → ∀ c, DeltaRow df c → env.constants c ≠ none
  lits : LitRows env

theorem addConst_defeqs {env env' : VEnv} {n : Name} {ci : VConstant} (h : env.addConst n ci = some env') :
    env'.defeqs = env.defeqs := by
  unfold VEnv.addConst at h; split at h
  · cases h
  · cases h; rfl

theorem addConst_ne {env env' : VEnv} {n : Name} {ci : VConstant} (h : env.addConst n ci = some env') {c : Name}
    (hc : env.constants c ≠ none) : env'.constants c ≠ none := by
  rw [addConst_constants h]; by_cases hn : n = c <;> simp [hn, hc]

theorem addConst_fresh {env env' : VEnv} {n : Name} {ci : VConstant} (h : env.addConst n ci = some env') :
    env.constants n = none := by
  unfold VEnv.addConst at h; split at h
  · cases h
  · assumption

theorem isType_of_defWF {env : VEnv} (henv : env.Ordered) {ci : VDefVal} (h : DefWF env ci) :
    ci.toVConstant.WF env :=
  VEnv.IsDefEq.isType henv trivial h

theorem Inv0.addConst {tbl : List Kind} {env env' : VEnv} {n : Name} {ci : VConstant} (h : Inv0 tbl env)
    (hwf : ci.WF env) (hadd : env.addConst n ci = some env') : Inv0 tbl env' := by
  have hd := addConst_defeqs hadd
  refine ⟨h.ord.const hwf hadd, ⟨h.ok.disj, h.ok.core, fun k hk c hc df hdf => ?_, fun df hdf => ?_, ?_, h.ok.dep_owner⟩,
    fun k hk c hc => addConst_ne hadd (h.fresh k hk c hc), h.nolit, fun df hdf c hr => ?_, fun df hdf => ?_⟩
  · rw [hd] at hdf; exact h.ok.noDelta k hk c hc df hdf
  · rw [hd] at hdf; exact h.ok.coreNoDelta df hdf
  · intro df df' c h1 h2; rw [hd] at h1 h2; exact h.ok.deltaUniq df df' c h1 h2
  · rw [hd] at hdf; exact addConst_ne hadd (h.delta df hdf c hr)
  · rw [hd] at hdf; exact h.lits df hdf

theorem deltaRow_name {df : VDefEq} {c c' : Name} (h : DeltaRow df c) (h' : DeltaRow df c') : c = c' := by
  unfold DeltaRow at h h'; rw [h] at h'; injection h'

/-- Adding a delta row on a declared constant `c`: no kind owns `c`, it is not core, no other delta row sits on it, and
a literal root keeps its own rule. -/
theorem Inv0.addDelta {tbl : List Kind} {env : VEnv} {df : VDefEq} {c : Name} (h : Inv0 tbl env)
    (hwf : df.WF env) (hrow : DeltaRow df c) (hty : ∃ ci, env.constants c = some ci ∧ ci.type = df.type)
    (hnc : c ∉ coreNames) (hnk : ∀ k ∈ tbl, c ∉ k.names)
    (huniq : ∀ df', env.defeqs df' → DeltaRow df' c → df' = df)
    (hlit : (∀ s, c = litName s → df = litRule s) ∧ (∀ s, c = litNameQ s → df = litRuleQ s)) :
    Inv0 tbl (env.addDefEq df) := by
  obtain ⟨ci, hci, hcty⟩ := hty
  have hr : RuleAt tbl env df := .inl (.inr ⟨c, ci, hrow, hci, hcty⟩)
  refine ⟨h.ord.defeq hwf hr, ⟨h.ok.disj, h.ok.core, fun k hk c' hc' df' hdf' => ?_, fun df' hdf' => ?_, ?_, h.ok.dep_owner⟩,
    h.fresh, h.nolit, fun df' hdf' c' hr' => ?_, fun df' hdf' s => ?_⟩
  · rcases hdf' with rfl | hdf'
    · intro hr'; exact hnk k hk (deltaRow_name hrow hr' ▸ hc')
    · exact h.ok.noDelta k hk c' hc' df' hdf'
  · rcases hdf' with rfl | hdf'
    · intro c' hr'; exact deltaRow_name hrow hr' ▸ hnc
    · exact h.ok.coreNoDelta df' hdf'
  · intro df1 df2 c' h1 h2 r1 r2
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · rfl
    · have := deltaRow_name hrow r1; subst this; exact huniq df2 h2 r2
    · have := deltaRow_name hrow r2; subst this; exact (huniq df1 h1 r1).symm
    · exact h.ok.deltaUniq df1 df2 c' h1 h2 r1 r2
  · rcases hdf' with rfl | hdf'
    · have := deltaRow_name hrow hr'; show env.constants c' ≠ none; rw [← this, hci]; simp
    · exact h.delta df' hdf' c' hr'
  · rcases hdf' with rfl | hdf'
    · exact ⟨fun r => hlit.1 s (deltaRow_name hrow r), fun r => hlit.2 s (deltaRow_name hrow r)⟩
    · exact h.lits df' hdf' s

theorem core_noDeltaRow {df : VDefEq} (hd : Sgcheck.U.baseU.defeqs df) {c : Name} (hr : DeltaRow df c) : False := by
  rw [baseU_eq] at hd
  simp only [coreEnv, coreDefeqs, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> cases hr

theorem Inv0.base : Inv0 [] Sgcheck.U.baseU where
  ord := .base
  ok := tableOK_baseU
  fresh := nofun
  nolit := nofun
  delta _ hd _ hr := (core_noDeltaRow hd hr).elim
  lits _ hd _ := ⟨fun hr => (core_noDeltaRow hd hr).elim, fun hr => (core_noDeltaRow hd hr).elim⟩

theorem coreNames_nolit : ∀ c ∈ coreNames, IsLitNameG c = false := by decide

theorem coreNames_declared : ∀ c ∈ coreNames, Sgcheck.U.baseU.constants c ≠ none := by
  intro c hc; rw [baseU_eq]; revert c; decide

/-- A constant declared as a literal root is not a core name nor a kind's. -/
theorem Inv0.litName_free {tbl : List Kind} {env : VEnv} (h : Inv0 tbl env) {c : Name} (hc : IsLitNameG c = true) :
    c ∉ coreNames ∧ ∀ k ∈ tbl, c ∉ k.names := by
  refine ⟨fun hm => ?_, fun k hk hm => ?_⟩
  · have := coreNames_nolit c hm; rw [this] at hc; cases hc
  · have := h.nolit k hk c hm; rw [this] at hc; cases hc

/-- A fresh constant is not a core name nor a kind's. -/
theorem Inv0.free_of_fresh {tbl : List Kind} {env : VEnv} (h : Inv0 tbl env) {c : Name} (hc : env.constants c = none)
    (hb : Sgcheck.U.baseU ≤ env) : c ∉ coreNames ∧ ∀ k ∈ tbl, c ∉ k.names := by
  refine ⟨fun hm => ?_, fun k hk hm => h.fresh k hk c hm hc⟩
  obtain ⟨hmem, -⟩ := hb
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.1 (coreNames_declared c hm)
  rw [hmem hci] at hc; cases hc

/-- A delta row of a definition added at a fresh name. -/
theorem Inv0.defn {tbl : List Kind} {env env₁ : VEnv} {ci : VDefVal} (h : Inv0 tbl env) (hwf : DefWF env ci) (hadd : env.addConst ci.name ci.toVConstant = some env₁)
    (hl : IsLitNameG ci.name = false) :
    Inv0 tbl (env₁.addDefEq ci.toDefEq) := by
  have hord := h.ord.ordered
  have h1 := h.addConst (isType_of_defWF hord hwf) hadd
  have hfresh := addConst_fresh hadd
  obtain ⟨hnc, hnk⟩ := h.free_of_fresh hfresh h.ord.base_le
  have hle := addConst_le hadd
  have hcon : env₁.constants ci.name = some ci.toVConstant := by rw [addConst_constants hadd]; simp
  refine h1.addDelta (c := ci.name) ?_ rfl ⟨_, hcon, rfl⟩ hnc hnk ?_ ?_
  · refine ⟨?_, ?_⟩
    · have := HasType.const0 hcon (VEnv.IsType.mono hle (isType_of_defWF hord hwf))
      exact this
    · exact VEnv.HasType.mono hle hwf
  · intro df' hd' hr'
    rw [addConst_defeqs hadd] at hd'
    exact (h.delta df' hd' _ hr' hfresh).elim
  · refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rw [hs] at hl; cases hl
    · rw [hs] at hl; cases hl

theorem Inv0.bnd {tbl : List Kind} {env env' : VEnv} (h : Inv0 tbl env) (hi : BndIntro env env') :
    Inv0 tbl env' := by
  cases hi with
  | old _ => exact h
  | new hnone _ hwf hadd => exact h.defn (ci := bndVal _) hwf hadd (by show IsLitNameG bndName = false; rfl)

theorem Inv0.slots {tbl : List Kind} {env env' : VEnv} {ks : List Slot} (hi : SlotsIntro env ks env') :
    Inv0 tbl env → Inv0 tbl env' := by
  induction hi with
  | nil => exact id
  | old _ _ ih => exact ih
  | new _ _ hT _ hadd _ ih => exact fun h => ih (h.addConst (ci := ⟨0, _⟩) ⟨_, hT⟩ hadd)

theorem Inv0.litsIntro {tbl : List Kind} {env env' : VEnv} {ss : List String}
    (hi : LitsIntro env ss env') : Inv0 tbl env → Inv0 tbl env' := by
  induction hi with
  | nil => exact id
  | old _ _ ih => exact ih
  | new _ hwf hadd _ ih => exact fun h => ih (h.addConst (isType_of_defWF h.ord.ordered hwf) hadd)
  | newQ _ _ hB hS hwf hadd _ ih =>
    exact fun h => let h2 := Inv0.slots hS (h.bnd hB)
      ih (h2.addConst (isType_of_defWF h2.ord.ordered hwf) hadd)
  | newV _ _ _ hv hadd _ ih =>
    exact fun h => let ⟨v, hv⟩ := hv
      ih (h.addConst (ci := ⟨0, strTy⟩) (VEnv.IsDefEq.isType h.ord.ordered trivial hv) hadd)

/-- A literal's rule: `litRule s` is a delta row on `_lit s`, typed by the constants and the equation's premises. -/
theorem Inv0.litRule {tbl : List Kind} {env : VEnv} {s : String} (h : Inv0 tbl env)
    (hc : env.constants (litName s) = some ⟨0, strTy⟩) (hd : env.IsDefEq 0 [] (strC s) (templ s) strTy) :
    Inv0 tbl (env.addDefEq (litRule s)) := by
  have hord := h.ord.ordered
  have hty : env.IsType 0 [] strTy := VEnv.IsDefEq.isType hord trivial hd
  obtain ⟨hnc, hnk⟩ := h.litName_free (isLitNameG_litName s)
  refine h.addDelta (c := litName s) ⟨?_, hd.hasType.1⟩ rfl ⟨_, hc, rfl⟩ hnc hnk ?_ ?_
  · exact HasType.const0 (ci := ⟨0, strTy⟩) hc hty
  · intro df' hd' hr'
    exact (h.lits df' hd' s).1 hr'
  · exact ⟨fun t ht => by rw [litName_injective ht], fun t ht => absurd ht (litName_ne_litNameQ s t)⟩

theorem Inv0.litRuleQ {tbl : List Kind} {env : VEnv} {s : String} (h : Inv0 tbl env)
    (hc : env.constants (litNameQ s) = some ⟨0, strTy⟩) (hd : env.IsDefEq 0 [] (strCQ s) (templQ s) strTy) :
    Inv0 tbl (env.addDefEq (litRuleQ s)) := by
  have hord := h.ord.ordered
  have hty : env.IsType 0 [] strTy := VEnv.IsDefEq.isType hord trivial hd
  obtain ⟨hnc, hnk⟩ := h.litName_free (isLitNameG_litNameQ s)
  refine h.addDelta (c := litNameQ s) ⟨?_, hd.hasType.1⟩ rfl ⟨_, hc, rfl⟩ hnc hnk ?_ ?_
  · exact HasType.const0 (ci := ⟨0, strTy⟩) hc hty
  · intro df' hd' hr'
    exact (h.lits df' hd' s).2 hr'
  · exact ⟨fun t ht => absurd ht.symm (litName_ne_litNameQ t s), fun t ht => by rw [litNameQ_injective ht]⟩

theorem Inv0.litsEq {tbl : List Kind} {env env' : VEnv} {ss : List String} (hi : LitsEq env ss env') :
    Inv0 tbl env → Inv0 tbl env' := by
  induction hi with
  | nil => exact id
  | cons hc hd _ ih => exact fun h => ih (h.litRule hc hd)
  | consQ _ hc hd _ ih => exact fun h => ih (h.litRuleQ hc hd)

theorem Inv0.litsPre {tbl : List Kind} {E : List KDecl} {d : Declaration} {envP env : VEnv}
    (hp : LitsPre E d envP env) (h : Inv0 tbl envP) : Inv0 tbl env :=
  let ⟨_, hi, he⟩ := hp
  Inv0.litsEq he (Inv0.litsIntro hi h)

/-! ## Monotonicity of the steps -/

theorem le_bnd {env env' : VEnv} (hi : BndIntro env env') : env ≤ env' := by
  cases hi with
  | old _ => exact .rfl
  | new _ _ _ hadd => exact (addConst_le hadd).trans addDefEq_le

theorem le_slots {env env' : VEnv} {ks : List Slot} (hi : SlotsIntro env ks env') : env ≤ env' := by
  induction hi with
  | nil => exact .rfl
  | old _ _ ih => exact ih
  | new _ _ _ _ hadd _ ih => exact (addConst_le hadd).trans ih

theorem le_litsIntro {env env' : VEnv} {ss : List String} (hi : LitsIntro env ss env') : env ≤ env' := by
  induction hi with
  | nil => exact .rfl
  | old _ _ ih => exact ih
  | new _ _ hadd _ ih => exact (addConst_le hadd).trans ih
  | newQ _ _ hB hS _ hadd _ ih => exact (le_bnd hB).trans ((le_slots hS).trans ((addConst_le hadd).trans ih))
  | newV _ _ _ _ hadd _ ih => exact (addConst_le hadd).trans ih

theorem le_litsEq {env env' : VEnv} {ss : List String} (hi : LitsEq env ss env') : env ≤ env' := by
  induction hi with
  | nil => exact .rfl
  | cons _ _ _ ih => exact addDefEq_le.trans ih
  | consQ _ _ _ _ ih => exact addDefEq_le.trans ih

theorem le_litsPre {E : List KDecl} {d : Declaration} {envP env : VEnv} (hp : LitsPre E d envP env) : envP ≤ env :=
  let ⟨_, hi, he⟩ := hp
  (le_litsIntro hi).trans (le_litsEq he)

theorem foldl_le {α : Type} (g : VEnv → α → VEnv) (hg : ∀ e x, e ≤ g e x) :
    ∀ (xs : List α) (e : VEnv), e ≤ xs.foldl g e
  | [], _ => .rfl
  | x :: xs, e => (hg e x).trans (foldl_le g hg xs _)

theorem le_iotaFold (b : SBlock) (env : VEnv) : env ≤ iotaFold b env :=
  foldl_le _ (fun e d => foldl_le _ (fun e' q => addDefEq_le) _ e) _ env

theorem blockAt_mono {b : SBlock} {E E' : VEnv} (h : BlockAt b E) (hle : E ≤ E') : BlockAt b E' :=
  let ⟨e0, eT, e2, e3, h0, h1, h2, h3, h4⟩ := h
  ⟨e0, eT, e2, e3, h0, h1, h2, h3, h4.trans hle⟩

theorem le_withTypes {b : SBlock} {env env' : VEnv} (h : b.withTypes env = some env') : env ≤ env' := by
  rw [withTypes_eq] at h; exact (addFold_spec h).2.2.1

theorem le_add {b : SBlock} {env env' : VEnv} (h : b.add env = some env') : env ≤ env' := by
  obtain ⟨e1, e2, e3, h1, h2, h3, rfl⟩ := add_spec h
  exact (le_withTypes h1).trans ((addFold_spec h2).2.2.1.trans ((addFold_spec h3).2.2.1.trans (le_iotaFold b e3)))

/-- The block added by `b.add env` sits at the resulting environment. -/
theorem blockAt_add {b : SBlock} {env env' : VEnv} (hwf : b.WF env) (hadd : b.add env = some env') :
    BlockAt b env' := by
  obtain ⟨e1, e2, e3, h1, h2, h3, rfl⟩ := add_spec hadd
  exact ⟨env, e1, e2, e3, hwf, h1, h2, h3, le_iotaFold b e3⟩

/-! ## The walk over `AdmitsK`

The two block steps are the Π-injectivity line's kinds (`Kind.block`, and the nested kind). Each is stated as a
hypothesis the line proves: from the invariant at the step's `env` (after `LitsPre`), the block's own premises, to a
table with the block's kind added and the invariant at the step's end environment `envπ` (before `LitsEq`), the
environment only grown. -/

theorem typed_le {e e' : VEnv} {gs : List Gen} (h : Typed e gs e') : e ≤ e' := by
  induction h with
  | nil => exact .rfl
  | const _ hadd _ ih => exact (addConst_le hadd).trans ih
  | rule _ _ ih => exact addDefEq_le.trans ih

/-- The plain step: from the invariant at the step's `env` (after `LitsPre`), `AdmitsK.plain`'s premises that read the
block (`PlainPrem`) and the typing of everything it generates (`Typed`: recursors, ι, η, π), a table with the block's kind
and the invariant at the step's end environment `envπ` (before `LitsEq`), the environment only grown. -/
def PlainStepOwed : Prop :=
  ∀ {tbl : List Kind} {E : List KDecl} {envP env env' envπ : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {n : Nat} {b : SBlock},
    AdmitsKT Sgcheck.U.baseU E envP rec → Inv0 tbl env →
    PlainPrem Sgcheck.U.baseU E envP env env' envπ rec lps nps tys recs n b →
    plainRefusedB tys b = true →
    (∃ env₁ env₂, b.withTypes env = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧
      Typed env₂ (plainGen tys b) envπ) →
    ∃ tbl', (∀ k ∈ tbl, k ∈ tbl') ∧ Kind.block b ∈ tbl' ∧ Inv0 tbl' envπ ∧ env' ≤ envπ

/-- The plain step's stages: the invariant at each typed prefix of what the step generates (`PlainStage`). -/
def PlainStageOwed : Prop :=
  ∀ {tbl : List Kind} {E : List KDecl} {envP env env' envπ env₁ env₂ envm : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {n : Nat} {b : SBlock} {gs : List Gen},
    AdmitsKT Sgcheck.U.baseU E envP rec → Inv0 tbl env →
    PlainPrem Sgcheck.U.baseU E envP env env' envπ rec lps nps tys recs n b →
    plainRefusedB tys b = true → b.withTypes env = some env₁ → addFold env₁ (ctorConsts b) = some env₂ →
    gs <+: plainGen tys b →
    Typed env₂ gs envm → ∃ tbl', (∀ k ∈ tbl, k ∈ tbl') ∧ Inv0 tbl' envm

/-- Every plain record but the core step's `Nonempty` has its kind in the table and its block at the environment. -/
def PlainIn (tbl : List Kind) (rec : List RBlock) (env : VEnv) : Prop :=
  ∀ b, RBlock.plain b ∈ rec → b ≠ Core.nonemptyBlock → Kind.block b ∈ tbl ∧ BlockAt b env

theorem PlainIn.mono {tbl tbl' : List Kind} {rec : List RBlock} {env env' : VEnv} (h : PlainIn tbl rec env)
    (hs : ∀ k ∈ tbl, k ∈ tbl') (hle : env ≤ env') : PlainIn tbl' rec env' :=
  fun b hb hne => let ⟨h1, h2⟩ := h b hb hne; ⟨hs _ h1, blockAt_mono h2 hle⟩

theorem PlainIn.nested {tbl : List Kind} {rec : List RBlock} {env : VEnv} (h : PlainIn tbl rec env) (r : RBlock)
    (hr : r.tr.aux ≠ []) : PlainIn tbl (rec ++ [r]) env := fun b hb hne => by
  rcases List.mem_append.1 hb with hb | hb
  · exact h b hb hne
  · exact absurd (congrArg (·.tr.aux) (List.mem_singleton.1 hb).symm) hr

/-- A large nested record's facts once its step is done: its kind (with the records and containers it was given), the
sweep's user data, its stage facts and the user view's constructor facts at the environment. -/
def NestedOne (tbl : List Kind) (env : VEnv) (r : RBlock) : Prop :=
  (∃ rec0 fams0 conts0 isP, Kind.nested r.tr r.b r.nuser rec0 fams0 conts0 isP ∈ tbl) ∧
  NestedUserData r.tr r.b r.nuser ∧ NestedStage r.tr r.b r.nuser env ∧
  ∀ d q, d < r.nuser → d < r.b.ntypes → q < (r.b.types[d]!).ctors.length →
    CtorFacts env (userView r.tr r.b r.nuser (srtB r.b)) d q

/-- Every large nested record of the walk has its `NestedOne`. -/
def NestedIn (tbl : List Kind) (rec : List RBlock) (env : VEnv) : Prop :=
  ∀ r ∈ rec, r.tr.aux ≠ [] → r.b.large = true → NestedOne tbl env r

/-- The containers (`allConts`) declare no name twice, and no block is both a plain block and a nested user view. -/
def ContsDisj (rec : List RBlock) : Prop :=
  (∀ b ∈ allConts rec, ∀ b' ∈ allConts rec, ∀ c, BlockHas b c → BlockHas b' c → b = b') ∧
  ∀ b ∈ plainConts rec, b ∉ nestedUserConts rec

/-- What the nested step reads of the walk besides `Inv0`. -/
structure WInv (tbl : List Kind) (rec : List RBlock) (env : VEnv) : Prop where
  plain : PlainIn tbl rec env
  nested : NestedIn tbl rec env
  disj : ContsDisj rec

/-- The nested step: as `PlainStepOwed`, no kind of its own is named (no former of a nested record is asked for). -/
def NestedStepOwed : Prop :=
  ∀ {tbl : List Kind} {E : List KDecl} {envP env env' envπ : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {n : Nat} {ud : UDecl} {b : SBlock} {tr : Translated}
    {fams : List Fam},
    AdmitsKT Sgcheck.U.baseU E envP rec → Inv0 tbl env → WInv tbl rec env →
    NestedPrem Sgcheck.U.baseU E envP env env' envπ rec lps nps tys recs n ud b tr fams →
    Typed env (nestedGen tys tr b ud.types.length rec fams) envπ → nestedDataB tr b ud.types.length = true →
    NestedRefused tys tr b ud.types.length rec fams → NestedExtra tr b ud.types.length rec env →
    ∃ tbl', (∀ k ∈ tbl, k ∈ tbl') ∧ Inv0 tbl' envπ ∧ env ≤ envπ ∧
      (∀ c ∈ nestedNames tr b ud.types.length, env.constants c = none) ∧
      (b.large = true → NestedOne tbl' envπ { b, nuser := ud.types.length, tr })

/-- The nested step's stages (`NestedStage`). -/
def NestedStageOwed : Prop :=
  ∀ {tbl : List Kind} {E : List KDecl} {envP env env' envπ envm : VEnv} {rec : List RBlock} {lps : List Name}
    {nps : Nat} {tys : List InductiveType} {recs : List KRec} {n : Nat} {ud : UDecl} {b : SBlock} {tr : Translated}
    {fams : List Fam} {gs : List Gen},
    AdmitsKT Sgcheck.U.baseU E envP rec → Inv0 tbl env → WInv tbl rec env →
    NestedPrem Sgcheck.U.baseU E envP env env' envπ rec lps nps tys recs n ud b tr fams →
    gs <+: nestedGen tys tr b ud.types.length rec fams → Typed env gs envm →
    nestedDataB tr b ud.types.length = true → NestedRefused tys tr b ud.types.length rec fams →
    NestedExtra tr b ud.types.length rec env → ∃ tbl', (∀ k ∈ tbl, k ∈ tbl') ∧ Inv0 tbl' envm

/-- What the Π-injectivity line proves about the block steps. -/
structure Owed : Prop where
  plain : PlainStepOwed
  plainStage : PlainStageOwed
  nested : NestedStepOwed
  nestedStage : NestedStageOwed

theorem fresh_of_le {e e' : VEnv} (hle : e ≤ e') {c : Name} (h : e'.constants c = none) : e.constants c = none := by
  cases hc : e.constants c with
  | none => rfl
  | some ci => rw [hle.constants hc] at h; cases h

theorem block_names {b : SBlock} :
    (Kind.block b).names = (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1) := by
  simp [Kind.block, typeConsts, ctorConsts, recConsts, List.map_map, Function.comp_def]

/-- A block's names are fresh in the environment its step starts from. -/
theorem block_names_fresh {b : SBlock} {env env' : VEnv} (hadd : b.add env = some env') :
    ∀ c ∈ (Kind.block b).names, env.constants c = none := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, -⟩ := add_spec hadd
  rw [withTypes_eq] at h1
  obtain ⟨hf1, -, hl1, -, -, -⟩ := addFold_spec h1
  obtain ⟨hf2, -, hl2, -, -, -⟩ := addFold_spec h2
  obtain ⟨hf3, -, hl3, -, -, -⟩ := addFold_spec h3
  intro c hc
  rw [block_names] at hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · exact hf1 x hx
    · exact fresh_of_le hl1 (hf2 x hx)
  · exact fresh_of_le (hl1.trans hl2) (hf3 x hx)

theorem BlockHas.names {b : SBlock} {c : Name} (h : BlockHas b c) : c ∈ (Kind.block b).names := by
  rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, c', hc', rfl⟩ | ⟨d, hd, rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, types_mem hj, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨c', List.mem_flatMap.2 ⟨_, types_mem hj, hc'⟩, rfl⟩))
  · exact List.mem_append_right _ (List.mem_map.2 ⟨d, List.mem_range.2 hd, rfl⟩)

theorem nonemptyBlock_name : (Core.nonemptyBlock.types[0]!).name = `Nonempty := by decide

theorem nonemptyBlock_name' : (Core.nonemptyBlock.types[0]?.getD default).name = `Nonempty := by decide

theorem mem_plainConts {rec : List RBlock} {b : SBlock} (h : b ∈ plainConts rec) :
    RBlock.plain b ∈ rec ∧ b ≠ Core.nonemptyBlock := by
  obtain ⟨r, hr, hs⟩ := List.mem_filterMap.1 h
  split at hs
  · rename_i hc
    cases hs
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.isEmpty_iff] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have hr' : r = RBlock.plain r.b := by
      cases r with
      | mk b' nu tr =>
        cases tr with
        | mk ty au => simp only [RBlock.plain] at *; subst h1; subst h2; subst h3; rfl
    refine ⟨hr' ▸ hr, fun he => h4 ?_⟩
    rw [he, nonemptyBlock_name]
  · cases hs

theorem plainConts_append (rec : List RBlock) (r : RBlock) : plainConts (rec ++ [r]) = plainConts rec ++ plainConts [r] := by
  simp [plainConts, List.filterMap_append]

theorem plainConts_nested (r : RBlock) (h : r.tr.aux ≠ []) : plainConts [r] = [] := by
  simp [plainConts, List.isEmpty_iff, h]

theorem plainConts_plain (b : SBlock) : ∀ x ∈ plainConts [RBlock.plain b], x = b := by
  intro x hx
  obtain ⟨r, hr, hs⟩ := List.mem_filterMap.1 hx
  simp only [List.mem_singleton] at hr
  subst hr
  split at hs
  · cases hs; rfl
  · cases hs

theorem plainConts_coreRecK (d : Declaration) (rec : List RBlock) : plainConts (coreRecK d rec) = plainConts rec := by
  unfold coreRecK
  split
  · rw [plainConts_append]
    simp [plainConts, RBlock.plain, nonemptyBlock_name']
  · rfl

theorem userData_of_B {tr : Translated} {b : SBlock} {nu : Nat} (h : nestedDataB tr b nu = true) :
    NestedUserData tr b nu := let hND := nestedData_of_B h; ⟨hND.1, hND.2.1, hND⟩

theorem _root_.Lean4Lean.VEnv.Glued.CtorFacts.mono {E E' : VEnv} (hle : E ≤ E') {b : SBlock} {d q : Nat}
    (h : CtorFacts E b d q) : CtorFacts E' b d q := by
  refine ⟨h.hd, h.hq, fun i hi => ?_, h.plen, h.shape, ?_, fun i hi => ?_, fun l hl => (h.idx_typed l hl).mono hle,
    fun a ha => ?_, ?_, fun a ha => ?_⟩
  · obtain ⟨⟨u, h1⟩, ⟨v, h2⟩⟩ := h.params i hi
    exact ⟨⟨u, h1.mono hle⟩, ⟨v, h2.mono hle⟩⟩
  · obtain ⟨u, h1⟩ := h.typed; exact ⟨u, h1.mono hle⟩
  · obtain ⟨u, h1⟩ := h.cparams i hi; exact ⟨u, h1.mono hle⟩
  · obtain ⟨g1, ⟨u, g2⟩⟩ := h.fields a ha
    exact ⟨g1.mono hle, ⟨u, g2.mono hle⟩⟩
  · obtain ⟨u, h1⟩ := h.types; exact ⟨u, h1.mono hle⟩
  · obtain ⟨u, h1⟩ := h.indices a ha; exact ⟨u, h1.mono hle⟩

theorem _root_.Lean4Lean.VEnv.Glued.NestedStage.mono {tr : Translated} {b : SBlock} {nu : Nat} {E E' : VEnv} (h : NestedStage tr b nu E)
    (hle : E ≤ E') : NestedStage tr b nu E' where
  wB := let ⟨e0, h1, h2⟩ := h.wB; ⟨e0, h1, h2.trans hle⟩
  uf := let ⟨srt, hf⟩ := h.uf; ⟨srt, fun d q hd hdb hq => (hf d q hd hdb hq).mono hle⟩
  consts := fun x hx => ⟨hle.constants (h.consts x hx).1, VConstant.WF.mono hle (h.consts x hx).2⟩

theorem NestedOne.mono {tbl tbl' : List Kind} {env env' : VEnv} {r : RBlock} (h : NestedOne tbl env r)
    (hs : ∀ k ∈ tbl, k ∈ tbl') (hle : env ≤ env') : NestedOne tbl' env' r :=
  ⟨let ⟨a, b, c, d, hk⟩ := h.1; ⟨a, b, c, d, hs _ hk⟩, h.2.1, h.2.2.1.mono hle,
    fun d q hd hdb hq => (h.2.2.2 d q hd hdb hq).mono hle⟩

theorem WInv.mono {tbl tbl' : List Kind} {rec : List RBlock} {env env' : VEnv} (h : WInv tbl rec env)
    (hs : ∀ k ∈ tbl, k ∈ tbl') (hle : env ≤ env') : WInv tbl' rec env' :=
  ⟨h.plain.mono hs hle, fun r hr h1 h2 => (h.nested r hr h1 h2).mono hs hle, h.disj⟩

/-- The names of a nested block's user view are among the step's names. -/
theorem userView_names_sub {tr : Translated} {b : SBlock} {nu : Nat} {srt : Name → Nat → VLevel} (hu : nu ≤ b.ntypes)
    {c : Name} (h : BlockHas (userView tr b nu srt) c) : c ∈ nestedNames tr b nu := by
  have h' : c ∈ (userView tr b nu srt).types.map (·.name) ++ (userView tr b nu srt).ctors.map (·.name) ++
      (List.range (userView tr b nu srt).ntypes).map (userView tr b nu srt).recName := BlockHas.names h
  rw [nestedNames_eq]
  rcases List.mem_append.1 h' with h' | h'
  · rcases List.mem_append.1 h' with h' | h'
    · rw [userView_types_names] at h'
      exact List.mem_append_left _ (List.mem_append_left _ h')
    · rw [userView_ctors_names] at h'
      exact List.mem_append_left _ (List.mem_append_right _ h')
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h'
    have hdn : d < nu := by simpa [userView_ntypes hu] using List.mem_range.1 hd
    rw [userView_recName hdn (by omega)]
    exact List.mem_append_right _ (List.mem_map.2 ⟨d, List.mem_range.2 (by omega), nrecName_user hdn⟩)

/-- The containers' names are declared constants. -/
theorem conts_declared {tbl : List Kind} {rec : List RBlock} {env : VEnv} (hI : Inv0 tbl env) (hW : WInv tbl rec env) :
    ∀ z ∈ allConts rec, ∀ c, BlockHas z c → env.constants c ≠ none := by
  intro z hz c hc
  rcases List.mem_append.1 hz with hz | hz
  · obtain ⟨hz1, hz2⟩ := mem_plainConts hz
    exact hI.fresh _ (hW.plain z hz1 hz2).1 c (BlockHas.names hc)
  · obtain ⟨r, hr, hra, hrl, rfl⟩ := mem_nestedUserConts hz
    obtain ⟨⟨r0, f0, c0, p0, hk⟩, hD, -, -⟩ := hW.nested r hr hra hrl
    exact hI.fresh _ hk c (userView_names_sub (Nat.le_of_lt hD.members.2) hc)

theorem mem_coreRecK {d : Declaration} {rec : List RBlock} {r : RBlock} (h : r ∈ coreRecK d rec)
    (ha : r.tr.aux ≠ []) : r ∈ rec := by
  unfold coreRecK at h; split at h
  · rcases List.mem_append.1 h with h | h
    · exact h
    · cases List.mem_singleton.1 h; simp [RBlock.plain] at ha
  · exact h

theorem nestedUserConts_coreRecK (d : Declaration) (rec : List RBlock) :
    nestedUserConts (coreRecK d rec) = nestedUserConts rec := by
  unfold coreRecK; split
  · rw [nestedUserConts_append, nestedUserConts_plain, List.append_nil]
  · rfl

theorem contsDisj_coreRecK {d : Declaration} {rec : List RBlock} (h : ContsDisj rec) : ContsDisj (coreRecK d rec) := by
  unfold ContsDisj allConts at *
  rw [plainConts_coreRecK, nestedUserConts_coreRecK]; exact h

theorem mem_nestedUserConts_single {r : RBlock} {z : SBlock} (h : z ∈ nestedUserConts [r]) :
    r.tr.aux ≠ [] ∧ r.b.large = true ∧ z = userView r.tr r.b r.nuser (srtB r.b) := by
  obtain ⟨r', hr', ha, hl, rfl⟩ := mem_nestedUserConts h
  obtain rfl := List.mem_singleton.1 hr'
  exact ⟨ha, hl, rfl⟩

theorem contsDisj_plain {tbl : List Kind} {rec : List RBlock} {env env' : VEnv} {b : SBlock} (hI : Inv0 tbl env)
    (hW : WInv tbl rec env) (hadd : b.add env = some env') : ContsDisj (rec ++ [RBlock.plain b]) := by
  have hfr := block_names_fresh hadd
  have hdecl := conts_declared hI hW
  have hall : allConts (rec ++ [RBlock.plain b]) = (plainConts rec ++ plainConts [RBlock.plain b]) ++ nestedUserConts rec := by
    unfold allConts; rw [plainConts_append, nestedUserConts_append, nestedUserConts_plain, List.append_nil]
  have hmem : ∀ z ∈ allConts (rec ++ [RBlock.plain b]), z ∈ allConts rec ∨ z = b := by
    intro z hz
    rw [hall] at hz
    rcases List.mem_append.1 hz with hz | hz
    · rcases List.mem_append.1 hz with hz | hz
      · exact .inl (List.mem_append_left _ hz)
      · exact .inr (plainConts_plain _ z hz)
    · exact .inl (List.mem_append_right _ hz)
  have key : ∀ z ∈ allConts rec, ∀ c, BlockHas z c → ¬BlockHas b c := fun z hz c hzc hbc =>
    hdecl z hz c hzc (hfr c (BlockHas.names hbc))
  refine ⟨fun x hx y hy c hxc hyc => ?_, fun x hx hxn => ?_⟩
  · rcases hmem x hx with hx' | rfl <;> rcases hmem y hy with hy' | rfl
    · exact hW.disj.1 x hx' y hy' c hxc hyc
    · exact absurd hyc (key x hx' c hxc)
    · exact absurd hxc (key y hy' c hyc)
    · rfl
  · rw [plainConts_append] at hx
    rw [nestedUserConts_append, nestedUserConts_plain, List.append_nil] at hxn
    rcases List.mem_append.1 hx with hx | hx
    · exact hW.disj.2 x hx hxn
    · rw [plainConts_plain _ x hx] at hxn
      obtain ⟨r, hr, hra, hrl, hb⟩ := mem_nestedUserConts hxn
      have hD := (hW.nested r hr hra hrl).2.1
      have hn : 0 < (userView r.tr r.b r.nuser (srtB r.b)).ntypes := by
        rw [userView_ntypes (Nat.le_of_lt hD.members.2)]; exact hD.members.1
      have hBH : BlockHas b (b.types[0]!).name := .inl ⟨0, by rw [hb]; exact hn, rfl⟩
      exact key b (List.mem_append_right _ hxn) _ hBH hBH

theorem contsDisj_nested {tbl : List Kind} {rec : List RBlock} {env : VEnv} {r : RBlock} (hI : Inv0 tbl env)
    (hW : WInv tbl rec env) (ha : r.tr.aux ≠ [])
    (hfr : ∀ c ∈ nestedNames r.tr r.b r.nuser, env.constants c = none)
    (hD : r.b.large = true → NestedUserData r.tr r.b r.nuser) : ContsDisj (rec ++ [r]) := by
  have hdecl := conts_declared hI hW
  have hall : allConts (rec ++ [r]) = plainConts rec ++ (nestedUserConts rec ++ nestedUserConts [r]) := by
    unfold allConts; rw [plainConts_append, plainConts_nested _ ha, List.append_nil, nestedUserConts_append]
  have hmem : ∀ z ∈ allConts (rec ++ [r]), z ∈ allConts rec ∨ (r.b.large = true ∧ z = userView r.tr r.b r.nuser (srtB r.b)) := by
    intro z hz
    rw [hall] at hz
    rcases List.mem_append.1 hz with hz | hz
    · exact .inl (List.mem_append_left _ hz)
    · rcases List.mem_append.1 hz with hz | hz
      · exact .inl (List.mem_append_right _ hz)
      · obtain ⟨-, hl, rfl⟩ := mem_nestedUserConts_single hz
        exact .inr ⟨hl, rfl⟩
  have key : ∀ z ∈ allConts rec, ∀ c, BlockHas z c → r.b.large = true →
      ¬BlockHas (userView r.tr r.b r.nuser (srtB r.b)) c := fun z hz c hzc hl hbc =>
    hdecl z hz c hzc (hfr c (userView_names_sub (Nat.le_of_lt (hD hl).members.2) hbc))
  refine ⟨fun x hx y hy c hxc hyc => ?_, fun x hx hxn => ?_⟩
  · rcases hmem x hx with hx' | ⟨hl, rfl⟩ <;> rcases hmem y hy with hy' | ⟨hl', rfl⟩
    · exact hW.disj.1 x hx' y hy' c hxc hyc
    · exact absurd hyc (key x hx' c hxc hl')
    · exact absurd hxc (key y hy' c hyc hl)
    · rfl
  · rw [plainConts_append, plainConts_nested _ ha, List.append_nil] at hx
    rw [nestedUserConts_append] at hxn
    rcases List.mem_append.1 hxn with hxn | hxn
    · exact hW.disj.2 x hx hxn
    · obtain ⟨-, hl, rfl⟩ := mem_nestedUserConts_single hxn
      have hDn := hD hl
      have hn : 0 < (userView r.tr r.b r.nuser (srtB r.b)).ntypes := by
        rw [userView_ntypes (Nat.le_of_lt hDn.members.2)]; exact hDn.members.1
      have hBH : BlockHas (userView r.tr r.b r.nuser (srtB r.b)) ((userView r.tr r.b r.nuser (srtB r.b)).types[0]!).name :=
        .inl ⟨0, hn, rfl⟩
      exact key _ (List.mem_append_left _ hx) _ hBH hl hBH

theorem walk_of_admitsK (hO : Owed) {E : List KDecl} {env : VEnv}
    {rec : List RBlock} (h : AdmitsKT Sgcheck.U.baseU E env rec) :
    ∃ tbl, Inv0 tbl env ∧ WInv tbl rec env := by
  induction h with
  | base =>
    refine ⟨[], Inv0.base, { plain := fun b hb => (nomatch hb), nested := fun r hr => (nomatch hr), disj := ?_ }⟩
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · simp [allConts, plainConts, nestedUserConts] at hb
    · simp [plainConts] at hb
  | core _ _ _ _ _ ih =>
    obtain ⟨tbl, h, hW⟩ := ih
    refine ⟨tbl, h, ⟨fun b hb hne => hW.plain b ?_ hne, fun r hr ha hl => hW.nested r (mem_coreRecK hr ha) ha hl,
      contsDisj_coreRecK hW.disj⟩⟩
    unfold coreRecK at hb; split at hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact hb
      · cases List.mem_singleton.1 hb; exact absurd rfl hne
    · exact hb
  | defn _ hsafe himg hwf hadd _ hpre hl hleq ih =>
    obtain ⟨tbl, h, hW⟩ := ih
    have h1 := Inv0.litsPre hpre h
    have h2 := h1.defn hwf hadd (himg.1 ▸ hl)
    exact ⟨tbl, Inv0.litsEq hleq h2, hW.mono (fun _ => id)
      ((le_litsPre hpre).trans ((addConst_le hadd).trans (addDefEq_le.trans (le_litsEq hleq))))⟩
  | thm _ himg hwf hadd _ hpre hl hleq ih =>
    obtain ⟨tbl, h, hW⟩ := ih
    have h1 := Inv0.litsPre hpre h
    have h2 := h1.defn hwf hadd (himg.1 ▸ hl)
    exact ⟨tbl, Inv0.litsEq hleq h2, hW.mono (fun _ => id)
      ((le_litsPre hpre).trans ((addConst_le hadd).trans (addDefEq_le.trans (le_litsEq hleq))))⟩
  | opaq _ _ himg hwf hadd _ hpre hl hleq ih =>
    obtain ⟨tbl, h, hW⟩ := ih
    have h1 := Inv0.litsPre hpre h
    have h2 := h1.addConst (isType_of_defWF h1.ord.ordered hwf) hadd
    exact ⟨tbl, Inv0.litsEq hleq h2, hW.mono (fun _ => id)
      ((le_litsPre hpre).trans ((addConst_le hadd).trans (le_litsEq hleq)))⟩
  | plain hA hp hR hty hleq ih =>
    obtain ⟨tbl, h, hW0⟩ := ih
    obtain ⟨-, -, hwf, hadd, -, -, -, -, hpre, -, -⟩ := id hp
    have hI := Inv0.litsPre hpre h
    have hW := hW0.mono (fun _ => id) (le_litsPre hpre)
    obtain ⟨tbl', hs, hk, h3, hle⟩ := hO.plain hA hI hp hR hty
    have hbl := blockAt_mono (blockAt_add hwf hadd) (hle.trans (le_litsEq hleq))
    have hle' : _ ≤ _ := (le_add hadd).trans (hle.trans (le_litsEq hleq))
    refine ⟨tbl', Inv0.litsEq hleq h3, ⟨fun b' hb' hne => ?_, fun r hr ha hl => ?_, contsDisj_plain hI hW hadd⟩⟩
    · rcases List.mem_append.1 hb' with hb' | hb'
      · exact ⟨hs _ (hW.plain b' hb' hne).1, blockAt_mono (hW.plain b' hb' hne).2 hle'⟩
      · have e : b' = _ := congrArg RBlock.b (List.mem_singleton.1 hb'); subst e; exact ⟨hk, hbl⟩
    · rcases List.mem_append.1 hr with hr | hr
      · exact (hW.nested r hr ha hl).mono hs hle'
      · obtain rfl := List.mem_singleton.1 hr; simp [RBlock.plain] at ha
  | nested hA hp hty hD hRef hExt hleq ih =>
    obtain ⟨tbl, h, hW0⟩ := ih
    obtain ⟨-, haux, -, -, -, -, -, -, -, -, -, hpre, -, -⟩ := id hp
    have hI := Inv0.litsPre hpre h
    have hW := hW0.mono (fun _ => id) (le_litsPre hpre)
    obtain ⟨tbl', hs, h3, hle, hfrN, hone⟩ := hO.nested hA hI hW hp hty hD hRef hExt
    have hle' : _ ≤ _ := hle.trans (le_litsEq hleq)
    refine ⟨tbl', Inv0.litsEq hleq h3, ⟨?_, fun r' hr' ha hl => ?_, ?_⟩⟩
    · exact (hW.plain.mono hs hle').nested _ haux
    · rcases List.mem_append.1 hr' with hr' | hr'
      · exact (hW.nested r' hr' ha hl).mono hs hle'
      · obtain rfl := List.mem_singleton.1 hr'; exact (hone hl).mono (fun _ => id) (le_litsEq hleq)
    · exact contsDisj_nested hI hW haux hfrN (fun hl => (userData_of_B hD))
  | quotU _ hq _ _ _ _ _ =>
    exact absurd (hq `Quot (by simp [quotNamesK])) (coreNames_declared `Quot (by simp [coreNames]))
  | quotAgain _ hq _ =>
    exact absurd (hq `Quot (by simp [quotNamesK])) (coreNames_declared `Quot (by simp [coreNames]))

/-! ## The checking environments -/

theorem Inv0.types {tbl : List Kind} {u : Nat} :
    ∀ (ts : List Soulgem.Spec.SType) {env env' : VEnv}, Inv0 tbl env → (∀ t ∈ ts, env.IsType u [] t.type) →
      ts.foldlM (fun e t => e.addConst t.name { uvars := u, type := t.type }) env = some env' → Inv0 tbl env'
  | [], _, _, h, _, he => by cases he; exact h
  | t :: ts, env, env', h, hT, he => by
    rw [List.foldlM_cons] at he
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.1 he
    have h' := h.addConst (ci := { uvars := u, type := t.type }) (hT t (List.mem_cons_self ..)) h1
    exact Inv0.types ts h' (fun t' ht' => VEnv.IsType.mono (addConst_le h1) (hT t' (List.mem_cons_of_mem _ ht'))) h2

end Sgcheck.U.Walk
