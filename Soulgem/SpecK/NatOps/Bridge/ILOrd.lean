-- Placed from a generated file (sha256 b97f9364d3ae1eed),
-- then edited here in place for core entries (natops-wf ilcore, spec eb94354): this file is the source now, and
-- the soulgem r7 copy is history; re-placing it would drop the core-entry cases.
module

public import Soulgem.SpecK.NatOps.Bridge.ILAny
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level

@[expose] public section

/-! # The order premise from `AdmitsK` (kname r9)

`il_any`'s order premise `OrdOK` (a closure entry's direct references are declared by earlier closure entries of the
log) follows from the admitted log itself. Every `AdmitsK` step carries G27's `stagesK` (Defs.lean `stagesKP`): each
constant and projection structure of the entry's terms is declared by an earlier entry. Each admitting step of a
closure entry adds its names fresh, or for a core block or axiom is fresh in the log (`coreLogK`), and every name
an entry declares stays present, so no earlier entry declares a closure entry's names (`admitsK_noRep`). This holds
for `Eq`, whose names `base` holds from the start: a user entry reading `Eq` needs an earlier entry declaring it.
With `hsub` (the closure's own entries are in the log) the earlier declaring entry is the closure's own. `refsN`
counts `stagesK`'s references and, for a Nat literal, the Nat block's names; the decided facts `natB`/`natOwnB` put
those after `Nat` itself, which the entry references. A string literal's names are in no `refsN`, so `fineB` refuses a closure
holding one: the theorems here do not apply to it (G29, the kernel admits string literals before `String.ofList`). -/

namespace Soulgem.SpecK.Transfer

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.BlockModel

/-! ## `stagesK` reads every reference of an entry's terms -/

theorem scope_ref {ok : Name → Bool} {d : Name} : ∀ {own : List Name} {e : Expr}, scopeKP ok own e = true →
    scopeKP (· != d) [] e = false → ok d = true ∨ d ∈ own
  | own, .const c _, h, h' => by
    simp only [scopeKP, Bool.or_eq_true, List.contains_iff_mem] at h
    have hc : c = d := by simpa [scopeKP] using h'
    subst hc; exact h
  | own, .app f a, h, h' => by
    simp only [scopeKP, Bool.and_eq_true, Bool.and_eq_false_iff] at h h'
    exact h'.elim (scope_ref h.1) (scope_ref h.2)
  | own, .lam _ t b _, h, h' => by
    simp only [scopeKP, Bool.and_eq_true, Bool.and_eq_false_iff] at h h'
    exact h'.elim (scope_ref h.1) (scope_ref h.2)
  | own, .forallE _ t b _, h, h' => by
    simp only [scopeKP, Bool.and_eq_true, Bool.and_eq_false_iff] at h h'
    exact h'.elim (scope_ref h.1) (scope_ref h.2)
  | own, .letE _ t v b _, h, h' => by
    simp only [scopeKP, Bool.and_eq_true, Bool.and_eq_false_iff] at h h'
    exact h'.elim (fun h' => h'.elim (scope_ref h.1.1) (scope_ref h.1.2)) (scope_ref h.2)
  | own, .mdata _ e, h, h' => by simp only [scopeKP] at h h'; exact scope_ref h h'
  | own, .proj S _ e, h, h' => by
    simp only [scopeKP, Bool.and_eq_true, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h h'
    rcases h' with rfl | h'
    · exact .inl h.1
    · exact scope_ref h.2 h'
  | _, .bvar _, _, h' => by simp [scopeKP] at h'
  | _, .fvar _, _, h' => by simp [scopeKP] at h'
  | _, .mvar _, _, h' => by simp [scopeKP] at h'
  | _, .sort _, _, h' => by simp [scopeKP] at h'
  | _, .lit _, _, h' => by simp [scopeKP] at h'

/-- A reference `stagesK` reads in an entry's terms, not the entry's own, is declared by the log before it. -/
theorem stages_ref {ok : Name → Bool} {k : KDecl} (h : stagesKP ok k.decl = true) {d : Name} (hd : d ∉ ownN k) :
    ∀ e ∈ termsOf k, stRef d e = true → ok d = true := by
  intro e he hr
  simp only [stRef, Bool.not_eq_true'] at hr
  obtain ⟨decl, recs⟩ := k
  simp only [termsOf, ownN] at he hd
  dsimp only at h
  cases decl with
  | defnDecl v =>
    simp only [stagesKP, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact (scope_ref h.1 hr).resolve_right (by simp)
    · rw [List.mem_singleton.mp he] at hr; exact (scope_ref h.2 hr).resolve_right (by simp)
  | thmDecl v =>
    simp only [stagesKP, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact (scope_ref h.1 hr).resolve_right (by simp)
    · rw [List.mem_singleton.mp he] at hr; exact (scope_ref h.2 hr).resolve_right (by simp)
  | opaqueDecl v =>
    simp only [stagesKP, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact (scope_ref h.1 hr).resolve_right (by simp)
    · rw [List.mem_singleton.mp he] at hr; exact (scope_ref h.2 hr).resolve_right (by simp)
  | inductDecl lps nps tys u =>
    simp only [stagesKP, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
    rcases List.mem_cons.mp he with rfl | he
    · exact (scope_ref (h.1 _ ht) hr).resolve_right (by simp)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      exact (scope_ref (h.2 t ht c hc) hr).resolve_right fun hm =>
        hd (List.mem_append_left _ (List.mem_append_left _ hm))
  | axiomDecl v =>
    simp only [stagesKP] at h
    rw [List.mem_singleton.mp he] at hr; exact (scope_ref h hr).resolve_right (by simp)
  | quotDecl => cases he
  | mutualDefnDecl => cases he

/-- The stage check an admitted entry passed against the entries before it, or the nested step's route test. A nested
step's `stagesNestedK` reads the auxiliary translation, so arguments of replaced occurrences are not covered
; a closure entry cannot be admitted that way (`nested_closure_false`). -/
def StagesOrNested (E : List KDecl) (k : KDecl) : Prop :=
  stagesK E k.decl = true ∨
    ∃ lps nps tys recs, k = ⟨.inductDecl lps nps tys false, recs⟩ ∧ notNested E nps tys = false

def isIndK (k : KDecl) : Bool :=
  match k.decl with
  | .inductDecl .. => true
  | _ => false

/-- Where `NoRepK` is asked: a closure kind, or any inductive entry (`coreLogK`, `plain` and `nested` are fresh). -/
def kindN (k : KDecl) : Bool := kindOK k || isIndK k

/-- Every entry of an admitted log passed `stagesK` against the entries before it (`coreLogK` carries it for a core
block and an axiom; a `.quotDecl` has no terms). -/
theorem stages_of_admitsK {base : VEnv} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hA : AdmitsK base E env rec) : ∀ E₁ k E₂, E = E₁ ++ k :: E₂ → StagesOrNested E₁ k := by
  induction hA with
  | base => intro E₁ k E₂ h; exact absurd h (by simp)
  | @core E env rec k n _ _ _ hlog _ ih =>
    intro E₁ k' E₂ h
    rcases List.eq_nil_or_concat E₂ with rfl | ⟨L, b, rfl⟩
    · obtain ⟨rfl, hk⟩ := List.append_inj' h rfl
      cases List.singleton_inj.mp hk
      refine Or.inl ?_
      revert hlog; unfold coreLogK; split
      · next hq => intro; rw [hq]; rfl
      · simp only [Bool.and_eq_true]; exact fun h => h.1.1.2
      · simp only [Bool.and_eq_true]; exact fun h => h.2
      · intro h; cases h
    · have h' : E ++ [k] = (E₁ ++ k' :: L) ++ [b] := by rw [h]; simp
      exact ih E₁ k' L (List.append_inj' h' rfl).1
  | defn _ _ _ _ _ hst _ _ _ ih => exact snoc_stages (Or.inl hst) ih
  | thm _ _ _ _ hst _ _ _ ih => exact snoc_stages (Or.inl hst) ih
  | opaq _ _ _ _ _ hst _ _ _ ih => exact snoc_stages (Or.inl hst) ih
  | plain _ _ _ _ _ _ _ _ hst _ _ _ _ ih => exact snoc_stages (Or.inl hst) ih
  | nested _ _ _ hnn _ _ _ _ _ _ _ _ _ _ _ _ ih => exact snoc_stages (Or.inr ⟨_, _, _, _, rfl, hnn⟩) ih
  | quotU _ _ _ _ _ _ _ ih => exact snoc_stages (Or.inl rfl) ih
  | quotAgain _ _ _ ih => exact snoc_stages (Or.inl rfl) ih
where
  snoc_stages {E : List KDecl} {k : KDecl} (hst : StagesOrNested E k)
      (ih : ∀ E₁ k E₂, E = E₁ ++ k :: E₂ → StagesOrNested E₁ k) :
      ∀ E₁ k' E₂, E ++ [k] = E₁ ++ k' :: E₂ → StagesOrNested E₁ k' := by
    intro E₁ k' E₂ h
    rcases List.eq_nil_or_concat E₂ with rfl | ⟨L, b, rfl⟩
    · obtain ⟨rfl, hk⟩ := List.append_inj' h rfl
      cases List.singleton_inj.mp hk
      exact hst
    · have h' : E ++ [k] = (E₁ ++ k' :: L) ++ [b] := by rw [h]; simp
      exact ih E₁ k' L (List.append_inj' h' rfl).1

/-! ## Names declared once -/

/-- A closure-kind entry declares no name an earlier entry declares. -/
def NoRepK (E : List KDecl) : Prop :=
  ∀ E₁ k E₂, E = E₁ ++ k :: E₂ → kindN k = true → ∀ x ∈ declNamesK k, ∀ i ∈ E₁, x ∉ declNamesK i

/-- Every name an entry of the log declares is present. -/
def PresLogK (E : List KDecl) (env : VEnv) : Prop := ∀ k ∈ E, ∀ x ∈ declNamesK k, env.constants x ≠ none

theorem NoRepK.snoc {E : List KDecl} {k : KDecl} (h : NoRepK E)
    (hk : kindN k = true → ∀ x ∈ declNamesK k, ∀ i ∈ E, x ∉ declNamesK i) : NoRepK (E ++ [k]) := by
  intro E₁ k₁ E₂ he
  rcases List.eq_nil_or_concat E₂ with rfl | ⟨L, b, rfl⟩
  · obtain ⟨rfl, hk1⟩ := List.append_inj' he rfl
    cases List.singleton_inj.mp hk1
    exact hk
  · have he' : E ++ [k] = (E₁ ++ k₁ :: L) ++ [b] := by rw [he]; simp
    exact h E₁ k₁ L (List.append_inj' he' rfl).1

theorem PresLogK.grow {E : List KDecl} {env env' : VEnv} (h : PresLogK E env) (hle : env ≤ env') : PresLogK E env' :=
  fun k hk x hx => present_of_le hle (h k hk x hx)

theorem PresLogK.snoc {E : List KDecl} {k : KDecl} {env : VEnv} (h : PresLogK E env)
    (hk : ∀ x ∈ declNamesK k, env.constants x ≠ none) : PresLogK (E ++ [k]) env := by
  intro k' hk' x hx
  rcases List.mem_append.mp hk' with hk' | hk'
  · exact h k' hk' x hx
  · rw [List.mem_singleton.mp hk'] at hx; exact hk x hx

/-- One admitting step: the entry's names fresh before it, present after it. -/
theorem nr_step {E : List KDecl} {k : KDecl} {env env₁ : VEnv}
    (ih : NoRepK E ∧ PresLogK E env) (hle : env ≤ env₁) (hfr : ∀ x ∈ declNamesK k, env.constants x = none)
    (hnew : ∀ x ∈ declNamesK k, env₁.constants x ≠ none) : NoRepK (E ++ [k]) ∧ PresLogK (E ++ [k]) env₁ :=
  ⟨ih.1.snoc fun _ x hx i hi hxi => ih.2 i hi x hxi (hfr x hx), (ih.2.grow hle).snoc hnew⟩

theorem nr_grow {E : List KDecl} {env env' : VEnv} (h : NoRepK E ∧ PresLogK E env) (hle : env ≤ env') :
    NoRepK E ∧ PresLogK E env' := ⟨h.1, h.2.grow hle⟩

theorem declNamesK_const {d : Declaration} {y x : Name} (hd : declNamesK ⟨d, []⟩ = [y]) (hx : x ∈ declNamesK ⟨d, []⟩) :
    x = y := by rw [hd] at hx; exact List.mem_singleton.mp hx

/-- An inductive entry's names: its types, its constructors, its kernel recursors. -/
theorem mem_declNamesK_ind {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool} {recs : List KRec}
    {x : Name} (hx : x ∈ declNamesK ⟨.inductDecl lps nps tys u, recs⟩) :
    x ∈ tys.map (·.name) ∨ x ∈ (tys.map fun t => t.ctors.map (·.name)).flatten ∨ x ∈ recs.map (·.name) := by
  simp only [declNamesK, List.mem_append, List.mem_flatMap, List.mem_cons] at hx
  rcases hx with ⟨t, ht, rfl | hc⟩ | hr
  · exact .inl (List.mem_map_of_mem ht)
  · exact .inr (.inl (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem ht, hc⟩))
  · exact .inr (.inr hr)

theorem recPinG_names_lt {tr : List Name → Expr → Option VExpr} {b : SBlock} {recs : List KRec} {uv : Nat}
    {f : VExpr → VExpr} (h : recPinG tr b recs uv f = true) : ∀ r ∈ recs, ∃ d < b.ntypes, r.name = b.recName d := by
  intro r hr
  unfold recPinG at h
  simp only [Bool.and_eq_true] at h
  have h3 := List.all_eq_true.mp h.2 r hr
  cases hf : (List.range b.ntypes).find? (fun d => r.name == b.recName d) with
  | none => rw [hf] at h3; cases h3
  | some d => exact ⟨d, List.mem_range.mp (List.mem_of_find?_eq_some hf), beq_iff_eq.mp (show (r.name == b.recName d) = true from (List.find?_eq_some_iff_append.mp hf).1)⟩

/-- A plain entry's names are its block's constants. -/
theorem declNamesK_plain {b : SBlock} {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool}
    {recs : List KRec} (hn : b.types.map (·.name) = tys.map (·.name))
    (hc : b.types.map (fun t => t.ctors.map (·.name)) = tys.map (fun t => t.ctors.map (·.name)))
    (hr : ∀ r ∈ recs, ∃ d < b.ntypes, r.name = b.recName d) :
    ∀ x ∈ declNamesK ⟨.inductDecl lps nps tys u, recs⟩, x ∈ (blockConsts b).map Prod.fst := by
  intro x hx
  rcases mem_declNamesK_ind hx with hx | hx | hx
  · exact own_mem_plain (recs := recs) (u := u) (lps := lps) (nps := nps) hn hc x
      (List.mem_append_left _ (List.mem_append_left _ hx))
  · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hcl
    exact own_mem_plain (recs := recs) (u := u) (lps := lps) (nps := nps) hn hc _
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc'⟩, rfl⟩)))
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hx
    obtain ⟨d, hd, he⟩ := hr r hr'
    simp only [blockConsts, typeConsts, ctorConsts, recConsts, List.map_append, List.map_map, List.mem_append]
    exact .inr (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, he.symm⟩)

/-- A nested entry's names are its record's. -/
theorem declNamesK_nested {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {b : SBlock}
    {tr : Translated} {nuser : Nat} (haux : tr.aux ≠ [])
    (hn : (b.types.take nuser).map (·.name) = tys.map (·.name))
    (hc : (b.types.take nuser).map (fun t => t.ctors.map (·.name)) = tys.map (fun t => t.ctors.map (·.name)))
    (hr : ∀ x, x ∈ recs.map (·.name) ↔ x ∈ (nestedRecs tr b nuser).map (·.name)) :
    ∀ x ∈ declNamesK ⟨.inductDecl lps nps tys false, recs⟩, x ∈ rbNames { b := b, nuser := nuser, tr := tr } := by
  intro x hx
  have hne' : tr.aux.isEmpty = false := by cases h : tr.aux <;> simp_all
  unfold rbNames
  simp only [hne', Bool.false_eq_true, ite_false, List.mem_append]
  rcases mem_declNamesK_ind hx with hx | hx | hx
  · exact .inl (.inl (by rw [hn]; exact hx))
  · refine .inl (.inr ?_)
    rw [flatMap_ctors_names, hc]; exact hx
  · exact .inr ((hr x).mp hx)

/-- A core entry's names are `base`'s. -/
theorem core_inBase {base : VEnv} {k : KDecl} {tr : List Name → Expr → Option VExpr}
    {look : Name → Option (List Name × Expr)} {kv : RecView} {env : VEnv} {rec : List RBlock}
    (hcm : CoreMatches look kv env rec base k.decl) (hpin : coreRecPinB tr base k.decl k.recs = true) :
    ∀ x ∈ declNamesK k, base.constants x ≠ none := by
  obtain ⟨d, recs⟩ := k
  intro x hx
  have hb : ∀ c ∈ declConsts d, base.constants c.1 ≠ none := by
    intro c hc
    rcases hcm with ⟨h, -⟩ | ⟨-, hcs, -⟩
    · subst h; cases hc
    obtain ⟨ci, h1, -⟩ := hcs c hc
    rw [h1]; exact Option.some_ne_none _
  dsimp only at hpin hcm
  cases d with
  | quotDecl =>
    rcases hcm with ⟨-, hq⟩ | ⟨-, -, hm⟩
    · exact hq x hx
    · nomatch hm
  | axiomDecl v =>
    simp only [declNamesK, List.mem_singleton] at hx
    subst hx
    exact hb _ (List.mem_singleton_self _)
  | inductDecl lps nps tys u =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    obtain ⟨-, t, rfl, -⟩ := hm
    rcases mem_declNamesK_ind hx with hx | hx | hx
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      exact hb (t.name, lps, t.type) (by simp [declConsts])
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      have hm : (c.name, lps, c.type) ∈ declConsts (.inductDecl lps nps [t] u) := by
        simp only [declConsts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩))
      exact hb _ hm
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      rw [coreRecPinB_name hpin r hr]
      intro hn
      simp only [coreRecPinB, hn] at hpin
      cases hpin
  | defnDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm
  | thmDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm
  | opaqueDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm
  | mutualDefnDecl v =>
    rcases hcm with ⟨h, -⟩ | ⟨-, -, hm⟩
    · cases h
    · nomatch hm

/-- A closure-kind core entry (a core block or an axiom) passed `freshK` (`coreLogK`). -/
theorem coreLogK_fresh {E : List KDecl} {k : KDecl} (hlog : coreLogK E k = true) (hk : kindN k = true) :
    freshK E k = true := by
  rcases k with ⟨d, recs⟩
  cases d <;> simp only [coreLogK, kindN, kindOK, isIndK, Bool.and_eq_true, Bool.or_eq_true] at hlog hk
  all_goals first | exact hlog.1 | exact hlog.1.1.1 | cases hlog | (rcases hk with hk | hk <;> cases hk)

/-- In an admitted log every declared name is present, and a closure-kind entry declares none an earlier entry
declares: a block or constant step adds its names to an environment that lacks them, and a core entry of a
closure kind is fresh in the log (`coreLogK`). -/
theorem admitsK_noRep {base : VEnv} (hbase : HBase base) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hA : AdmitsK base E env rec) : NoRepK E ∧ PresLogK E env := by
  induction hA with
  | base => exact ⟨fun E₁ k E₂ h => absurd h (by simp), fun k hk => by cases hk⟩
  | @core E env rec k n hprev hcm hpin hlog _ ih =>
    have hle := (AdmitsK.steps hbase hprev).inv.le
    refine ⟨ih.1.snoc fun hk x hx i hi hxi => ?_,
      ih.2.snoc fun x hx => present_of_le hle (core_inBase hcm hpin x hx)⟩
    have hfr := coreLogK_fresh hlog hk
    unfold freshK freshKP at hfr
    have h1 := List.all_eq_true.mp hfr x hx
    rw [show declaredK E x = true from List.any_eq_true.mpr ⟨i, hi, List.contains_iff_mem.mpr hxi⟩] at h1
    cases h1
  | @defn E envP env env' envQ rec dv ci hprev _ himg _ hadd _ hpre _ heq ih =>
    have hD := delta_addConst hadd [ci.toDefEq]
    have hx : ∀ x ∈ declNamesK ⟨.defnDecl dv, []⟩, x = ci.name := fun x hx => by
      rw [declNamesK_const rfl hx, himg.1]
    exact nr_grow (nr_step (nr_grow ih (litsPre_grow hpre).1) hD.le
      (fun x h => by rw [hx x h]; exact hD.fresh _ (List.mem_singleton_self _))
      (fun x h => by
        have hh : ([ci.toDefEq].foldl VEnv.addDefEq env').constants ci.name = some ci.toVConstant :=
          hD.has _ (List.mem_singleton_self _)
        rw [hx x h, hh]; exact Option.some_ne_none _)) (litsEq_grow heq).1
  | @thm E envP env env' envQ rec tv ci hprev himg _ hadd _ hpre _ heq ih =>
    have hD := delta_addConst hadd [ci.toDefEq]
    have hx : ∀ x ∈ declNamesK ⟨.thmDecl tv, []⟩, x = ci.name := fun x hx => by
      rw [declNamesK_const rfl hx, himg.1]
    exact nr_grow (nr_step (nr_grow ih (litsPre_grow hpre).1) hD.le
      (fun x h => by rw [hx x h]; exact hD.fresh _ (List.mem_singleton_self _))
      (fun x h => by
        have hh : ([ci.toDefEq].foldl VEnv.addDefEq env').constants ci.name = some ci.toVConstant :=
          hD.has _ (List.mem_singleton_self _)
        rw [hx x h, hh]; exact Option.some_ne_none _)) (litsEq_grow heq).1
  | @opaq E envP env env' envQ rec ov ci hprev _ himg _ hadd _ hpre _ heq ih =>
    have hD := delta_addConst hadd []
    have hx : ∀ x ∈ declNamesK ⟨.opaqueDecl ov, []⟩, x = ci.name := fun x hx => by
      rw [declNamesK_const rfl hx, himg.1]
    exact nr_grow (nr_step (nr_grow ih (litsPre_grow hpre).1) hD.le
      (fun x h => by rw [hx x h]; exact hD.fresh _ (List.mem_singleton_self _))
      (fun x h => by
        have hh : (([] : List VDefEq).foldl VEnv.addDefEq env').constants ci.name = some ci.toVConstant :=
          hD.has _ (List.mem_singleton_self _)
        rw [hx x h, hh]; exact Option.some_ne_none _)) (litsEq_grow heq).1
  | @plain E envP env env' envπ envQ rec lps nps tys recs n b hprev hb _ _ hadd hpin _ _ _ hpre _ hpiE heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have hD := delta_plain hadd tys
    have hm := declNamesK_plain (u := false) (lps := lps) (nps := nps) (buildK_names hb) (buildK_ctorNames hb)
      (by unfold plainPin recPinB at hpin; split at hpin <;> exact recPinG_names_lt hpin)
    exact nr_grow (nr_step (nr_grow ih (litsPre_grow hpre).1) hD.le
      (fun x h => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hm x h)
        exact hD.fresh p hp)
      (fun x h => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hm x h)
        rw [hD.has p hp]; exact Option.some_ne_none _)) ((piEnvK_grow hpiE).trans (litsEq_grow heq)).1
  | @nested E envP env env' envπ envQ rec lps nps tys recs n ud b tr fams hprev hne haux _ hnwf hadd himg _ _ hpin _ _
      hpre _ hpiE heq ih =>
    simp only [coreAt_of_hbase hbase] at *
    have hnm := nested_names hne
    have hS := (AdmitsK.steps hbase hprev).grow (litsPre_grow hpre)
    have hs : Step base E env rec (E ++ [⟨.inductDecl lps nps tys false, recs⟩])
        (addCertified tr b ud.types.length rec fams env') (rec ++ [{ b := b, nuser := ud.types.length, tr := tr }]) :=
      .nested haux (nestedE_auxHeads hne) hnm (nested_nuser_le hne hnwf himg) hadd
    have hm := declNamesK_nested (lps := lps) (nps := nps) haux hnm (nestedE_ctorNames hne) (nestedPin_names hpin)
    exact nr_grow (nr_step (nr_grow ih (litsPre_grow hpre).1) hs.le
      (fun x h => RFresh.rbNames (nested_fresh haux hadd) x (hm x h))
      (fun x h => (hs.gain_iff hS.inv hS.inv2 rfl rfl x).mpr (.inr (.inl ⟨_, List.mem_singleton_self _, hm x h⟩))))
      ((piEnvK_grow hpiE).trans (litsEq_grow heq)).1
  | quotU _ hq _ _ _ _ _ _ => exact (hbase_quot hbase hq).elim
  | quotAgain _ hq _ _ => exact (hbase_quot hbase hq).elim

/-! ## `OrdOK` from the admitted log -/

/-- Decided of the closure: each entry's own names are names it declares. -/
def ownDeclB (X : List KDecl) : Bool := X.all fun j => (ownN j).all (declNamesK j).contains

/-- Decided of the closure: an entry holding a Nat literal and not owning a Nat-block name of the closure references
`Nat` itself, which is a closure name it does not own. -/
def natB (zNs : List Name) (X : List KDecl) : Bool :=
  X.all fun j => !(termsOf j).any natLitIn || natBlock.all fun d => !zNs.contains d || (ownN j).contains d ||
    (zNs.contains ``Nat && !(ownN j).contains ``Nat && (termsOf j).any (stRef ``Nat))

/-- `e` holds a string literal (each closure is checked for none, since `il_any` does not
apply to one: G29). -/
def strLitIn : Expr → Bool
  | .lit (.strVal _) => true
  | .app f a => strLitIn f || strLitIn a
  | .lam _ t b _ => strLitIn t || strLitIn b
  | .forallE _ t b _ => strLitIn t || strLitIn b
  | .letE _ t v b _ => strLitIn t || strLitIn v || strLitIn b
  | .mdata _ e => strLitIn e
  | .proj _ _ e => strLitIn e
  | _ => false

/-- Control: `strLitIn` sees a literal under an application, so each closure's `zE_noStr` could have failed. -/
theorem strLitIn_control : strLitIn (.app (.const .anonymous []) (.lit (.strVal "a"))) = true := rfl

/-- Decided of the closure: the entry owning `Nat` owns the Nat block's names. -/
def natOwnB (X : List KDecl) : Bool := X.all fun i => !(ownN i).contains ``Nat || natBlock.all (ownN i).contains

/-! ## A nested step cannot admit a closure entry -/

theorem nestedAppK_mono {np np' : Name → Option Nat} {Q : Name → Prop}
    (h : ∀ c, Q c → ∀ p, np' c = some p → np c = some p) {ns : List Name} {e : Expr} (he : Good Q e)
    (hn : nestedAppK np' ns e = true) : nestedAppK np ns e = true := by
  unfold nestedAppK at hn ⊢
  have hf := (good_spine he).1
  generalize spine e = p at hf hn ⊢
  obtain ⟨f, as⟩ := p
  cases f with
  | const c us =>
    dsimp only at hf hn ⊢
    cases hc : np' c with
    | none => rw [hc] at hn; cases hn
    | some q => rw [hc] at hn; rw [h c hf q hc]; exact hn
  | _ => simp at hn

theorem hasNestedK_mono {np np' : Name → Option Nat} {Q : Name → Prop}
    (h : ∀ c, Q c → ∀ p, np' c = some p → np c = some p) (ns : List Name) :
    ∀ {e : Expr}, Good Q e → hasNestedK np' ns e = true → hasNestedK np ns e = true
  | .app f a, he, hn => by
    simp only [hasNestedK, Bool.or_eq_true] at hn ⊢
    rcases hn with (hn | hn) | hn
    · exact .inl (.inl (nestedAppK_mono h he hn))
    · exact .inl (.inr (hasNestedK_mono h ns he.1 hn))
    · exact .inr (hasNestedK_mono h ns he.2 hn)
  | .lam _ t b _, he, hn => by
    simp only [hasNestedK, Bool.or_eq_true] at hn ⊢
    rcases hn with hn | hn
    · exact .inl (hasNestedK_mono h ns he.1 hn)
    · exact .inr (hasNestedK_mono h ns he.2 hn)
  | .forallE _ t b _, he, hn => by
    simp only [hasNestedK, Bool.or_eq_true] at hn ⊢
    rcases hn with hn | hn
    · exact .inl (hasNestedK_mono h ns he.1 hn)
    · exact .inr (hasNestedK_mono h ns he.2 hn)
  | .letE _ t v b _, he, hn => by
    simp only [hasNestedK, Bool.or_eq_true] at hn ⊢
    rcases hn with (hn | hn) | hn
    · exact .inl (.inl (hasNestedK_mono h ns he.1 hn))
    · exact .inl (.inr (hasNestedK_mono h ns he.2.1 hn))
    · exact .inr (hasNestedK_mono h ns he.2.2 hn)
  | .mdata _ e, he, hn => by
    simp only [hasNestedK] at hn ⊢; exact hasNestedK_mono h ns he hn
  | .proj _ _ e, he, hn => by
    simp only [hasNestedK] at hn ⊢; exact hasNestedK_mono h ns he.2 hn
  | .bvar _, _, hn => by simp [hasNestedK] at hn
  | .fvar _, _, hn => by simp [hasNestedK] at hn
  | .mvar _, _, hn => by simp [hasNestedK] at hn
  | .sort _, _, hn => by simp [hasNestedK] at hn
  | .const _ _, _, hn => by simp [hasNestedK] at hn
  | .lit _, _, hn => by simp [hasNestedK] at hn

/-- A route test that finds no nested occurrence with more parameter counts known finds none with fewer. -/
theorem notNestedP_mono {np np' : Name → Option Nat} {Q : Name → Prop}
    (h : ∀ c, Q c → ∀ p, np' c = some p → np c = some p) {nps : Nat} {tys : List InductiveType}
    (htys : ∀ t ∈ tys, ∀ c ∈ t.ctors, Good Q c.type) (hn : notNestedP np nps tys = true) :
    notNestedP np' nps tys = true := by
  unfold notNestedP at hn ⊢
  simp only [List.all_eq_true] at hn ⊢
  intro t ht c hc
  have hn' := hn t ht c hc
  cases hd : dropPis nps c.type with
  | none => rw [hd] at hn'; exact hn'
  | some e =>
    rw [hd] at hn'
    dsimp only at hn' ⊢
    cases hb : hasNestedK np' (tys.map (·.name)) e with
    | false => rfl
    | true =>
      rw [hasNestedK_mono h _ (good_dropPis nps (htys t ht c hc) hd) hb] at hn'
      cases hn'

theorem ipo_aux {p : Nat} {c : Name} :
    ∀ (ds : List Declaration) (acc : Option Nat),
      ds.foldl (fun acc d => match d with
        | .inductDecl _ nps tys _ => if tys.any (·.name == c) then some nps else acc
        | _ => acc) acc = some p →
      acc = some p ∨ ∃ d ∈ ds, ∃ lps tys u, d = .inductDecl lps p tys u ∧ tys.any (·.name == c) = true
  | [], acc, h => .inl h
  | d :: ds, acc, h => by
    simp only [List.foldl_cons] at h
    cases d with
    | inductDecl lps nps tys u =>
      dsimp only at h
      by_cases hany : tys.any (·.name == c) = true
      · rw [ite_eq_left hany] at h
        rcases ipo_aux ds _ h with h1 | ⟨d', hd', hd'p⟩
        · exact .inr ⟨_, .head _, lps, tys, u, by rw [Option.some.inj h1], hany⟩
        · exact .inr ⟨d', .tail _ hd', hd'p⟩
      · rw [ite_eq_right hany] at h
        rcases ipo_aux ds _ h with h1 | ⟨d', hd', hd'p⟩
        · exact .inl h1
        · exact .inr ⟨d', .tail _ hd', hd'p⟩
    | _ =>
      dsimp only at h
      rcases ipo_aux ds _ h with h1 | ⟨d', hd', hd'p⟩
      · exact .inl h1
      · exact .inr ⟨d', .tail _ hd', hd'p⟩

theorem ipo_some {ds : List Declaration} {c : Name} {p : Nat} (h : indParamsOf ds c = some p) :
    ∃ d ∈ ds, ∃ lps tys u, d = .inductDecl lps p tys u ∧ tys.any (·.name == c) = true := by
  rcases ipo_aux ds none h with h1 | h1
  · cases h1
  · exact h1

theorem ipo_unique {c : Name} {d0 : Declaration} {p : Nat} (hd0 : ∃ lps tys u, d0 = .inductDecl lps p tys u ∧
      tys.any (·.name == c) = true) :
    ∀ (ds : List Declaration) (acc : Option Nat),
      (∀ d ∈ ds, (∃ lps nps tys u, d = .inductDecl lps nps tys u ∧ tys.any (·.name == c) = true) → d = d0) →
      (acc = some p ∨ (acc = none ∧ d0 ∈ ds)) →
      ds.foldl (fun acc d => match d with
        | .inductDecl _ nps tys _ => if tys.any (·.name == c) then some nps else acc
        | _ => acc) acc = some p
  | [], acc, _, h => by
    rcases h with h | ⟨-, h⟩
    · exact h
    · cases h
  | d :: ds, acc, hu, h => by
    simp only [List.foldl_cons]
    have hd : ∀ d' ∈ ds, (∃ lps nps tys u, d' = .inductDecl lps nps tys u ∧ tys.any (·.name == c) = true) → d' = d0 :=
      fun d' hd' => hu d' (.tail _ hd')
    obtain ⟨lps0, tys0, u0, hd0e, hany0⟩ := hd0
    apply ipo_unique ⟨lps0, tys0, u0, hd0e, hany0⟩ ds _ hd
    cases d with
    | inductDecl lps nps tys u =>
      by_cases hany : tys.any (·.name == c) = true
      · have := hu _ (.head _) ⟨lps, nps, tys, u, rfl, hany⟩
        rw [hd0e] at this
        simp only [Declaration.inductDecl.injEq] at this
        simp only [ite_eq_left hany]
        exact .inl (by rw [this.2.1])
      · simp only [ite_eq_right hany]
        rcases h with h | ⟨h, hm⟩
        · exact .inl h
        · refine .inr ⟨h, ?_⟩
          rcases List.mem_cons.mp hm with hm | hm
          · rw [hd0e] at hm; simp only [Declaration.inductDecl.injEq] at hm
            exact absurd (by rw [← hm.2.2.1]; exact hany0) hany
          · exact hm
    | _ =>
      dsimp only
      rcases h with h | ⟨h, hm⟩
      · exact .inl h
      · refine .inr ⟨h, ?_⟩
        rcases List.mem_cons.mp hm with hm | hm
        · rw [hd0e] at hm; cases hm
        · exact hm

/-- An inductive entry declares its types' names. -/
theorem mem_declNamesK_types {lps : List Name} {nps : Nat} {tys : List InductiveType} {u : Bool} {recs : List KRec}
    {c : Name} (h : tys.any (·.name == c) = true) : c ∈ declNamesK ⟨.inductDecl lps nps tys u, recs⟩ := by
  obtain ⟨t, ht, hc⟩ := List.any_eq_true.mp h
  simp only [declNamesK, List.mem_append, List.mem_flatMap, List.mem_cons]
  exact .inl ⟨t, ht, .inl (beq_iff_eq.mp hc).symm⟩

theorem noRep_unique {E : List KDecl} (h : NoRepK E) {i1 i2 : KDecl} (h1 : i1 ∈ E) (h2 : i2 ∈ E)
    (k1 : kindN i1 = true) (k2 : kindN i2 = true) {x : Name} (hx1 : x ∈ declNamesK i1) (hx2 : x ∈ declNamesK i2) :
    i1 = i2 := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem h1
  have h2' : i2 ∈ A ++ i1 :: B := hAB ▸ h2
  rcases List.mem_append.mp h2' with hm | hm
  · exact absurd hx2 (h A i1 B hAB k1 x hx1 i2 hm)
  · rcases List.mem_cons.mp hm with hm | hm
    · exact hm.symm
    · obtain ⟨B1, B2, hB⟩ := List.append_of_mem hm
      exact absurd hx1 (h (A ++ i1 :: B1) i2 B2 (by rw [hAB, hB]; simp) k2 x hx2 i1
        (List.mem_append_right _ (.head _)))

/-- A closure entry `j` is not admitted by the nested step: its route test, at the log before it, finds no
nested occurrence, because the parameter counts the log knows at `j`'s constants are the closure's. -/
theorem nested_closure_false {base : VEnv} {zNs : List Name} {X E : List KDecl} {xenv : VEnv} {xrec : List RBlock}
    (hF : Fine base zNs X xenv xrec) (hNR : NoRepK E) (hsub : ∀ j ∈ X, j ∈ E) (hown : ownDeclB X = true)
    {E₁ E₂ : List KDecl} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec}
    (hE : E = E₁ ++ ⟨.inductDecl lps nps tys false, recs⟩ :: E₂) (hjX : ⟨.inductDecl lps nps tys false, recs⟩ ∈ X)
    (hn : notNested E₁ nps tys = false) : False := by
  have hnn := hF.nn _ hjX lps nps tys false rfl
  have hQ : ∀ t ∈ tys, ∀ c ∈ t.ctors, Good (fun d => d ∈ refsN zNs ⟨.inductDecl lps nps tys false, recs⟩ ∨
      d ∈ ownT ⟨.inductDecl lps nps tys false, recs⟩) c.type := fun t ht c hc =>
    hF.terms _ hjX _ (List.mem_flatMap.mpr ⟨t, ht, .tail _ (List.mem_map_of_mem hc)⟩)
  have hkN : ∀ j ∈ X, kindN j = true := fun j hj => by simp [kindN, hF.kind j hj]
  have hmono : ∀ c, (c ∈ refsN zNs ⟨.inductDecl lps nps tys false, recs⟩ ∨
      c ∈ ownT ⟨.inductDecl lps nps tys false, recs⟩) → ∀ p, indParamsOf (E₁.map KDecl.decl) c = some p →
      npX X tys c = some p := by
    intro c hc p hp
    obtain ⟨d, hd, lps', tys', u', hdd, hany⟩ := ipo_some hp
    obtain ⟨⟨dd, rs⟩, hi', rfl⟩ := List.mem_map.mp hd
    simp only at hdd
    subst hdd
    have hci' := mem_declNamesK_types (lps := lps') (nps := p) (u := u') (recs := rs) hany
    have hi'E : (⟨.inductDecl lps' p tys' u', rs⟩ : KDecl) ∈ E := hE ▸ List.mem_append_left _ hi'
    by_cases hown' : c ∈ tys.map (·.name)
    · have hcj : c ∈ declNamesK (⟨.inductDecl lps nps tys false, recs⟩ : KDecl) :=
        mem_declNamesK_types (List.any_eq_true.mpr (by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hown'
          exact ⟨t, ht, by simp⟩))
      exact absurd hci' (hNR E₁ _ E₂ hE (by simp [kindN, kindOK, isIndK]) c hcj _ hi')
    · unfold npX
      rw [ite_eq_right hown']
      have hcr : c ∈ refsN zNs ⟨.inductDecl lps nps tys false, recs⟩ :=
        hc.resolve_right (by simpa [ownT] using hown')
      obtain ⟨i, hiX, hci⟩ := hF.cover c (List.mem_filter.mp hcr).1
      have hcd : c ∈ declNamesK i := by
        simp only [ownDeclB, List.all_eq_true, List.contains_iff_mem] at hown
        exact hown i hiX c hci
      have hii : (⟨.inductDecl lps' p tys' u', rs⟩ : KDecl) = i :=
        noRep_unique hNR hi'E (hsub i hiX) (by simp [kindN, isIndK]) (hkN i hiX) hci' hcd
      have hi'X : (⟨.inductDecl lps' p tys' u', rs⟩ : KDecl) ∈ X := hii ▸ hiX
      refine ipo_unique ⟨lps', tys', u', rfl, hany⟩ _ none ?_ (.inr ⟨rfl, List.mem_map_of_mem hi'X⟩)
      intro d hd hdecl
      obtain ⟨i2, hi2, rfl⟩ := List.mem_map.mp hd
      obtain ⟨l2, n2, t2, u2, hd2, hany2⟩ := hdecl
      have hc2 : c ∈ declNamesK i2 := by
        rcases i2 with ⟨d2, rs2⟩
        simp only at hd2
        subst hd2
        exact mem_declNamesK_types hany2
      have := noRep_unique hNR (hsub i2 hi2) hi'E (hkN i2 hi2) (by simp [kindN, isIndK]) hc2 hci'
      rw [this]
  have := notNestedP_mono hmono hQ hnn
  unfold notNested at hn
  rw [this] at hn
  cases hn

/-- A reference `stagesK` reads is declared by an earlier closure entry of the log. -/
theorem ref_earlier {base : VEnv} (hbase : HBase base) {zNs : List Name} {X E : List KDecl} {env : VEnv}
    {rec : List RBlock} {xenv : VEnv} {xrec : List RBlock} (hF : Fine base zNs X xenv xrec)
    (hA : AdmitsK base E env rec) (hsub : ∀ j ∈ X, j ∈ E) (hown : ownDeclB X = true) {E₁ E₂ : List KDecl}
    {j : KDecl} (hE : E = E₁ ++ j :: E₂) (hjX : j ∈ X) {d : Name} (hz : d ∈ zNs) (hdj : d ∉ ownN j) (hr : ∃ e ∈ termsOf j, stRef d e = true) :
    ∃ i ∈ E₁, i ∈ X ∧ d ∈ ownN i := by
  obtain ⟨e, he, hre⟩ := hr
  have hst : stagesK E₁ j.decl = true := by
    rcases stages_of_admitsK hA E₁ j E₂ hE with h | ⟨lps, nps, tys, recs, hj, hn⟩
    · exact h
    · subst hj
      exact (nested_closure_false hF (admitsK_noRep hbase hA).1 hsub hown hE hjX hn).elim
  have hdec := stages_ref hst hdj e he hre
  simp only [declaredK, List.any_eq_true, List.contains_iff_mem] at hdec
  obtain ⟨i₀, hi₀, hdi₀⟩ := hdec
  obtain ⟨j', hj'X, hdj'⟩ := hF.cover d hz
  refine ⟨j', ?_, hj'X, hdj'⟩
  refine Classical.byContradiction fun hn => ?_
  have hj'E : j' ∈ j :: E₂ := by
    rcases List.mem_append.mp (hE ▸ hsub j' hj'X) with h | h
    · exact absurd h hn
    · exact h
  obtain ⟨M, N, hMN⟩ := List.append_of_mem hj'E
  have hown' : d ∈ declNamesK j' := by
    simp only [ownDeclB, List.all_eq_true, List.contains_iff_mem] at hown
    exact hown j' hj'X d hdj'
  exact (admitsK_noRep hbase hA).1 (E₁ ++ M) j' N (by rw [hE, hMN]; simp) (by simp [kindN, hF.kind j' hj'X]) d hown' i₀
    (List.mem_append_left _ hi₀) hdi₀

/-- `OrdOK` holds for every admitted log holding the closure, from `stagesK` and names declared
once (no premise about the order beyond `AdmitsK`). -/
theorem ordOK_of_admitsK {base : VEnv} (hbase : HBase base) {zNs : List Name} {X E : List KDecl} {env : VEnv}
    {rec : List RBlock} {xenv : VEnv} {xrec : List RBlock} (hF : Fine base zNs X xenv xrec)
    (hA : AdmitsK base E env rec) (hsub : ∀ j ∈ X, j ∈ E) (hown : ownDeclB X = true) (hnat : natB zNs X = true)
    (hnatOwn : natOwnB X = true) : OrdOK zNs X E := by
  have notC : ∀ {l : List Name} {a : Name}, l.contains a = false → a ∉ l := fun h hm => by
    rw [List.contains_iff_mem.mpr hm] at h; cases h
  intro E₁ j E₂ hE hjX d hd
  obtain ⟨hz, hd⟩ := List.mem_filter.mp hd
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.or_eq_true] at hd
  obtain ⟨hdjB, e, he, hst | ⟨hlit, hnb⟩⟩ := hd
  · exact ref_earlier hbase hF hA hsub hown hE hjX hz (notC hdjB) ⟨e, he, hst⟩
  · have hn := List.all_eq_true.mp hnat j hjX
    rw [List.any_eq_true.mpr ⟨e, he, hlit⟩, Bool.not_true, Bool.false_or] at hn
    have hn2 := List.all_eq_true.mp hn d (List.contains_iff_mem.mp hnb)
    rw [List.contains_iff_mem.mpr hz, Bool.not_true, Bool.false_or, hdjB, Bool.false_or] at hn2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hn2
    obtain ⟨⟨hzN, hnN⟩, hrN⟩ := hn2
    obtain ⟨e', he', hr'⟩ := List.any_eq_true.mp hrN
    obtain ⟨i, hi, hiX, hNi⟩ := ref_earlier hbase hF hA hsub hown hE hjX (List.contains_iff_mem.mp hzN)
      (notC hnN) ⟨e', he', hr'⟩
    have ho := List.all_eq_true.mp hnatOwn i hiX
    rw [List.contains_iff_mem.mpr hNi, Bool.not_true, Bool.false_or] at ho
    exact ⟨i, hi, hiX, List.contains_iff_mem.mp (List.all_eq_true.mp ho d (List.contains_iff_mem.mp hnb))⟩

end Soulgem.SpecK.Transfer
