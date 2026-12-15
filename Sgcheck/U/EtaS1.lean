import Soulgem.Spec.Env
import Lean4Lean.Theory.Typing.Lemmas

/-! # The one-member structure-η rule reads its fields through `projVM 0`

Spec holds `SBlock.etaRuleS` and `etaRules = etaRuleS ++ etaRule ++ etaRuleM` (`Soulgem/Spec/Eta.lean`).
`etaRulesOld`/`addEtaOld` below freeze the list without `etaRuleS`, so that the inclusion of the old environment in
the new one is a statement.

`etaRule` reads field `i` with `projV`. When field `i` depends on a field that is itself dependent
(`substField` false, in a large block of never-zero level), `projV`'s motive is the recursor-computed type
`etaFieldTy`, and the rule's right side types only through η on the variable it is stated over.
`projVM 0`, the construction `etaRuleM` already uses for blocks of two or more members, substitutes the earlier
projections into the field type, which types by ι alone.

Proved here: `addEtaOld_le_addEta` (the block's environment without `etaRuleS` is below the one with it) and
`isDefEq_old_le_new_F1` (every judgment of the old environment holds in the new), with no `Ordered` hypothesis;
`isDefEq_of_sim` and `isDefEq_addDefEq_of_derivable` (a derivable equation adds no judgment). Proved in EtaTyped2.lean
(with `env₁.Ordered` and `env₁.InjChain`): `projVM0_typed`, `etaRuleS_wf`.
Proved in EtaS1b.lean and EtaT2.lean (same hypotheses plus `env₁.Ordered`, `env₁.InjChain`): `projV_defeq_projVM0`,
`etaRule_derivable`, `etaRule_wf_F1` (`etaRule` typed once `etaRuleS` is present, under `Ordered` of the environment
holding `etaRuleS`) and `etaRuleS_eq_etaRule` (the two rules agree off D2 blocks). -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean

variable (b : SBlock)

/-- The eta rules without `etaRuleS` (frozen): the one-member rule, then one per member of a larger block. -/
def etaRulesOld : List VDefEq :=
  b.etaRule.toList ++ (List.range b.ntypes).filterMap b.etaRuleM

/-- The environment after a plain block without `etaRuleS` (`addEta` over `etaRulesOld`). -/
def addEtaOld (env : VEnv) : VEnv := b.etaRulesOld.foldl VEnv.addDefEq env

/-- A block has a dependent field over a dependent earlier field, in a large block of never-zero level (the
fields `projV` reads through `etaFieldTy`). -/
def hasD2 (c : SCtor) : Bool :=
  (List.range c.fields.length).any fun i =>
    c.fieldDep i && b.large && b.level.isNeverZero && !c.substField i

/-- Field `i`'s type at `y` under `d` binders, the earlier fields read through `projVM 0` (`projVM`'s `T`). -/
def fieldAt (c : SCtor) (d : Nat) (y : VExpr) (i : Nat) : VExpr :=
  let n := b.nparams
  let f := c.fields[i]!
  if !c.fieldDep i then b.place' (n + i) d d f.ty
  else subst (fun k => if k < i then b.projVM 0 c d y (i - 1 - k) else var d (n - 1 - (k - i))) f.ty

/-- The two rules differ only in the right side. -/
theorem etaRuleS_shape {c : SCtor} (hc : b.etaCtor? = some c) :
    ∃ rO rS, b.etaRule = some rO ∧ b.etaRuleS = some rS ∧
      rO.uvars = rS.uvars ∧ rO.lhs = rS.lhs ∧ rO.type = rS.type := by
  unfold etaRule etaRuleS
  rw [hc]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

/-- `Γ` is `d` binders whose outermost `nparams` are the block's parameters. -/
def ParamCtx (Γ : List VExpr) (d : Nat) : Prop :=
  Γ.length = d ∧ b.nparams ≤ d ∧ (Γ.drop (d - b.nparams)).reverse = b.params

end SBlock

open Lean4Lean SBlock

/-- A judgment of `env` holds in `env'` when `env'` has `env`'s constants and derives each of `env`'s equations at
every instance. -/
theorem isDefEq_of_sim {env env' : VEnv} {U : Nat}
    (hc : ∀ {n ci}, env.constants n = some ci → env'.constants n = some ci)
    (hd : ∀ {df : VDefEq}, env.defeqs df → ∀ {Γ : List VExpr} {ls : List VLevel},
      (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      env'.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls))
    {Γ : List VExpr} {e e' A : VExpr} (h : env.IsDefEq U Γ e e' A) : env'.IsDefEq U Γ e e' A := by
  induction h with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 => exact .constDF (hc h1) h2 h3 h4 h5
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF _ _ ih1 ih2 => exact .lamDF ih1 ih2
  | forallEDF _ _ ih1 ih2 => exact .forallEDF ih1 ih2
  | defeqDF _ _ ih1 ih2 => exact .defeqDF ih1 ih2
  | beta _ _ ih1 ih2 => exact .beta ih1 ih2
  | eta _ ih => exact .eta ih
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra h1 h2 h3 => exact hd h1 h2 h3

/-- A derivable equation adds no judgment. -/
theorem isDefEq_addDefEq_of_derivable {env : VEnv} {df : VDefEq} {U : Nat}
    (hd : ∀ {Γ : List VExpr} {ls : List VLevel}, (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls))
    {Γ : List VExpr} {e e' A : VExpr} (h : (env.addDefEq df).IsDefEq U Γ e e' A) :
    env.IsDefEq U Γ e e' A :=
  isDefEq_of_sim (env := env.addDefEq df) (env' := env) (fun h => h) 
      (fun {df'} (hdf : df' = df ∨ env.defeqs df') => by
    rcases hdf with rfl | hdf
    · exact hd
    · exact fun hls hlen => .extra hdf hls hlen) h

theorem foldl_addDefEq_constants (l : List VDefEq) (env : VEnv) :
    (l.foldl VEnv.addDefEq env).constants = env.constants := by
  induction l generalizing env with
  | nil => rfl
  | cons d l ih => exact ih _

theorem foldl_addDefEq_defeqs (l : List VDefEq) (env : VEnv) (x : VDefEq) :
    (l.foldl VEnv.addDefEq env).defeqs x ↔ x ∈ l ∨ env.defeqs x := by
  induction l generalizing env with
  | nil => simp
  | cons d l ih =>
    rw [List.foldl_cons, ih]
    show x ∈ l ∨ (x = d ∨ env.defeqs x) ↔ x ∈ d :: l ∨ env.defeqs x
    simp only [List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

/-- The new rules keep every environment fact of the old ones: the block's environment under the old rules is below
the new one. -/
theorem addEtaOld_le_addEta (b : SBlock) (env : VEnv) : b.addEtaOld env ≤ b.addEta env where
  constants h := by
    rw [SBlock.addEta, foldl_addDefEq_constants]
    rwa [SBlock.addEtaOld, foldl_addDefEq_constants] at h
  defeqs h := by
    rw [SBlock.addEtaOld, foldl_addDefEq_defeqs] at h
    rw [SBlock.addEta, foldl_addDefEq_defeqs]
    rcases h with h | h
    · refine .inl ?_
      simp only [SBlock.etaRulesOld, List.mem_append] at h
      simp only [SBlock.etaRules, List.mem_append]
      rcases h with h | h
      · exact .inl (.inr h)
      · exact .inr h
    · exact .inr h

/-- Every judgment of an environment holds in any environment above it; with
`addEtaOld_le_addEta` and the same later steps on both sides, every judgment of the environment with the old rules holds
in the one with the new. No `Ordered`, no `etaRule_derivable`. -/
theorem isDefEq_old_le_new_F1 {envO envN : VEnv} {U : Nat} (hle : envO ≤ envN) {Γ : List VExpr}
    {e e' A : VExpr} (h : envO.IsDefEq U Γ e e' A) : envN.IsDefEq U Γ e e' A :=
  h.mono hle



end Soulgem.Spec
