module

public import Soulgem.Spec.Env
public import Lean4Lean.Theory.Typing.Lemmas
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # The one-member structure-η rule reads its fields through `projVM 0` -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean

variable (b : SBlock)

/-- The frozen pre-S1 eta rules: the one-member rule, then one per member of a larger block. -/
def etaRulesOld (kp : Soulgem.Spec.KProfile) : List VDefEq :=
  (b.etaRule kp).toList ++ (List.range b.ntypes).filterMap (b.etaRuleM kp)

/-- The environment after a plain block without `etaRuleS` (`addEta` over `etaRulesOld`). -/
def addEtaOld (kp : Soulgem.Spec.KProfile) (env : VEnv) : VEnv := (b.etaRulesOld kp).foldl VEnv.addDefEq env

theorem largeK_and_neverZero (kp : Soulgem.Spec.KProfile) :
    (b.largeK kp && b.level.isNeverZero) = (b.large && b.level.isNeverZero) := by
  cases h : b.level.isNeverZero
  · simp
  · have hl : b.large = true := by unfold SBlock.large; rw [h]; rfl
    unfold SBlock.largeK
    cases kp.largeEta <;> simp [hl]

def hasD2 (c : SCtor) : Bool :=
  (List.range c.fields.length).any fun i =>
    c.fieldDep i && b.large && b.level.isNeverZero && !c.substField i

def fieldAt (kp : Soulgem.Spec.KProfile) (c : SCtor) (d : Nat) (y : VExpr) (i : Nat) : VExpr :=
  let n := b.nparams
  let f := c.fields[i]!
  if !c.fieldDep i then b.place' (n + i) d d f.ty
  else subst (fun k => if k < i then b.projVM kp 0 c d y (i - 1 - k) else var d (n - 1 - (k - i))) f.ty

theorem etaRuleS_shape {kp : Soulgem.Spec.KProfile} {c : SCtor} (hc : b.etaCtor? kp = some c) :
    ∃ rO rS, b.etaRule kp = some rO ∧ b.etaRuleS kp = some rS ∧
      rO.uvars = rS.uvars ∧ rO.lhs = rS.lhs ∧ rO.type = rS.type := by
  unfold etaRule etaRuleS
  rw [hc]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

def ParamCtx (Γ : List VExpr) (d : Nat) : Prop :=
  Γ.length = d ∧ b.nparams ≤ d ∧ (Γ.drop (d - b.nparams)).reverse = b.params

end SBlock

open Lean4Lean SBlock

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

theorem addEtaOld_le_addEta {kp : Soulgem.Spec.KProfile} (b : SBlock) (env : VEnv) : b.addEtaOld kp env ≤ b.addEta kp env where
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

theorem isDefEq_old_le_new_F1 {envO envN : VEnv} {U : Nat} (hle : envO ≤ envN) {Γ : List VExpr}
    {e e' A : VExpr} (h : envO.IsDefEq U Γ e e' A) : envN.IsDefEq U Γ e e' A :=
  h.mono hle



end Soulgem.Spec
