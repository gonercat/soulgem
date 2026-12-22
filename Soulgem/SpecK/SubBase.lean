module

public import Soulgem.SpecK.Sound
public import Soulgem.Model.Core438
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

/-! # Spec_K over the sub-bases of `Core.coreEnv` (G28) -/

namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested ConLeche

theorem acceptsK_consistent (V : Type u) [SetTheory V] {E : List KDecl} (h : AcceptsK km E) :
    ∃ S env rec, Core.Closed S ∧ AdmitsK km (Core.coreEnvOfK km.prof S) E env rec ∧
      ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false := by
  obtain ⟨S, hS, env, rec, H⟩ := h
  exact ⟨S, env, rec, hS, H, Core.consistency_subK V km.prof S hS H.toAdmits⟩

theorem addQuot_none_of_core {kp : Soulgem.Spec.KProfile} {env : VEnv} {rec : List RBlock} (H : Admits kp Core.coreEnv env rec) :
    Spec.addQuotK kp env = none := by
  cases h : Spec.addQuotK kp env with
  | none => rfl
  | some env' =>
    obtain ⟨hf, -, -⟩ := QuotId.addQuot_spec h
    cases hc : Core.coreEnv.constants `Quot with
    | none => exact absurd hc (by decide +kernel)
    | some ci =>
      have := (admits_le H).1 hc
      rw [hf `Quot (by simp [QuotId.quotNames])] at this
      cases this

theorem coreAt_of_holds {base : VEnv} (h : ∀ n ∈ gateNames, base.constants n ≠ none) :
    coreAt base = fun _ => true := by
  funext n
  unfold coreAt
  cases hn : gateNames.contains n
  · rfl
  · have hm : n ∈ gateNames := List.contains_iff_mem.mp hn
    cases hc : base.constants n with
    | none => exact absurd hc (h n hm)
    | some _ => rfl

theorem coreAt_coreEnv : coreAt Core.coreEnv = fun _ => true :=
  coreAt_of_holds (by decide +kernel)

theorem recViewG_coreEnv (E : List KDecl) (rec : List RBlock) :
    recViewG km (coreAt Core.coreEnv) E rec = recView km E rec := by
  rw [coreAt_coreEnv]; rfl

theorem quot_premise_false_coreEnv : ¬ ∀ c ∈ quotNamesK, Core.coreEnv.constants c = none := fun h =>
  absurd (h `Quot (by simp [quotNamesK])) (by decide +kernel)

theorem coreEnv_holds_quot : ∀ c ∈ quotNamesK, Core.coreEnv.constants c ≠ none := by
  decide +kernel

theorem siteOf_closed {kp : Soulgem.Spec.KProfile} (rec : List RBlock) (core : Name → Bool) (hI : core `Iff = false)
    (hN : core `Nonempty = false) (S : Name) : siteOf kp core rec S = rec.findSome? (siteOfBlock kp S) := by
  simp only [siteOf, hI, hN, Bool.false_and, Bool.false_eq_true, ite_false]

end Soulgem.SpecK
