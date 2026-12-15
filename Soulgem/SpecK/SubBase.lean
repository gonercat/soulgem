import Soulgem.SpecK.Sound
/-! # Spec_K over the sub-bases of `Core.coreEnv`

A log may declare a core name itself (`def Eq`, a `Nonempty` of another shape, an `Eq` with one parameter), which
the kernel accepts because it reads the log as declared. `AcceptsK` admits such a log over the closed group set of core
constants it does not declare (`Core.coreEnvOf`). This file states what that changes: every accepted log is
consistent, the base of the all-groups case is unchanged, and the gate the view reads is open there.
-/

namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested ConLeche

/-- K-3. Every log Spec_K accepts is consistent: its admission over a closed sub-base forgets to Spec's
(`AdmitsK.toAdmits`, base-generic), which is consistent over that sub-base (`Core.consistency_sub`). -/
theorem acceptsK_consistent (V : Type u) [SetTheory V] {E : List KDecl} (h : AcceptsK E) :
    ∃ S env rec, Core.Closed S ∧ AdmitsK (Core.coreEnvOf S) E env rec ∧
      ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false := by
  obtain ⟨S, hS, env, rec, H⟩ := h
  exact ⟨S, env, rec, hS, H, Core.consistency_sub V S hS H.toAdmits⟩

/-- K-4. Over `Core.coreEnv` Spec's new `quot` step never applies: the base holds the quotient's names and every
step keeps them, so `addQuot` fails. `Admits Core.coreEnv` is the same relation with and without the step. -/
theorem addQuot_none_of_core {env : VEnv} {rec : List RBlock} (H : Admits Core.coreEnv env rec) :
    env.addQuot = none := by
  cases h : env.addQuot with
  | none => rfl
  | some env' =>
    obtain ⟨hf, -, -⟩ := QuotId.addQuot_spec h
    cases hc : Core.coreEnv.constants `Quot with
    | none => exact absurd hc (by decide +kernel)
    | some ci =>
      have := (admits_le H).1 hc
      rw [hf `Quot (by simp [QuotId.quotNames])] at this
      cases this

/-- The gate is open everywhere on a base that holds the gated names. -/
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

/-- K-5 (a). `Core.coreEnv` holds the gated names, so the view `AdmitsK Core.coreEnv` reads is `recView`, the view
K1 and the chain read. -/
theorem coreAt_coreEnv : coreAt Core.coreEnv = fun _ => true :=
  coreAt_of_holds (by decide +kernel)

theorem recViewG_coreEnv (E : List KDecl) (rec : List RBlock) :
    recViewG (coreAt Core.coreEnv) E rec = recView E rec := by
  rw [coreAt_coreEnv]; rfl

/-- K-5 (b). `quotU` and `quotAgain` need a base without the quotient, so no derivation over `Core.coreEnv` takes
them. -/
theorem quot_premise_false_coreEnv : ¬ ∀ c ∈ quotNamesK, Core.coreEnv.constants c = none := fun h =>
  absurd (h `Quot (by simp [quotNamesK])) (by decide +kernel)

/-- K-5 (c). `CoreMatches`' quotient conjunct holds at `Core.coreEnv`. -/
theorem coreEnv_holds_quot : ∀ c ∈ quotNamesK, Core.coreEnv.constants c ≠ none := by
  decide +kernel

/-- The gate closes on a base without `Iff` and `Nonempty`: a log's own `Iff` or `Nonempty` (W11, W12) has its
records' site. -/
theorem siteOf_closed (rec : List RBlock) (core : Name → Bool) (hI : core `Iff = false)
    (hN : core `Nonempty = false) (S : Name) : siteOf core rec S = rec.findSome? (siteOfBlock S) := by
  simp only [siteOf, hI, hN, Bool.false_and, Bool.false_eq_true, ite_false]

end Soulgem.SpecK
