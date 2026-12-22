module

public import Soulgem.SpecK.Sound
public import Soulgem.Model.Core438

@[expose] public section

/-! # Spec_K over the core base of a kernel profile (v4.38.0-rc1: `Quot` in `Sort (max 1 u)`) -/

namespace Soulgem.SpecK
open Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested ConLeche ConLeche.SetTheory

universe u

theorem specK_consistentK (V : Type u) [SetTheory V] (p : KProfile) {E : List KDecl} {env : VEnv}
    {rec : List RBlock} (H : AdmitsK km (Core.coreEnvK p) E env rec) (U : Nat) : ¬ ∃ e, env.HasType U [] e VExpr.false :=
  Core.consistency_nestedK V p H.toAdmits U

theorem specK_modelK (V : Type u) [SetTheory V] (p : KProfile) {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK km (Core.coreEnvK p) E env rec) :
    ∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
      IsModel M env ∧ RecInv km.prof M env rec MJf envJf envJ₁f :=
  let ⟨M, MJf, envJf, envJ₁f, hM, _, I, _, _, _⟩ := Admits.model_coreK (V := V) p H.toAdmits
  ⟨M, MJf, envJf, envJ₁f, hM, I⟩

theorem acceptsK_consistentK (V : Type u) [SetTheory V] (p : KProfile) {E : List KDecl}
    (h : ∃ S, Core.Closed S ∧ ∃ env rec, AdmitsK km (Core.coreEnvOfK p S) E env rec) :
    ∃ S env rec, Core.Closed S ∧ AdmitsK km (Core.coreEnvOfK p S) E env rec ∧
      ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false := by
  obtain ⟨S, hS, env, rec, H⟩ := h
  exact ⟨S, env, rec, hS, H, Core.consistency_subK V p S hS H.toAdmits⟩

end Soulgem.SpecK
