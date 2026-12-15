import Sgcheck.U.Meta
import Sgcheck.U.PiInjChain

/-! # `MetaK` from the Π-injectivity statements (split from PiInj and PiInjChain so that the Glued and Nested files do not import Meta: `AdmitsKT` needs their definitions, c34u log 92) -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.SpecK

/-- `MetaK` at one environment from upstream's open lemmas there. -/
theorem metaK_of_injFacts {env : VEnv} (H : env.InjFacts) (henv : env.Ordered) : MetaK env :=
  ⟨henv, fun hΓ h1 h2 => H.uniq henv hΓ h1 h2, fun hΓ h => H.forallE_inv henv hΓ h⟩

/-- The checker's hypothesis from `InjFacts` and `Ordered` at every Spec_K typing environment. -/
theorem piInjK_of_injFacts (hI : ∀ env, CheckEnvK env → env.InjFacts)
    (hO : ∀ env, CheckEnvK env → env.Ordered) : ∀ env, CheckEnvK env → MetaK env :=
  fun env hE => metaK_of_injFacts (hI env hE) (hO env hE)
end Sgcheck.U

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.SpecK

/-- `MetaK` at one environment from chain inversion there. -/
theorem metaK_of_injChain {env : VEnv} (H : env.InjChain) (henv : env.Ordered) : MetaK env :=
  ⟨henv, fun hΓ h1 h2 => H.uniq henv hΓ h1 h2, fun hΓ h => H.forallE_inv' henv hΓ h⟩

/-- The checker's hypothesis from chain inversion and `Ordered` at every Spec_K typing environment. -/
theorem piInjK_of_injChain (hI : ∀ env, CheckEnvK env → env.InjChain)
    (hO : ∀ env, CheckEnvK env → env.Ordered) : ∀ env, CheckEnvK env → MetaK env :=
  fun env hE => metaK_of_injChain (hI env hE) (hO env hE)

end Sgcheck.U
