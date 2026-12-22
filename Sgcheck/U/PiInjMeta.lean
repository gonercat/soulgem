module

public import Sgcheck.U.Meta
public import Sgcheck.U.PiInjChain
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

/-! # `MetaK` from the Π-injectivity statements -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.SpecK

theorem metaK_of_injFacts {env : VEnv} (H : env.InjFacts) (henv : env.Ordered) : MetaK env :=
  ⟨henv, fun hΓ h1 h2 => H.uniq henv hΓ h1 h2, fun hΓ h => H.forallE_inv henv hΓ h⟩

theorem piInjK_of_injFacts (hI : ∀ env, CheckEnvK km env → env.InjFacts)
    (hO : ∀ env, CheckEnvK km env → env.Ordered) : ∀ env, CheckEnvK km env → MetaK env :=
  fun env hE => metaK_of_injFacts (hI env hE) (hO env hE)
end Sgcheck.U

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.SpecK

theorem metaK_of_injChain {env : VEnv} (H : env.InjChain) (henv : env.Ordered) : MetaK env :=
  ⟨henv, fun hΓ h1 h2 => H.uniq henv hΓ h1 h2, fun hΓ h => H.forallE_inv' henv hΓ h⟩

theorem piInjK_of_injChain (hI : ∀ env, CheckEnvK km env → env.InjChain)
    (hO : ∀ env, CheckEnvK km env → env.Ordered) : ∀ env, CheckEnvK km env → MetaK env :=
  fun env hE => metaK_of_injChain (hI env hE) (hO env hE)

end Sgcheck.U
