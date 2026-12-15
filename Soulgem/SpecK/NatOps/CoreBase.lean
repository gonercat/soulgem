import Soulgem.SpecK.Sound
import Soulgem.CoreModel
/-! # The core groups sit below every environment `AcceptsK` admits at `S` = all

The statements about `AcceptsK` fix the base `S` = all (`Core.coreEnvOf CoreGroup.all = Core.coreEnv`, Defs.lean header; KNTable
`q2_quot_base`), so the core groups a well-founded operation's pins read are below every admitted environment:
`Core.coreEnvOf_le` and `AdmitsK.le_base`. For all seven the pins' only core unit is Eq, so each
`WFOp` takes `[.eq]`. These are the pins' core units. Spec_K's environment does hold theorem values, as unfolding
equations (`AdmitsK.thm` adds `ci.toDefEq`); the pins hold none (a theorem pins its constant only, as in the bridge's
theorem model and `WF/<Op>/ZData`), and no pinned constant or equation names `Iff` or
`propext` (they occur in the bitwise operations' export closures, `Z<Op>`, where `S` = all supplies them and the
links' `zE` holds their core entries), so the facts are proved at a weaker hypothesis. Over an arbitrary base the same proof fails. The order in which a log holds the
core entries is a different premise (`OrdOK`), owned by the bridge (`ordOK_of_admitsK`, from Spec_K's
`stagesK`). -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

theorem coreEnvOf_le_admitted {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (H : AdmitsK Core.coreEnv E env rec) (G : List Core.CoreGroup) : Core.coreEnvOf G ≤ env :=
  (Core.coreEnvOf_le G).trans H.le_base

end Soulgem.SpecK.NatOps
