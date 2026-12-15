import Sgcheck.U.WalkPlain
import Sgcheck.U.WalkNested
import Sgcheck.U.WalkPiInj

/-! # The block steps of the walk: `Owed`, proved

`PlainStepOwed` and `PlainStageOwed` are proved in `WalkPlain` under the sweep's refusal of `etaRuleM` rules and π sites
(`plainRefusedB`, a premise of `AdmitsKT.plain`). `NestedStepOwed` and `NestedStageOwed` are proved in `WalkNested`
from `Kind.nested` (the model side) under `NestedRefused` and `NestedExtra`, premises of
`AdmitsKT.nested` that the sweep decides. So `Owed`, and with `WalkPiInj` `PiInjK`, hold with no hypothesis. -/

namespace Sgcheck.U.Walk
open Lean Lean4Lean Soulgem Soulgem.Spec

theorem plainStepOwed : PlainStepOwed := fun hA hI hP hR hT =>
  plainStep_proved hA hI hP hT (plainRefusedB_sound hR)

theorem plainStageOwed : PlainStageOwed := fun hA hI hP hR h1 h2 hp hT =>
  plainStage_proved hA hI hP h1 h2 hp hT (plainRefusedB_sound hR)

theorem nestedStepOwed : NestedStepOwed := nestedStep_proved

theorem nestedStageOwed : NestedStageOwed := nestedStage_proved

theorem owed : Owed := ⟨plainStepOwed, plainStageOwed, nestedStepOwed, nestedStageOwed⟩

#print axioms owed

end Sgcheck.U.Walk
