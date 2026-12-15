import Soulgem.CoreModel
import Policy.Defs

/-! P's `coreNames` (Policy/Defs.lean) is `Core.coreEnv`'s name list, so the roots of `B_K` carry no second copy of
M's base: a change to `coreConsts` breaks this build. -/

example : Soulgem.Policy.coreNames = Soulgem.Core.coreConsts.map (·.1) := by decide
