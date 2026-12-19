import Soulgem.CoreModel
import Policy.Defs

example : Soulgem.Policy.coreNames = Soulgem.Core.coreConsts.map (·.1) := by decide
