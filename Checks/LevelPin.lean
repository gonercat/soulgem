import Soulgem.SpecK.Defs

/-! # The kernel's level simplifications -/

namespace Soulgem.SpecK.LevelPinCheck

open Lean4Lean

def u : VLevel := .param 0
def v : VLevel := .param 1
def one : VLevel := .succ .zero
def two : VLevel := .succ one

def both (a b : VLevel) : Bool := pinEq (some (.sort a)) (.sort b) && pinEq (some (.sort b)) (.sort a)

example : both (.max one two) two = true := by decide
example : both (.max u u) u = true := by decide
example : both (.max .zero u) u = true := by decide
example : both (.max u .zero) u = true := by decide
example : both (.max u (.max u v)) (.max u v) = true := by decide
example : both (.max (.max u v) u) (.max u v) = true := by decide
example : both (.max (.succ u) u) (.succ u) = true := by decide
example : both (.imax u (.succ v)) (.max u (.succ v)) = true := by decide
example : both (.imax u .zero) .zero = true := by decide
example : both (.imax .zero u) u = true := by decide
example : both (.imax one u) u = true := by decide
example : both (.imax u u) u = true := by decide

example : ((some (VExpr.sort (.max u u))) == some (VExpr.sort u)) = false := by decide

end Soulgem.SpecK.LevelPinCheck
