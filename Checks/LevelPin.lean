import Soulgem.SpecK.Defs

/-! # U1 covers the kernel's level simplifications (item 6, `update_max`)

The kernel's `mk_max` and `mk_imax` (src/kernel/level.cpp 74-116 at v4.36.0, 611c117b) rewrite a level in the twelve
ways below; `update_max`/`update_imax` apply them only when a child changed by pointer, so a kernel recursor may hold
either side of each line while Spec's holds the other. Each example decides that the pins' comparison (`pinEq`,
levels by `levelEqB`) accepts the pair in both orders; the control shows the structural `==` the pins used before U1
refuses one of them. `u`, `v` are level parameters 0 and 1. -/

namespace Soulgem.SpecK.LevelPinCheck

open Lean4Lean

def u : VLevel := .param 0
def v : VLevel := .param 1
def one : VLevel := .succ .zero
def two : VLevel := .succ one

/-- Both orders of a pair, through a pin's comparison at a `Sort`. -/
def both (a b : VLevel) : Bool := pinEq (some (.sort a)) (.sort b) && pinEq (some (.sort b)) (.sort a)

-- mk_max, level.cpp 74-96
example : both (.max one two) two = true := by decide            -- two explicit levels: the deeper
example : both (.max u u) u = true := by decide                  -- l1 == l2
example : both (.max .zero u) u = true := by decide              -- zero left
example : both (.max u .zero) u = true := by decide              -- zero right
example : both (.max u (.max u v)) (.max u v) = true := by decide -- l2 = max l1 _
example : both (.max (.max u v) u) (.max u v) = true := by decide -- l1 = max l2 _
example : both (.max (.succ u) u) (.succ u) = true := by decide  -- one base, larger offset
-- mk_imax, level.cpp 104-116
example : both (.imax u (.succ v)) (.max u (.succ v)) = true := by decide -- right side never zero
example : both (.imax u .zero) .zero = true := by decide         -- imax u 0 = 0
example : both (.imax .zero u) u = true := by decide             -- imax 0 u = u
example : both (.imax one u) u = true := by decide               -- imax 1 u = u
example : both (.imax u u) u = true := by decide                 -- imax u u = u

-- Control: before U1 the pin compared with `==`, which refuses `max u u` against `u`.
example : ((some (VExpr.sort (.max u u))) == some (VExpr.sort u)) = false := by decide

end Soulgem.SpecK.LevelPinCheck
