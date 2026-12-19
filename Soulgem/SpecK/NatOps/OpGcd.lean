module

public import Soulgem.SpecK.NatOps.WF.Gcd.Env
public import Soulgem.SpecK.NatOps.NumFams
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem gcdFacts_of (hc : Closed gcdEnv) (hR : RowsOk gcdEnv gcdRows) (F : AddFacts gcdEnv) (G : BeqFacts gcdEnv)
    (M : ModFacts gcdEnv) : GcdFacts gcdEnv :=
  have hL : ∀ a b, (app2 ``Nat.gcd (unary a) (unary b)).instL [] = app2 ``Nat.gcd (unary a) (unary b) := by
    simp [app2, VExpr.instL, unary_instL]
  ⟨constIs_sound (by decide +kernel) rfl,
    fun a b => lift0 hc (hL a b) (unary_instL _ _) (GcdHoles.gcdU hc F.toBase G M (h := fuelGcdHoles) hR a b)⟩

end Soulgem.SpecK.NatOps.Op
