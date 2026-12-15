import Soulgem.SpecK.NatOps.WF.Gcd.Env
import Soulgem.SpecK.NatOps.NumFams
/-!
# `Nat.gcd`'s facts at its own closure

`gcdFacts_of`: `Nat.gcd`'s facts at `gcdEnv` (Spec_K's `Eq` group and closure(`Nat.gcd`)'s pins), from its rows held
there (the shared fix rows, the body rows and the entry rows: `GcdHoles.gcdU`) and the add, beq and mod facts there.
WF/Gcd/Run.lean proves the rows by replay; mod's facts come from mod's own environment (`WFOp.liftOp`).
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

theorem gcdFacts_of (hc : Closed gcdEnv) (hR : RowsOk gcdEnv gcdRows) (F : AddFacts gcdEnv) (G : BeqFacts gcdEnv)
    (M : ModFacts gcdEnv) : GcdFacts gcdEnv :=
  have hL : ∀ a b, (app2 ``Nat.gcd (unary a) (unary b)).instL [] = app2 ``Nat.gcd (unary a) (unary b) := by
    simp [app2, VExpr.instL, unary_instL]
  ⟨constIs_sound (by decide +kernel) rfl,
    fun a b => lift0 hc (hL a b) (unary_instL _ _) (GcdHoles.gcdU hc F G M (h := fuelGcdHoles) hR a b)⟩

end Soulgem.SpecK.NatOps.Op
