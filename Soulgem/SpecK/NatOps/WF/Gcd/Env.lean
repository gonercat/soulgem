/- The WF operation for `Nat.gcd`: core groups, closure pins and rows (WFEnv.lean). -/
import Soulgem.SpecK.NatOps.WFEnv
import Soulgem.SpecK.NatOps.GcdPinData
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def gcdOp : WFOp := ⟨[.eq], gcdConsts, gcdDefs,
  fuelGcdHoles.allRows⟩

def gcdEnv : VEnv := gcdOp.env
def gcdRows : List Row := gcdOp.rows

end
end Soulgem.SpecK.NatOps
