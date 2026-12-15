/- The WF operation for `Nat.land`: core groups, closure pins and rows (WFEnv.lean). -/
import Soulgem.SpecK.NatOps.WFEnv
import Soulgem.SpecK.NatOps.LandPinData
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def landOp : WFOp := ⟨[.eq], landConsts, landDefs,
  BitsHoles.opRows ``Nat.land fuelBitsHoles.gAnd and⟩

def landEnv : VEnv := landOp.env
def landRows : List Row := landOp.rows

end
end Soulgem.SpecK.NatOps
