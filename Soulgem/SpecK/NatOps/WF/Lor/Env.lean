/- The WF operation for `Nat.lor`: core groups, closure pins and rows (WFEnv.lean). -/
import Soulgem.SpecK.NatOps.WFEnv
import Soulgem.SpecK.NatOps.LorPinData
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def lorOp : WFOp := ⟨[.eq], lorConsts, lorDefs,
  BitsHoles.opRows ``Nat.lor fuelBitsHoles.gOr or⟩

def lorEnv : VEnv := lorOp.env
def lorRows : List Row := lorOp.rows

end
end Soulgem.SpecK.NatOps
