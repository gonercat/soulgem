/- The WF operation for `Nat.shiftRight`: core groups, closure pins and rows (WFEnv.lean). -/
import Soulgem.SpecK.NatOps.WFEnv
import Soulgem.SpecK.NatOps.ShiftRightPinData
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def shiftRightOp : WFOp := ⟨[.eq], shiftRightConsts, shiftRightDefs,
  shiftRows.drop 2⟩

def shiftRightEnv : VEnv := shiftRightOp.env
def shiftRightRows : List Row := shiftRightOp.rows

end
end Soulgem.SpecK.NatOps
