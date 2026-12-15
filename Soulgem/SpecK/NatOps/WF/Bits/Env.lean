/- The WF operation for the bitwise shared rows: core groups, closure pins and rows (WFEnv.lean). -/
import Soulgem.SpecK.NatOps.WFEnv
import Soulgem.SpecK.NatOps.BitsPinData
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def bitsOp : WFOp := ⟨[.eq], bitsConsts, bitsDefs,
  fuelBitsHoles.allRows⟩

def bitsEnv : VEnv := bitsOp.env
def bitsRows : List Row := bitsOp.rows

end
end Soulgem.SpecK.NatOps
