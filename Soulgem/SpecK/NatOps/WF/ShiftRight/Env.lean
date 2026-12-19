module

public import Soulgem.SpecK.NatOps.WFEnv
public import Soulgem.SpecK.NatOps.ShiftRightPinData
import all Init.Prelude
public import Soulgem.CoreModel

@[expose] public section

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def shiftRightOp : WFOp := ⟨[.eq], shiftRightConsts, shiftRightDefs,
  shiftRows.drop 2⟩

def shiftRightEnv : VEnv := shiftRightOp.env
def shiftRightRows : List Row := shiftRightOp.rows

end
end Soulgem.SpecK.NatOps
