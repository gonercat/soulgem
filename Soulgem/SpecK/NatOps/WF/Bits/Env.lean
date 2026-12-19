module

public import Soulgem.SpecK.NatOps.WFEnv
public import Soulgem.SpecK.NatOps.BitsPinData
import all Init.Prelude
public import Soulgem.CoreModel
public import Soulgem.SpecK.NatOps.NumBits

@[expose] public section

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def bitsOp : WFOp := ⟨[.eq], bitsConsts, bitsDefs,
  fuelBitsHoles.allRows⟩

def bitsEnv : VEnv := bitsOp.env
def bitsRows : List Row := bitsOp.rows

end
end Soulgem.SpecK.NatOps
