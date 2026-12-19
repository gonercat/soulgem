module

public import Soulgem.SpecK.NatOps.WFEnv
public import Soulgem.SpecK.NatOps.LorPinData
import all Init.Prelude
public import Soulgem.CoreModel
public import Soulgem.SpecK.NatOps.NumBits

@[expose] public section

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def lorOp : WFOp := ⟨[.eq], lorConsts, lorDefs,
  BitsHoles.opRows ``Nat.lor fuelBitsHoles.gOr or⟩

def lorEnv : VEnv := lorOp.env
def lorRows : List Row := lorOp.rows

end
end Soulgem.SpecK.NatOps
