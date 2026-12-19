module

public import Soulgem.SpecK.NatOps.WFEnv
public import Soulgem.SpecK.NatOps.LandPinData
import all Init.Prelude
public import Soulgem.CoreModel
public import Soulgem.SpecK.NatOps.NumBits

@[expose] public section

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def landOp : WFOp := ⟨[.eq], landConsts, landDefs,
  BitsHoles.opRows ``Nat.land fuelBitsHoles.gAnd and⟩

def landEnv : VEnv := landOp.env
def landRows : List Row := landOp.rows

end
end Soulgem.SpecK.NatOps
