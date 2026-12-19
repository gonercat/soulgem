module

public import Soulgem.SpecK.NatOps.WFEnv
public import Soulgem.SpecK.NatOps.GcdPinData
import all Init.Prelude
public import Soulgem.CoreModel
public import Soulgem.SpecK.NatOps.NumGcd

@[expose] public section

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def gcdOp : WFOp := ⟨[.eq], gcdConsts, gcdDefs,
  fuelGcdHoles.allRows⟩

def gcdEnv : VEnv := gcdOp.env
def gcdRows : List Row := gcdOp.rows

end
end Soulgem.SpecK.NatOps
