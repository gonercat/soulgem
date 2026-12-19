module

public import Soulgem.SpecK.NatOps.WFEnv
public import Soulgem.SpecK.NatOps.DivPinData
import all Init.Prelude
public import Soulgem.CoreModel

@[expose] public section

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def divOp : WFOp := ⟨[.eq], divConsts, divDefs,
  fuelDivModHoles.div.eqns false ++ entryEqns fuelDivModHoles.div fuelDivModHoles.eDiv false⟩

def divEnv : VEnv := divOp.env
def divRows : List Row := divOp.rows

end
end Soulgem.SpecK.NatOps
