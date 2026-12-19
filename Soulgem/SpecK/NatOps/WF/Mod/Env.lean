module

public import Soulgem.SpecK.NatOps.WFEnv
public import Soulgem.SpecK.NatOps.ModPinData
import all Init.Prelude
public import Soulgem.CoreModel

@[expose] public section

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def modOp : WFOp := ⟨[.eq], modConsts, modDefs,
  fuelDivModHoles.modc.eqns true ++ entryEqns fuelDivModHoles.modc fuelDivModHoles.eMod true ++
    modEqns fuelDivModHoles.mTest⟩

def modEnv : VEnv := modOp.env
def modRows : List Row := modOp.rows

end
end Soulgem.SpecK.NatOps
