/- The WF operation for `Nat.mod`: core groups, closure pins and rows (WFEnv.lean). -/
import Soulgem.SpecK.NatOps.WFEnv
import Soulgem.SpecK.NatOps.ModPinData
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
