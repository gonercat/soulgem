/- The WF operation for `Nat.div`: core groups, closure pins and rows (WFEnv.lean). -/
import Soulgem.SpecK.NatOps.WFEnv
import Soulgem.SpecK.NatOps.DivPinData
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def divOp : WFOp := ⟨[.eq], divConsts, divDefs,
  fuelDivModHoles.div.eqns false ++ entryEqns fuelDivModHoles.div fuelDivModHoles.eDiv false⟩

def divEnv : VEnv := divOp.env
def divRows : List Row := divOp.rows

end
end Soulgem.SpecK.NatOps
