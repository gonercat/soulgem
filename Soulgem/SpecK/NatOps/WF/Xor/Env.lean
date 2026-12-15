/- The WF operation for `Nat.xor`: core groups, closure pins and rows (WFEnv.lean). -/
import Soulgem.SpecK.NatOps.WFEnv
import Soulgem.SpecK.NatOps.XorPinData
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def xorOp : WFOp := ⟨[.eq], xorConsts, xorDefs,
  BitsHoles.opRows ``Nat.xor fuelBitsHoles.gXor bne⟩

def xorEnv : VEnv := xorOp.env
def xorRows : List Row := xorOp.rows

end
end Soulgem.SpecK.NatOps
