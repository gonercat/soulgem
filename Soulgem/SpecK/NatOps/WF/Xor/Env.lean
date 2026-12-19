module

public import Soulgem.SpecK.NatOps.WFEnv
public import Soulgem.SpecK.NatOps.XorPinData
import all Init.Prelude
public import Soulgem.CoreModel
public import Soulgem.SpecK.NatOps.NumBits

@[expose] public section

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean Op

noncomputable section

def xorOp : WFOp := ⟨[.eq], xorConsts, xorDefs,
  BitsHoles.opRows ``Nat.xor fuelBitsHoles.gXor bne⟩

def xorEnv : VEnv := xorOp.env
def xorRows : List Row := xorOp.rows

end
end Soulgem.SpecK.NatOps
