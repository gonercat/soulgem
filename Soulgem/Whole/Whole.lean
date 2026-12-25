module

public import Soulgem.Whole.Accepts
public import Soulgem.Theory.Gate.Derived

@[expose] public section

namespace Soulgem

/-- The claim for the runs of a program, from its parts. -/
theorem whole (hκ : EachChain) {S : Store} {P : Program S} {Runs : Run → Prop}
    (hM : P.MachineOk Runs) (hR : P.ReadOk) (hS : S.Ok) (hG : P.GateOk) (hP : P.ReportOk) : Claim Runs File.Derived :=
  Output.claim (fun _ h => ⟨h.derived, h.sound hκ⟩) (P.runs hM hR hS hG hP)

end Soulgem
