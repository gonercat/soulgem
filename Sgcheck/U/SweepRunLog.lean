module

public import Sgcheck.U.SweepRun
public import Sgcheck.U.SweepUsweep
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude

@[expose] public section

namespace Sgcheck.U.Sweep

theorem runLog_eq_claimLog (d : Dec) : runLog d = claimLog d := rfl

end Sgcheck.U.Sweep
