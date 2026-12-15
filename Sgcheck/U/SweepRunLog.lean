import Sgcheck.U.SweepRun
import Sgcheck.U.SweepUsweep

/-! The printer's log is the claim's: `Sweep.run` (SweepRun.lean) walks `runLog d`, and `usweep_sound_final` folds over
`claimLog d` (the run's `FOLD` line reads `hacc` only over the claim's own log). -/

namespace Sgcheck.U.Sweep

theorem runLog_eq_claimLog (d : Dec) : runLog d = claimLog d := rfl

end Sgcheck.U.Sweep
