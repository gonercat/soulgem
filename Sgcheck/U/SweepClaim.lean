import Sgcheck.U.SweepInit
import Sgcheck.U.WalkOwed

/-! # The claim with no hypothesis

`usweep_sound_lines` takes `PiInjK`; the Π-injectivity line's walk (`Walk.owed`: the plain and nested steps of the table
invariant) proves it. A log the sweep accepts is therefore admitted by Spec_K's `AdmitsK` over the core, from the
export's lines. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker

theorem usweep_sound_final {ls : List String} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit}
    {cfg : Cfg} {st0 : SwSt} (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    ∃ env rec, AdmitsK cfg.base ((claimLog d).map Prod.fst) env rec :=
  let ⟨env, rec, h⟩ := usweep_sound_lines hd (Walk.piInjK_of_walk Walk.owed) hinit hacc
  ⟨env, rec, h.toAdmitsK⟩

#print axioms usweep_sound_final

end Sgcheck.U.Sweep
