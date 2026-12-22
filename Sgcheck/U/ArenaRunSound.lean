module

public import Sgcheck.U.ArenaRun
public import Sgcheck.U.ArenaParSound
public import Sgcheck.U.ArenaLitSound

@[expose] public section

/-! # A runner's certified outcome: code 0 gives the outcome theorems' conclusion -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps Soulgem.BlockSem ConLeche Sgcheck

namespace Sgcheck.U.Sweep

universe u

def SweepSound (d : Dec) (axs : List Name) : Prop :=
  d.header = true ∧ (realizeAxioms d).out.size = d.out.size ∧
    (∀ x ∈ axs, ∃ (n : Nat) (k : KDecl) (v : AxiomVal),
      d.out[n]? = some k ∧ k.decl = .axiomDecl v ∧ v.name = x ∧ v.isUnsafe = false) ∧
    ∃ (km : KMode) (env : VEnv) (rec : List RBlock),
      AdmitsKT km axs (Core.coreEnvK km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
      (axs = [] → AdmitsK km (Core.coreEnvK km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
        ∀ (V : Type u) [SetTheory V],
          (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
            IsModel M env ∧ RecInv km.prof M env rec MJf envJf envJ₁f) ∧
          ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false)

theorem runCert_sound {d : Dec} (hI : DecInv d) (hE : EidInv d) {axs : List Name}
    (haxs : axs = assumedNames (realizeAxioms d) (axCandidates d)) {mode : RunMode} {policyRc linkRc : UInt32}
    {o : Outcome} (hc : RunCert (realizeAxioms d) axs mode policyRc linkRc o) (h0 : o.code = 0) :
    SweepSound.{u} d axs := by
  obtain ⟨cap, memoR, zI, cfg, st0, checked, dc, rj, hinit, h | h⟩ := hc h0
  · obtain ⟨mask, capOf, hall, hcode⟩ := h
    obtain ⟨hh, -, -, hsz, -, hax, env, rec, hA, hK⟩ :=
      arena_outcome_consistentI.{u} capOf hI hE hinit haxs mask hall hcode
    exact ⟨hh, hsz, hax, cfg.km, env, rec, hA, hK⟩
  · obtain ⟨hh, -, -, hacc, -⟩ := mkSweepOutcome_code_zero h
    have hR := realizeAxioms_inv hI hE
    obtain ⟨env, rec, hA⟩ := usweep_sound_pi (Walk.piInjK_of_walk Walk.owed) hinit hR.eid hR.dec hacc
    rw [claimLog_fst hR.eid.sz, initSt_base hinit, initSt_axs hinit] at hA
    refine ⟨hR.hdr ▸ hh, hR.size, fun x hx => assumed_of_log hR (haxs ▸ hx), cfg.km, env, rec, hA, fun hz => ?_⟩
    subst hz
    have hK := hA.toAdmitsK
    exact ⟨hK, fun V _ => ⟨specK_modelK V _ hK, fun U => specK_consistentK V _ hK U⟩⟩

theorem arena_sound {o : Outcome} (h : ArenaOK o) (h0 : o.code = 0) :
    ∃ (ls : List ByteArray) (d0 dB : Dec) (axs : List Name), ls.foldlM Sgcheck.decodeLineAny {} = .ok d0 ∧
      realizeByteLits d0 = .ok dB ∧ SweepSound.{u} dB axs := by
  obtain ⟨axs, mode, policyRc, linkRc, hr⟩ := h h0
  obtain ⟨d, ⟨d0, dB, ⟨ls, hls⟩, hb, hd, hax⟩, hc⟩ := hr h0
  subst hd
  obtain ⟨hI, hE, -⟩ := realizeByteLits_inv (Sgcheck.decodeLines_inv Sgcheck.DecInv.empty hls)
    (Sgcheck.decodeLines_eid Sgcheck.EidInv.empty hls) hb
  exact ⟨ls, d0, dB, axs, hls, hb, runCert_sound hI hE hax hc h0⟩

end Sgcheck.U.Sweep
