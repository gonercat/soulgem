import Sgcheck.U.SweepLit

/-! # The template-core row: `templChk` decides `TemplCore` at the chain environment

`TemplCore` is stated at the chain environment, the sweep decides it over its own exact constants and the equations it
holds. `SwInv` says the sweep's constants are the chain's (`EnvLE`) and every equation it offers is the chain's, so a
passing `templChk` gives `TemplCore` at the chain environment, given the core below it. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

/-- `templCoreB_sound` with the Bool decided in `env` and the conclusion in a larger `envC`. -/
theorem templCoreB_sound2 {env envC : VEnv} {avail : VDefEq → List VDefEq} (hle : Soulgem.Core.coreEnv ≤ envC)
    (hcons : ∀ {c ci}, env.constants c = some ci → envC.constants c = some ci)
    (hav : ∀ d q, q ∈ avail d → envC.defeqs q) (h : templCoreB env avail = true) : TemplCore envC := by
  unfold templCoreB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hc, hd⟩ := h
  have hcs : ∀ p ∈ natCoreConsts ++ templConsts, envC.constants p.1 = some p.2 :=
    fun p hp => hcons (Soulgem.SpecK.constB_sound (List.all_eq_true.mp hc p hp))
  have hds : ∀ p ∈ natCoreDefs ++ templDefs, envC.defeqs p.2 := by
    intro p hp
    obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp (List.all_eq_true.mp hd p hp)
    have := Soulgem.SpecK.Transfer.defEqB_sound hqe
    rw [← this]; exact hav _ q hq
  exact ⟨hle, ⟨fun p hp => hcs p (List.mem_append_left _ hp), fun p hp => hds p (List.mem_append_left _ hp)⟩,
    fun p hp => hcs p (List.mem_append_right _ hp), fun p hp => hds p (List.mem_append_right _ hp)⟩

theorem templChk_sound {cfg : Cfg} {st : SwSt} {envC : VEnv} (hinv : SwInv cfg st envC)
    (hle : Soulgem.Core.coreEnv ≤ envC) (h : templChk st = true) : TemplCore envC := by
  refine templCoreB_sound2 hle (fun h => hinv.le.cons h) ?_ h
  intro d q hq
  unfold templAvail at hq
  simp only [List.mem_append] at hq
  rcases hq with (hq | hq) | hq
  · obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.1 (Array.mem_toList_iff.1 hq)
    exact hinv.rul _ i q hi
  · exact hinv.eta _ q (by simpa using hq)
  · split at hq
    · rename_i th hth
      exact hinv.dfs _ q (by rw [hth]; simpa using hq)
    · cases hq

end Sgcheck.U.Sweep
