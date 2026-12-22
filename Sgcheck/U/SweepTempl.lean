module

public import Sgcheck.U.SweepLit
public import Soulgem.Model.Core438
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index

@[expose] public section

/-! # The template-core row: `templChk` decides `TemplAny` at the chain environment -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

theorem templBase_le_coreEnvK (p : Spec.KProfile) : templBase ≤ Core.coreEnvK p := by
  have h : Core.coreEnvOfK p [.eq, .iff, .nonempty, .propext, .choice] = templBase := by
    rcases p with ⟨_, _, _, _, _, _ | _, _⟩
    · rfl
    · exact VEnv.ext (congrArg Core.lookupC (by rfl)) rfl
  exact h ▸ Core.coreEnvOfK_le p _

theorem coreEnvK_none_iff (p : Spec.KProfile) (c : Name) :
    (Core.coreEnvK p).constants c = none ↔ Core.coreEnv.constants c = none := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩
  · exact Iff.rfl
  · exact ⟨fun h => Classical.byContradiction fun h' => Core.dom438_iff.mpr h' h,
      fun h => Classical.byContradiction fun h' => Core.dom438_iff.mp h' h⟩

theorem coreAt_coreEnvK (p : Spec.KProfile) : coreAt (Core.coreEnvK p) = fun _ => true := by
  rw [← coreAt_coreEnv]
  funext n
  have h := coreEnvK_none_iff p n
  unfold coreAt
  cases h1 : (Core.coreEnvK p).constants n <;> cases h2 : Core.coreEnv.constants n <;> simp_all

theorem hbase_coreEnvK (p : Spec.KProfile) : HBase (Core.coreEnvK p) :=
  ⟨fun c hc h => hbase_coreEnv.1 c hc ((coreEnvK_none_iff p c).mp h),
   fun x hx => (coreEnvK_none_iff p x).mpr (hbase_coreEnv.2 x hx)⟩

theorem pinsB_sound {env envC : VEnv} {avail : VDefEq → List VDefEq} {cs : List (Name × VConstant)}
    {ds : List (Name × VDefEq)} (hcons : ∀ {c ci}, env.constants c = some ci → envC.constants c = some ci)
    (hav : ∀ d q, q ∈ avail d → envC.defeqs q) (h : pinsB cs ds env avail = true) :
    (∀ p ∈ cs, envC.constants p.1 = some p.2) ∧ ∀ p ∈ ds, envC.defeqs p.2 := by
  unfold pinsB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun p hp => hcons (Soulgem.SpecK.constB_sound (List.all_eq_true.mp h.1 p hp)), fun p hp => ?_⟩
  obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 p hp)
  rw [← Soulgem.SpecK.Transfer.defEqB_sound hqe]; exact hav _ q hq

theorem templCoreB_sound2 {env envC : VEnv} {avail : VDefEq → List VDefEq} (hle : templBase ≤ envC)
    (hcons : ∀ {c ci}, env.constants c = some ci → envC.constants c = some ci)
    (hav : ∀ d q, q ∈ avail d → envC.defeqs q) (h : templCoreB env avail = true) : TemplHas envC := by
  obtain ⟨hcs, hds⟩ := pinsB_sound hcons hav h
  exact ⟨hle, ⟨fun p hp => hcs p (List.mem_append_left _ hp), fun p hp => hds p (List.mem_append_left _ hp)⟩,
    fun p hp => hcs p (List.mem_append_right _ hp), fun p hp => hds p (List.mem_append_right _ hp)⟩

theorem templCoreB438_sound2 {env envC : VEnv} {avail : VDefEq → List VDefEq} (hle : templBase ≤ envC)
    (hcons : ∀ {c ci}, env.constants c = some ci → envC.constants c = some ci)
    (hav : ∀ d q, q ∈ avail d → envC.defeqs q) (h : templCoreB438 env avail = true) :
    Soulgem.K438.TemplHas envC := by
  obtain ⟨hcs, hds⟩ := pinsB_sound hcons hav h
  exact ⟨hle, ⟨fun p hp => hcs p (List.mem_append_left _ hp), fun p hp => hds p (List.mem_append_left _ hp)⟩,
    fun p hp => hcs p (List.mem_append_right _ hp), fun p hp => hds p (List.mem_append_right _ hp)⟩

theorem templChk_sound {cfg : Cfg} {st : SwSt} {envC : VEnv} (hinv : SwInv cfg st envC)
    (hle : templBase ≤ envC) (h : templChk st = true) : TemplAny envC := by
  have hav : ∀ d q, q ∈ templAvail st d → envC.defeqs q := by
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
  unfold templChk at h
  simp only [Bool.or_eq_true] at h
  exact h.imp (templCoreB_sound2 hle (fun h => hinv.le.cons h) hav)
    (templCoreB438_sound2 hle (fun h => hinv.le.cons h) hav)

end Sgcheck.U.Sweep
