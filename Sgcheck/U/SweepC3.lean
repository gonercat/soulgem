import Sgcheck.U.SweepClaim
import Soulgem.SpecK.Sound

/-! # The composition: an accepted export has a model, so no closed `False`

The environment form is the whole-log prefix: the export's log with the axioms outside the core removed
(`keepCoreAxioms`, Reach/Top.lean), admitted over the whole core (`Core.coreEnv`). The run is the U sweep's: the
decoder's fold of the export's lines, the start state `initSt`, and the sweep's verdict `foldRows`. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockSem Soulgem.BlockModel Soulgem.Nested ConLeche

theorem closed_all : Core.Closed Core.CoreGroup.all := by
  unfold Core.Closed; decide

theorem claimLog_fst_aux : ∀ (l : List KDecl) (m : List (Array Nat)), l.length = m.length →
    ((l.zip m).filter fun p => keptEntry p.1).map Prod.fst = keepCoreAxioms l
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: l, y :: m, h => by
    have ih := claimLog_fst_aux l m (by simpa using h)
    simp only [List.zip_cons_cons, List.filter_cons, keepCoreAxioms] at ih ⊢
    by_cases hx : keptEntry x = true
    · simp [hx, ih]
    · simp [hx, ih]

theorem claimLog_fst {d : Dec} (h : d.eids.size = d.out.size) :
    (claimLog d).map Prod.fst = keepCoreAxioms d.out.toList := by
  unfold claimLog
  exact claimLog_fst_aux _ _ (by simpa using h.symm)

/-- For an export whose lines decode and whose run returns true, the log without
the axioms outside the core is admitted over the core, every set-theoretic model of ZFC with `ω` inaccessibles
extends to a model of its environment carrying the recursor invariant, and the environment proves no closed `False`.
The statement says nothing about the sweep's speed or its tables: the sweep enters only through its verdict. -/
theorem usweep_consistent {ls : List String} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit}
    {cfg : Cfg} {st0 : SwSt} (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d) (hh : d.header = true)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    Sgcheck.decodeLines ls = .ok d.out.toList ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsK Core.coreEnv (keepCoreAxioms d.out.toList) env rec ∧
      ∀ (V : Type) [SetTheory V],
        (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
          IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f) ∧
        ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false := by
  have hE := Sgcheck.decodeLines_eid Sgcheck.EidInv.empty hd
  have hdec : Sgcheck.decodeLines ls = .ok d.out.toList := by
    unfold Sgcheck.decodeLines
    rw [hd]
    simp only [bind, Except.bind]
    simp [hh]; rfl
  obtain ⟨env, rec, hA⟩ := usweep_sound_final hd hinit hacc
  rw [claimLog_fst hE.sz, initSt_base hinit] at hA
  exact ⟨hdec, env, rec, hA, fun V _ => ⟨specK_model V hA, fun U => specK_consistent V hA U⟩⟩

/-- The same as `AcceptsK`, the form `Sgcheck.Sound.checkLines_sound` had. -/
theorem usweep_acceptsK {ls : List String} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit}
    {cfg : Cfg} {st0 : SwSt} (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d) (hh : d.header = true)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    ∃ X, Sgcheck.decodeLines ls = .ok X ∧ AcceptsK (keepCoreAxioms X) := by
  obtain ⟨hdec, env, rec, hA, -⟩ := usweep_consistent hd hh hinit hacc
  refine ⟨_, hdec, Core.CoreGroup.all, closed_all, env, rec, ?_⟩
  rw [Core.coreEnvOf_all]; exact hA

#print axioms usweep_consistent
#print axioms usweep_acceptsK

end Sgcheck.U.Sweep
