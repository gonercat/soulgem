module

public import Sgcheck.U.SweepClaim
public import Sgcheck.U.Outcome
public import Sgcheck.U.SweepRunLog
public import Soulgem.SpecK.Sound
import all Init.Control.State
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Format.Basic
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Iterate
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Basic
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all Lean.Data.Json.Parser
import all Lean.Data.Json.Printer
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String

@[expose] public section

/-! # C3/C4's composition: an accepted export has a model, so no closed `False` -/

namespace Sgcheck.U.Sweep

universe u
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

theorem usweep_consistent {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit}
    {cfg : Cfg} {st0 : SwSt} (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d) (hh : d.header = true)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    Sgcheck.decodeLines ls = .ok d.out.toList ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsK Core.coreEnv (keepCoreAxioms d.out.toList) env rec ∧
      ∀ (V : Type u) [SetTheory V],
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

theorem usweep_acceptsK {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit}
    {cfg : Cfg} {st0 : SwSt} (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d) (hh : d.header = true)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    ∃ X, Sgcheck.decodeLines ls = .ok X ∧ AcceptsK (keepCoreAxioms X) := by
  obtain ⟨hdec, env, rec, hA, -⟩ := usweep_consistent.{0} hd hh hinit hacc
  refine ⟨_, hdec, Core.CoreGroup.all, closed_all, env, rec, ?_⟩
  rw [Core.coreEnvOf_all]; exact hA

theorem usweep_outcome_consistent {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} {mode : RunMode} {limit : Option Nat} {policyRc linkRc : UInt32}
    {checkedCount : Nat} {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d) (hinit : initSt d cap memoR zI = .ok (cfg, st0))
    (hcode : (mkSweepOutcome mode d.header d.out.size (runLog d).length limit policyRc linkRc checkedCount
      (foldRows cfg (claimLog d) st0).1 decline? reject?).code = 0) :
    d.header = true ∧ limit = none ∧ checkedCount = (claimLog d).length ∧
    (mode = .claim → policyRc = 0 ∧ linkRc = 0) ∧
    Sgcheck.decodeLines ls = .ok d.out.toList ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsK Core.coreEnv (keepCoreAxioms d.out.toList) env rec ∧
      ∀ (V : Type u) [SetTheory V],
        (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
          IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f) ∧
        ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false := by
  obtain ⟨hh, hlim, hcnt, hacc, hpl⟩ := mkSweepOutcome_code_zero hcode
  rw [runLog_eq_claimLog] at hcnt
  exact ⟨hh, hlim, hcnt, hpl, usweep_consistent hd hh hinit hacc⟩

#print axioms usweep_consistent
#print axioms usweep_acceptsK
#print axioms usweep_outcome_consistent

end Sgcheck.U.Sweep
