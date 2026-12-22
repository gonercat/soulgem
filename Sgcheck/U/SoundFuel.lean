module

public meta import Sgcheck.U.Inst
public import Sgcheck.U.SoundDelta
public import Sgcheck.U.SoundUnit
public import Sgcheck.U.SoundRec
import all Init.Data.ByteArray.Lex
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
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
public import Batteries.Data.List.Basic
public import Lean.Declaration
public import Lean4Lean.Theory.Typing.Basic
public import Lean4Lean.Theory.Typing.Lemmas
public import Lean4Lean.Theory.Typing.Strong
public import Lean4Lean.Theory.VEnv
public import Lean4Lean.Theory.VExpr
public import Lean4Lean.Theory.VLevel
public import Sgcheck.Search.Base
public import Sgcheck.U.Check
public import Sgcheck.U.Det
public import Sgcheck.U.LevelFast
public import Sgcheck.U.Meta
public import Sgcheck.U.OpsSpec
public import Sgcheck.U.AbsSpec
public import Sgcheck.U.Store
public import Soulgem.Spec.Lit
public import Soulgem.SpecK.NatOps.LevelDec
public import Soulgem.SpecK.NatOps.Num2

@[expose] public section

namespace Sgcheck.U
open Lean Lean4Lean Soulgem

theorem checksOK_succ {env : VEnv} {U : Nat} {cx : Cx} {n : Nat} (hM : MetaK env)
    (hI : ProjInj env cx) (ihA : ∀ cx', ProjInj env cx' → ChecksOK env U cx' n) : ChecksOK env U cx (n + 1) :=
  have ih := ihA cx hI
  ⟨whnfCore_succ hM ih, reduceRec_succ hM hI ih, toCtorWhenK_succ hM ih, toCtorWhenStructure_succ hM ih, whnf_succ hM ih, reduceNat_succ hM ih,
   infer_succ hM ih, sortOf_succ hM ih, check_succ hM hI ihA, checkProj_succ hM ih, checkSort_succ hM ih, isProp_succ hM ih, defeq_succ hM ih,
   quick_succ hM ih, defeqCore_succ hM ih, proofIrrel_succ hM ih, defeqArgs_succ ih, defeqApp_succ hM ih,
   projEq_succ hM ih, offset_succ hM ih, lazyDelta_succ hM ih, etaExp_succ hM ih, etaStruct_succ hM ih, etaSat_succ hM ih, unitLike_succ hM ih,
   isUnitLike_succ hM ih, ulStruct_succ hM ih, ulFields_succ hM ih, hI⟩

theorem checksOK_zero {env : VEnv} {U : Nat} {cx : Cx} (hI : ProjInj env cx) : ChecksOK env U cx 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI⟩ <;>
    simp only [WhnfCoreOK, ReduceRecOK, ToCtorWhenKOK, ToCtorWhenStructureOK, WhnfOK, ReduceNatOK, InferOK,
      SortOfOK, CheckOK, CheckProjOK, CheckSortOK, IsPropOK, DefeqOK, QuickOK, DefeqCoreOK, ProofIrrelOK,
      DefeqArgsOK, DefeqAppOK, ProjEqOK, OffsetOK, LazyDeltaOK, EtaExpOK, EtaStructOK, EtaSatOK, UnitLikeOK, IsUnitLikeOK, UlStructOK, UlFieldsOK] <;>
    intros <;>
    simp only [M.whnfCore.eq_1, M.reduceRec.eq_1, M.toCtorWhenK.eq_1, M.toCtorWhenStructure.eq_1, M.whnf.eq_1,
      M.reduceNat.eq_1, M.infer.eq_1, M.sortOf.eq_1, M.check.eq_1, M.checkProj.eq_1, M.checkSort.eq_1, M.isProp.eq_1, M.defeq.eq_1,
      M.quick.eq_1, M.defeqCore.eq_1, M.proofIrrel.eq_1, M.defeqArgs.eq_1, M.defeqApp.eq_1, M.projEq.eq_1, M.offset.eq_1,
      M.lazyDelta.eq_1, M.etaExp.eq_1, M.etaStruct.eq_1, M.etaSat.eq_1, M.unitLike.eq_1, M.isUnitLike.eq_1,
      M.ulStruct.eq_1, M.ulFields.eq_1] <;>
    exact ok_throw _ _ _

theorem checksOK {env : VEnv} {U : Nat} (hM : MetaK env) :
    ∀ n cx, ProjInj env cx → ChecksOK env U cx n
  | 0, _, hI => checksOK_zero hI
  | n + 1, _, hI => checksOK_succ hM hI (checksOK hM n)

/-! ## The checker's answer -/

section
variable {env : VEnv} {U : Nat}

theorem checkValue_ok {cx : Cx} {st : St} {ty val : Nat} (hM : MetaK env)
    (hI : ProjInj env cx) (hx : CxOK env cx st) (hS : StOK env U st) (ht : ty < st.s.size) (hv : val < st.s.size)
    (hrt : st.s.rng ty = 0) (hrv : st.s.rng val = 0) (hct : st.s.lvl ty = 0) (hcv : st.s.lvl val = 0)
    (hlt : LevelsWF U (st.s.tm ty 0 0)) (hlv : LevelsWF U (st.s.tm val 0 0)) :
    Ok env U (M.checkValue cx ty val) st
      (fun _ _ => env.HasType U [] (st.s.tm val 0 0) (st.s.tm ty 0 0) ∧ env.IsType U [] (st.s.tm ty 0 0)) := by
  simp only [M.checkValue]
  refine ok_bind _ ((checksOK hM M.depth cx hI).checkSort 0 ty st hS hx ht) ?_
  intro u st₁ hS₁ hE₁ hq₁
  have hl1 := hE₁.store
  have hty : env.HasType U [] (st.s.tm ty 0 0) (.sort u) := by
    have := hq₁ (by rw [hl1.rng ty ht]; exact hrt) [] .refl [] (by rw [hl1.lvl ty ht, hct]; rfl)
      (Store.Fits.of_lvl0 hS₁.store (by rw [hl1.lvl ty ht]; exact hct)) .refl trivial (by rw [hl1.tm ty ht]; exact hlt)
    rwa [VExpr.lift'_refl, hl1.tm ty ht] at this
  have hv₁ := Nat.lt_of_lt_of_le hv hl1.size
  refine ok_bind _ ((checksOK hM M.depth cx hI).check 0 val st₁ hS₁ (hx.ext hE₁) hv₁) ?_
  intro vT st₂ hS₂ hE₂ hq₂
  have hE := hE₁.trans hE₂
  have hl2 := hE.store
  obtain ⟨hvT, hq₂'⟩ := hq₂
  obtain ⟨hrT, hfT, hq₂''⟩ := hq₂' (by rw [hl2.rng val hv]; exact hrv)
  have hlv2 : st₂.s.lvl val = 0 := by rw [hl2.lvl val hv]; exact hcv
  have hval : env.HasType U [] (st.s.tm val 0 0) (st₂.s.tm vT 0 0) := by
    have := hq₂'' [] .refl [] (by rw [hlv2]; rfl) (Store.Fits.of_lvl0 hS₂.store hlv2) .refl trivial
      (by rw [hl2.tm val hv]; exact hlv)
    rwa [VExpr.lift'_refl, VExpr.lift'_refl, hl2.tm val hv] at this
  have hlvT : st₂.s.lvl vT = 0 := Nat.le_zero.1 (hlv2 ▸ Store.lvl_le_of_from hS₂.store hfT)
  refine ok_bind _ ((checksOK hM M.depth cx hI).defeq 0 vT ty st₂ hS₂ (hx.ext hE) hvT
    (Nat.lt_of_lt_of_le ht hl2.size)) ?_
  intro b st₃ hS₃ hE₃ hq₃
  split
  · rename_i hb
    refine ok_pure () hS₃ ?_
    have hl3 := hE₃.store
    have hl13 := (hE.trans hE₃).store
    have hvTw : env.IsType U [] (st₂.s.tm vT 0 0) := VEnv.IsDefEq.isType hM.ordered trivial hval
    have heq : env.IsDefEqU U [] (st₂.s.tm vT 0 0) (st.s.tm ty 0 0) := by
      have := hq₃ hb (by rw [hl3.rng vT hvT]; exact hrT) (by rw [hl13.rng ty ht]; exact hrt) [] .refl []
        (by rw [hl3.lvl vT hvT, hl13.lvl ty ht, hlvT, hct]; rfl)
        (Store.Fits.of_lvl0 hS₃.store (by rw [hl3.lvl vT hvT]; exact hlvT))
        (Store.Fits.of_lvl0 hS₃.store (by rw [hl13.lvl ty ht]; exact hct)) .refl trivial
        (by rw [VExpr.lift'_refl, hl3.tm vT hvT]; exact let ⟨_, h⟩ := hvTw; ⟨_, h⟩)
        (by rw [VExpr.lift'_refl, hl13.tm ty ht]; exact ⟨_, hty⟩)
      rwa [VExpr.lift'_refl, VExpr.lift'_refl, hl3.tm vT hvT, hl13.tm ty ht] at this
    obtain ⟨_, hd⟩ := IsDefEqU.toSort (Γ := []) hM trivial hvTw heq
    exact ⟨.defeqDF hd hval, _, hty⟩
  · exact ok_throw _ _ _

end


theorem checkValue_sound {env : VEnv} {U : Nat} {cx : Cx} {st st' : St} {ty val : Nat}
    (hP : PiInjK km) (hE : CheckEnvK km env) (hI : ProjInj env cx) (hx : CxOK env cx st) (hS : StOK env U st)
    (ht : ty < st.s.size) (hv : val < st.s.size)
    (hrt : st.s.rng ty = 0) (hrv : st.s.rng val = 0) (hct : st.s.lvl ty = 0) (hcv : st.s.lvl val = 0)
    (hlt : LevelsWF U (st.s.tm ty 0 0)) (hlv : LevelsWF U (st.s.tm val 0 0))
    (h : M.checkValue cx ty val st = .ok () st') :
    env.HasType U [] (st.s.tm val 0 0) (st.s.tm ty 0 0) ∧ env.IsType U [] (st.s.tm ty 0 0) :=
  (checkValue_ok (hP.1 env hE) hI hx hS ht hv hrt hrv hct hcv hlt hlv () st' h).2.2

end Sgcheck.U
