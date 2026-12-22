module

public import Sgcheck.U.Sweep
public import Sgcheck.U.TrSound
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
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The sweep's steps are sound -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.Checker VEnv

section
variable {env : VEnv} {tcx : TCx}

/-- The type run of a value row: the image of the source type, and a type. -/
def TyPost (kp : Soulgem.Spec.KProfile) (env : VEnv) (tcx : TCx) (ts : TSt) (tyS ty : Nat) (ts1 : TSt) : Prop :=
  ∃ img, TrKt kp tcx [] [] (ts.src.tm tyS) img ∧ ImgAt ts1.u.s [] ty (normLvE img) ∧
    LevelsWF tcx.Us.length img ∧ ∃ u, env.IsDefEq tcx.Us.length [] (normLvE img) img (.sort u)

theorem tyRun_sound {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {ts : TSt} (hT : TOK kp env tcx (fresh ts)) {tyS : Nat}
    (he : tyS < ts.src.size) {ty : Nat} {ts1 : TSt} (h : tyRun kp tcx tyS ts = (.ok ty, ts1)) :
    TOK kp env tcx ts1 ∧ TExt (fresh ts) ts1 ∧ TyPost kp env tcx ts tyS ty ts1 := by
  have hch0 : ∀ ts' : TSt, TCh kp tcx ts'.tc ts'.src 0 0 [] [] := fun _ => .zero
  have h1 : TOk kp env tcx (TM.tr kp tcx M.depth 0 tyS) (fresh ts) (fun j ts' =>
      ∃ img, TrKt kp tcx [] [] (ts.src.tm tyS) img ∧ ImgAt ts'.u.s [] j (normLvE img) ∧
        LevelsWF tcx.Us.length img) := by
    intro a ts' hr
    exact TM.tr_sound hM hI henv hN hT (hch0 _) he M.depth hr
  have hm : TOk kp env tcx (do
      let ty ← TM.tr kp tcx M.depth 0 tyS
      let _ ← TM.u (M.checkSort tcx.u M.depth 0 ty)
      pure ty : TM Nat) (fresh ts) (fun ty ts1 => TyPost kp env tcx ts tyS ty ts1) := by
    refine tok_bind _ h1 ?_
    rintro ty ts' hT' hE' ⟨img, hTr, hj, hw⟩
    refine tok_bind _ (tok_checkSort hM hI hT' (hch0 ts') hj (levelsWF_normLvE hw)) ?_
    rintro u ts'' hT'' hE'' ⟨st, rfl, hq⟩
    refine tok_pure ty hT'' ⟨img, hTr, hj.le hT'.hu.store hE''.u.store, hw, ?_⟩
    · have hq' : env.HasType tcx.Us.length [] (normLvE img) (.sort u) := hq
      exact ⟨u, VEnv.IsDefEq.eqUpToLevels hM.ordered (show OnCtx ([] : List VExpr) (env.IsType tcx.Us.length) from trivial) hq' (eqUpTo_of_norm hw)⟩
  have hr : (do
      let ty ← TM.tr kp tcx M.depth 0 tyS
      let _ ← TM.u (M.checkSort tcx.u M.depth 0 ty)
      pure ty : TM Nat) (fresh ts) = .ok ty ts1 := by
    unfold tyRun runTM at h
    split at h
    · rename_i a ts' hrun
      cases h
      exact hrun
    · cases h
  exact hm ty ts1 hr

theorem valRun_sound {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {ts : TSt} (hT : TOK kp env tcx ts) {valS tyI : Nat}
    (he : valS < ts.src.size) {imgT : VExpr} (hit : ImgAt ts.u.s [] tyI (normLvE imgT))
    (_hwT : LevelsWF tcx.Us.length imgT) (hu : ∃ u, env.IsDefEq tcx.Us.length [] (normLvE imgT) imgT (.sort u))
    {vi : Nat} {ts1 : TSt} (h : valRun kp tcx valS tyI ts = (.ok vi, ts1)) :
    TOK kp env tcx ts1 ∧ TExt ts ts1 ∧ ∃ img, TrKt kp tcx [] [] (ts.src.tm valS) img ∧ ImgAt ts1.u.s [] vi (normLvE img) ∧
      LevelsWF tcx.Us.length img ∧ env.HasType tcx.Us.length [] img imgT := by
  have hch0 : ∀ ts' : TSt, TCh kp tcx ts'.tc ts'.src 0 0 [] [] := fun _ => .zero
  have h1 : TOk kp env tcx (TM.tr kp tcx M.depth 0 valS) ts (fun j ts' =>
      ∃ img, TrKt kp tcx [] [] (ts.src.tm valS) img ∧ ImgAt ts'.u.s [] j (normLvE img) ∧
        LevelsWF tcx.Us.length img) := by
    intro a ts' hr
    exact TM.tr_sound hM hI henv hN hT (hch0 _) he M.depth hr
  have hm : TOk kp env tcx (do
      let vi ← TM.tr kp tcx M.depth 0 valS
      unless ← TM.hasType tcx 0 vi tyI do throw "value type mismatch"
      pure vi : TM Nat) ts (fun vi ts1 => ∃ img, TrKt kp tcx [] [] (ts.src.tm valS) img ∧ ImgAt ts1.u.s [] vi (normLvE img) ∧
        LevelsWF tcx.Us.length img ∧
        env.HasType tcx.Us.length [] (normLvE img) (normLvE imgT)) := by
    refine tok_bind _ h1 ?_
    rintro vi ts' hT' hE' ⟨img, hTr, hj, hw⟩
    have hTT : env.IsType tcx.Us.length (([] : List VExpr).map normLvE) (normLvE imgT) := by
      obtain ⟨u, hu⟩ := hu
      exact ⟨u, hu.hasType.1⟩
    refine tok_bind _ (tok_hasType hM hI hT' (hch0 ts') hj (hit.le hT.hu.store hE'.u.store) (levelsWF_normLvE hw) hTT) ?_
    rintro b ts'' hT'' hE'' ⟨st, rfl, hb⟩
    by_cases hbt : b = true
    · subst hbt
      exact tok_pure vi hT'' ⟨img, hTr, hj.le hT'.hu.store hE''.u.store, hw, hb rfl⟩
    · have hbf : b = false := by simpa using hbt
      subst hbf
      exact tok_throw _ _ _
  have hr : (do
      let vi ← TM.tr kp tcx M.depth 0 valS
      unless ← TM.hasType tcx 0 vi tyI do throw "value type mismatch"
      pure vi : TM Nat) ts = .ok vi ts1 := by
    unfold valRun runTM at h
    split at h
    · rename_i a ts' hrun
      cases h
      exact hrun
    · cases h
  obtain ⟨hT1, hE1, img, hTr, hj, hw, hq⟩ := hm vi ts1 hr
  refine ⟨hT1, hE1, img, hTr, hj, hw, ?_⟩
  obtain ⟨u, hu⟩ := hu
  have h2 : env.HasType tcx.Us.length ([] : List VExpr) img (normLvE imgT) :=
    hasType_exact hM.ordered (Γ := []) (fun _ h => absurd h List.not_mem_nil) trivial hw hq
  exact hu.defeqDF h2

theorem value_rows_sound {kp : Soulgem.Spec.KProfile} (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {ts : TSt} (hT : TOK kp env tcx (fresh ts)) {tyS valS : Nat}
    (hts : tyS < ts.src.size) (hvs : valS < ts.src.size) {ty vi : Nat} {ts1 ts2 : TSt}
    (hty : tyRun kp tcx tyS ts = (.ok ty, ts1)) (hval : valRun kp tcx valS ty ts1 = (.ok vi, ts2)) :
    TOK kp env tcx ts2 ∧ TExt (fresh ts) ts2 ∧ ∃ imgT imgV, TrKt kp tcx [] [] (ts.src.tm tyS) imgT ∧
      TrKt kp tcx [] [] (ts.src.tm valS) imgV ∧ ImgAt ts2.u.s [] ty (normLvE imgT) ∧
      ImgAt ts2.u.s [] vi (normLvE imgV) ∧ LevelsWF tcx.Us.length imgT ∧
      LevelsWF tcx.Us.length imgV ∧ env.HasType tcx.Us.length [] imgV imgT := by
  obtain ⟨hT1, hE1, imgT, hTr1, hj1, hw1, hu1⟩ := tyRun_sound hM hI henv hN hT hts hty
  have hvs1 : valS < ts1.src.size := Nat.lt_of_lt_of_le hvs hE1.src.size
  obtain ⟨hT2, hE2, imgV, hTr2, hj2, hw2, hHT⟩ := valRun_sound hM hI henv hN hT1 hvs1 hj1 hw1 hu1 hval
  refine ⟨hT2, hE1.trans hE2, imgT, imgV, hTr1, ?_, hj1.le hT1.hu.store hE2.u.store, hj2, hw1, hw2, hHT⟩
  have e : ts1.src.tm valS = ts.src.tm valS := hE1.src.tm hvs
  rwa [e] at hTr2

end

end Sgcheck.U.Sweep
