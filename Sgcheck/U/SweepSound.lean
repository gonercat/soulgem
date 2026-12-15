import Sgcheck.U.Sweep
import Sgcheck.U.TrSound

/-! # The sweep's steps are sound

The sweep (`Sweep.run`) is an IO shell around pure steps; each pure step is stated here against the chain of Spec_K's
environments. This file holds the value step: a definition, theorem or opaque row's type and value runs
(`tyRun`, `valRun`) deliver `DefImage` and `DefWF`. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.Checker VEnv

section
variable {env : VEnv} {tcx : TCx}

/-- The type run of a value row: the image of the source type, and a type. -/
def TyPost (env : VEnv) (tcx : TCx) (ts : TSt) (tyS ty : Nat) (ts1 : TSt) : Prop :=
  ∃ img, TrKt tcx [] [] (ts.src.tm tyS) img ∧ ty < ts1.u.s.size ∧ ts1.u.s.tm ty = normLvE img ∧
    LevelsWF tcx.Us.length img ∧ ∃ u, env.IsDefEq tcx.Us.length [] (normLvE img) img (.sort u)

theorem tyRun_sound (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {ts : TSt} (hT : TOK env tcx (fresh ts)) {tyS : Nat}
    (he : tyS < ts.src.size) {ty : Nat} {ts1 : TSt} (h : tyRun tcx tyS ts = (.ok ty, ts1)) :
    TOK env tcx ts1 ∧ TExt (fresh ts) ts1 ∧ TyPost env tcx ts tyS ty ts1 := by
  have hch0 : ∀ ts' : TSt, TCh tcx ts'.tc ts'.src 0 0 [] [] := fun _ => .zero
  have h1 : TOk env tcx (TM.tr tcx M.depth 0 tyS) (fresh ts) (fun j ts' =>
      ∃ img, TrKt tcx [] [] (ts.src.tm tyS) img ∧ j < ts'.u.s.size ∧ ts'.u.s.tm j = normLvE img ∧
        LevelsWF tcx.Us.length img) := by
    intro a ts' hr
    obtain ⟨hT', hE', img, hTr, hj, hm, hw⟩ := TM.tr_sound hM hI henv hN hT (hch0 _) he M.depth hr
    exact ⟨hT', hE', img, hTr, hj, hm, hw⟩
  have hm : TOk env tcx (do
      let ty ← TM.tr tcx M.depth 0 tyS
      let _ ← TM.u (M.checkSort tcx.u M.depth 0 ty)
      pure ty : TM Nat) (fresh ts) (fun ty ts1 => TyPost env tcx ts tyS ty ts1) := by
    refine tok_bind _ h1 ?_
    rintro ty ts' hT' hE' ⟨img, hTr, hj, hm, hw⟩
    have hlv : LevelsWF tcx.Us.length (ts'.u.s.tm ty) := by rw [hm]; exact levelsWF_normLvE hw
    refine tok_bind _ (tok_checkSort hM hI hT' (hch0 ts') hj hlv) ?_
    rintro u ts'' hT'' hE'' ⟨st, rfl, hq⟩
    refine tok_pure ty hT'' ⟨img, hTr, ?_, ?_, hw, ?_⟩
    · exact Nat.lt_of_lt_of_le hj hE''.u.store.size
    · exact (hE''.u.store.tm ty hj).trans hm
    · have hq' : env.HasType tcx.Us.length [] (normLvE img) (.sort u) := by simpa [hm] using hq
      exact ⟨u, VEnv.IsDefEq.eqUpToLevels hM.ordered (show OnCtx ([] : List VExpr) (env.IsType tcx.Us.length) from trivial) hq' (eqUpTo_of_norm hw)⟩
  have hr : (do
      let ty ← TM.tr tcx M.depth 0 tyS
      let _ ← TM.u (M.checkSort tcx.u M.depth 0 ty)
      pure ty : TM Nat) (fresh ts) = .ok ty ts1 := by
    unfold tyRun runTM at h
    split at h
    · rename_i a ts' hrun
      cases h
      exact hrun
    · cases h
  exact hm ty ts1 hr

/-- The value run of a value row: the image of the source value, and a term of the type's image. -/
theorem valRun_sound (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {ts : TSt} (hT : TOK env tcx ts) {valS tyI : Nat}
    (he : valS < ts.src.size) (hty : tyI < ts.u.s.size) {imgT : VExpr} (hit : ts.u.s.tm tyI = normLvE imgT)
    (hwT : LevelsWF tcx.Us.length imgT) (hu : ∃ u, env.IsDefEq tcx.Us.length [] (normLvE imgT) imgT (.sort u))
    {vi : Nat} {ts1 : TSt} (h : valRun tcx valS tyI ts = (.ok vi, ts1)) :
    TOK env tcx ts1 ∧ TExt ts ts1 ∧ ∃ img, TrKt tcx [] [] (ts.src.tm valS) img ∧ vi < ts1.u.s.size ∧
      ts1.u.s.tm vi = normLvE img ∧ LevelsWF tcx.Us.length img ∧ env.HasType tcx.Us.length [] img imgT := by
  have hch0 : ∀ ts' : TSt, TCh tcx ts'.tc ts'.src 0 0 [] [] := fun _ => .zero
  have h1 : TOk env tcx (TM.tr tcx M.depth 0 valS) ts (fun j ts' =>
      ∃ img, TrKt tcx [] [] (ts.src.tm valS) img ∧ j < ts'.u.s.size ∧ ts'.u.s.tm j = normLvE img ∧
        LevelsWF tcx.Us.length img) := by
    intro a ts' hr
    obtain ⟨hT', hE', img, hTr, hj, hm, hw⟩ := TM.tr_sound hM hI henv hN hT (hch0 _) he M.depth hr
    exact ⟨hT', hE', img, hTr, hj, hm, hw⟩
  have hm : TOk env tcx (do
      let vi ← TM.tr tcx M.depth 0 valS
      unless ← TM.hasType tcx 0 vi tyI do throw "value type mismatch"
      pure vi : TM Nat) ts (fun vi ts1 => ∃ img, TrKt tcx [] [] (ts.src.tm valS) img ∧ vi < ts1.u.s.size ∧
        ts1.u.s.tm vi = normLvE img ∧ LevelsWF tcx.Us.length img ∧
        env.HasType tcx.Us.length [] (normLvE img) (normLvE imgT)) := by
    refine tok_bind _ h1 ?_
    rintro vi ts' hT' hE' ⟨img, hTr, hj, hm, hw⟩
    have hlv : LevelsWF tcx.Us.length (ts'.u.s.tm vi) := by rw [hm]; exact levelsWF_normLvE hw
    have hty' : tyI < ts'.u.s.size := Nat.lt_of_lt_of_le hty hE'.u.store.size
    have hit' : ts'.u.s.tm tyI = normLvE imgT := (hE'.u.store.tm tyI hty).trans hit
    have hTT : env.IsType tcx.Us.length (([] : List VExpr).map normLvE) (ts'.u.s.tm tyI) := by
      obtain ⟨u, hu⟩ := hu
      exact ⟨u, by rw [hit']; exact hu.hasType.1⟩
    refine tok_bind _ (tok_hasType hM hI hT' (hch0 ts') hj hty' hlv hTT) ?_
    rintro b ts'' hT'' hE'' ⟨st, rfl, hb⟩
    by_cases hbt : b = true
    · subst hbt
      have hq := hb rfl
      rw [hm, hit'] at hq
      refine tok_pure vi hT'' ⟨img, hTr, ?_, ?_, hw, hq⟩
      · exact Nat.lt_of_lt_of_le hj hE''.u.store.size
      · exact (hE''.u.store.tm vi hj).trans hm
    · have hbf : b = false := by simpa using hbt
      subst hbf
      exact tok_throw _ _ _
  have hr : (do
      let vi ← TM.tr tcx M.depth 0 valS
      unless ← TM.hasType tcx 0 vi tyI do throw "value type mismatch"
      pure vi : TM Nat) ts = .ok vi ts1 := by
    unfold valRun runTM at h
    split at h
    · rename_i a ts' hrun
      cases h
      exact hrun
    · cases h
  obtain ⟨hT1, hE1, img, hTr, hj, hm', hw, hq⟩ := hm vi ts1 hr
  refine ⟨hT1, hE1, img, hTr, hj, hm', hw, ?_⟩
  obtain ⟨u, hu⟩ := hu
  have h2 : env.HasType tcx.Us.length ([] : List VExpr) img (normLvE imgT) :=
    hasType_exact hM.ordered (Γ := []) (fun _ h => absurd h List.not_mem_nil) trivial hw hq
  exact hu.defeqDF h2

/-- A definition, theorem or opaque row whose type and value runs both pass: the images are `TrK` images of the source
type and value, and the value has the type (`DefImage` and `DefWF` once the row's name and level count are attached). -/
theorem value_rows_sound (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {ts : TSt} (hT : TOK env tcx (fresh ts)) {tyS valS : Nat}
    (hts : tyS < ts.src.size) (hvs : valS < ts.src.size) {ty vi : Nat} {ts1 ts2 : TSt}
    (hty : tyRun tcx tyS ts = (.ok ty, ts1)) (hval : valRun tcx valS ty ts1 = (.ok vi, ts2)) :
    TOK env tcx ts2 ∧ TExt (fresh ts) ts2 ∧ ∃ imgT imgV, TrKt tcx [] [] (ts.src.tm tyS) imgT ∧
      TrKt tcx [] [] (ts.src.tm valS) imgV ∧ ty < ts2.u.s.size ∧ vi < ts2.u.s.size ∧
      ts2.u.s.tm ty = normLvE imgT ∧ ts2.u.s.tm vi = normLvE imgV ∧ LevelsWF tcx.Us.length imgT ∧
      LevelsWF tcx.Us.length imgV ∧ env.HasType tcx.Us.length [] imgV imgT := by
  obtain ⟨hT1, hE1, imgT, hTr1, hj1, hm1, hw1, hu1⟩ := tyRun_sound hM hI henv hN hT hts hty
  have hvs1 : valS < ts1.src.size := Nat.lt_of_lt_of_le hvs hE1.src.size
  obtain ⟨hT2, hE2, imgV, hTr2, hj2, hm2, hw2, hHT⟩ :=
    valRun_sound hM hI henv hN hT1 hvs1 hj1 hm1 hw1 hu1 hval
  refine ⟨hT2, hE1.trans hE2, imgT, imgV, hTr1, ?_, Nat.lt_of_lt_of_le hj1 hE2.u.store.size, hj2, ?_, hm2, hw1, hw2, hHT⟩
  · have e : ts1.src.tm valS = ts.src.tm valS := hE1.src.tm hvs
    rwa [e] at hTr2
  · exact (hE2.u.store.tm ty hj1).trans hm1

end

end Sgcheck.U.Sweep
