module

public import Reach.Chain
public import Soulgem.SpecK.ModeCongr

@[expose] public section

/-! # `linkB` reads its mode only through the profile and `ruled` at the closure's heads -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.KMode

variable {m m' : KMode}

theorem recView_agree {E : List KDecl} (h : KMode.Agree m m' E) (rec : List RBlock) : recView m E rec = recView m' E rec :=
  recViewG_agree h _ rec

theorem oneB_agree {E : List KDecl} (h : KMode.Agree m m' E) (p : Name → Bool) (env : VEnv) (rec : List RBlock) (c : Name) :
    oneB m p E env rec c = oneB m' p E env rec c := by
  simp only [oneB, recView_agree h, h.1]

theorem checkAt_agree {E : List KDecl} (h : KMode.Agree m m' E) (zNs : List Name) (env : VEnv) (rec : List RBlock)
    (cs : List Name) : checkAt m zNs E env rec cs = checkAt m' zNs E env rec cs := by
  simp only [checkAt, oneB_agree h]

theorem stepB_E {km : KMode} {base : VEnv} {zNs : List Name} {s s' : LS} {k : KDecl}
    (h : stepB km base zNs s k = some s') : s'.E = s.E ++ [k] := by
  unfold stepB at h
  split at h
  · simp only [stepCore] at h
    split at h <;> cases h; rfl
  · split at h
    · simp only [stepDefn] at h; repeat' split at h
      all_goals first | (cases h; rfl) | cases h
    · simp only [stepThm] at h; repeat' split at h
      all_goals first | (cases h; rfl) | cases h
    · simp only [stepOpaq] at h; repeat' split at h
      all_goals first | (cases h; rfl) | cases h
    · split at h
      · next s₁ h₁ =>
        cases h
        simp only [stepPlain] at h₁; repeat' split at h₁
        all_goals first | (cases h₁; rfl) | cases h₁
      · simp only [stepNested] at h; repeat' split at h
        all_goals first | (cases h; rfl) | cases h
    · cases h

theorem stepB_agree {base : VEnv} {zNs : List Name} {s : LS} {k : KDecl} (h : KMode.Agree m m' (s.E ++ [k])) :
    stepB m base zNs s k = stepB m' base zNs s k := by
  unfold stepB
  split
  · simp only [stepCore, checkAt_agree h]
  · split
    · simp only [stepDefn, recView_agree h.init, checkAt_agree h, h.1]
    · simp only [stepThm, recView_agree h.init, checkAt_agree h, h.1]
    · simp only [stepOpaq, recView_agree h.init, checkAt_agree h, h.1]
    · simp only [stepPlain, stepNested, buildE_agree h.init, Soulgem.SpecK.nestedE_agree h.init, checkAt_agree h, h.1]
    · rfl

theorem runB_agree {base : VEnv} {zNs : List Name} :
    ∀ {ks : List KDecl} {s : LS}, KMode.Agree m m' (s.E ++ ks) → runB m base zNs s ks = runB m' base zNs s ks
  | [], _, _ => rfl
  | k :: ks, s, h => by
    have h₁ : KMode.Agree m m' (s.E ++ [k]) := h.mono fun j hj => by
      rcases List.mem_append.1 hj with hj | hj
      · exact List.mem_append_left _ hj
      · exact List.mem_append_right _ (List.mem_cons.2 (.inl (List.mem_singleton.1 hj)))
    simp only [runB, stepB_agree h₁]
    split
    · next s' hs =>
      exact runB_agree (h.mono fun j hj => by
        rw [stepB_E hs] at hj
        simpa only [List.append_assoc, List.singleton_append] using hj)
    · rfl

theorem linkB_agree {base : VEnv} {zE : List KDecl} (h : KMode.Agree m m' zE) (zConsts : List (Name × VConstant))
    (zDefs : List (Name × VDefEq)) (zRcs : List RBlock) :
    linkB m base zE zConsts zDefs zRcs = linkB m' base zE zConsts zDefs zRcs := by
  have h0 : KMode.Agree m m' [] := h.mono fun _ hj => nomatch hj
  simp only [linkB, checkAt_agree h0, runB_agree (base := base) (zNs := zConsts.map Prod.fst) (s := ⟨[], base, [], []⟩)
    (by simpa using h)]

theorem linkB_congr_agrees {p : KProfile} {base : VEnv} {zE : List KDecl} {zConsts : List (Name × VConstant)}
    {zDefs : List (Name × VDefEq)} {zRcs : List RBlock} (hp : m.prof = p) (hm : m.AgreesOn zE = true) :
    linkB m base zE zConsts zDefs zRcs = linkB (ofLog p zE) base zE zConsts zDefs zRcs :=
  linkB_agree (agree_ofLog hp hm) zConsts zDefs zRcs

end Soulgem.SpecK.Transfer
