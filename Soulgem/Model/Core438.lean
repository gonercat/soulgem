module

public import Soulgem.Model.Admits
public import Soulgem.Model.CoreBase438
import all Init.Data.Array.Basic
import all Init.Data.Format.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Init.Tactics
import all Lean.Level

@[expose] public section

/-! # The core model at Lean v4.38.0-rc1: `Quot` in `Sort (max 1 u)` (quot.cpp:63) -/

namespace Soulgem.Core
open ConLeche ConLeche.SetTheory Lean4Lean Soulgem Soulgem.Nested

universe u
variable {V : Type u} [SetTheory V]

/-! ## The interpretation: the `u ≠ 0` quotient at every level -/

noncomputable def stage438 : CInterp V := fun c ls =>
  if c = `Quot then lamTel M0 ls quotTel
    (fun ρ => image (cls (ρ.getD 1 pt) (ρ.getD 0 pt)) (ρ.getD 1 pt)) []
  else if c = `Quot.mk then lamTel M0 ls quotMkTel
    (fun ρ => cls (ρ.getD 2 pt) (ρ.getD 1 pt) (ρ.getD 0 pt)) []
  else coreM c ls

noncomputable def coreM438 : CInterp V := fun c ls =>
  if c = `Quot.lift then lamTel stage438 ls quotLiftTel
    (fun ρ => app (ρ.getD 2 pt) (eps (ρ.getD 0 pt))) []
  else stage438 c ls

abbrev NQ (c : Name) : Prop := c ≠ `Quot ∧ c ≠ `Quot.mk ∧ c ≠ `Quot.lift

theorem coreM438_eq {c : Name} (h : NQ c) : coreM438 (V := V) c = coreM c := by
  funext ls; unfold coreM438 stage438
  rw [ite_eq_right h.2.2, ite_eq_right h.1, ite_eq_right h.2.1]

theorem interp438_eq {e : VExpr} (h : ∀ c ∈ cnames e, NQ c) (ls : List Nat) (ρ : List V) :
    interp coreM438 ls e ρ = interp coreM ls e ρ :=
  interp_congr (constsIn_of_cnames fun c hc => coreM438_eq (h c hc)) ρ

theorem lamTel_m0_438 {ls : List Nat} {As : List VExpr} {body : List V → V} {ρ : List V}
    (h : ∀ A ∈ As, ConstsIn (fun _ => False) A) :
    lamTel M0 ls As body ρ = lamTel coreM438 ls As body ρ :=
  lamTel_congrM fun A hA => (h A hA).mono fun _ hc => hc.elim

theorem coreM438_Quot (ls : List Nat) : coreM438 (V := V) `Quot ls = lamTel M0 ls quotTel
    (fun ρ => image (cls (ρ.getD 1 pt) (ρ.getD 0 pt)) (ρ.getD 1 pt)) [] := by
  unfold coreM438 stage438; rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem coreM438_mk (ls : List Nat) : coreM438 (V := V) `Quot.mk ls = lamTel M0 ls quotMkTel
    (fun ρ => cls (ρ.getD 2 pt) (ρ.getD 1 pt) (ρ.getD 0 pt)) [] := by
  unfold coreM438 stage438; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem coreM438_lift (ls : List Nat) : coreM438 (V := V) `Quot.lift ls = lamTel coreM438 ls quotLiftTel
    (fun ρ => app (ρ.getD 2 pt) (eps (ρ.getD 0 pt))) [] := by
  have e : coreM438 (V := V) `Quot.lift ls = lamTel stage438 ls quotLiftTel
      (fun ρ => app (ρ.getD 2 pt) (eps (ρ.getD 0 pt))) [] := by
    unfold coreM438; rw [ite_eq_left rfl]
  have hs : ∀ c, c ≠ `Quot.lift → stage438 (V := V) c = coreM438 c := fun c hc => by
    funext ls; unfold coreM438; rw [ite_eq_right hc]
  rw [e]
  exact lamTel_congrM fun A hA => (constsIn_of_cnames (P := fun c => c ≠ `Quot.lift)
    (by revert A; decide) : ConstsIn _ A).mono fun c hc => hs c hc

theorem quot438_mem_univ {u : Nat} {α r : V} (hα : α ∈ˢ univ u) :
    image (cls α r) α ∈ˢ (univ (max 1 u) : V) := by
  have hα' : α ∈ˢ (univ (max 1 u) : V) := univ_mono (Nat.le_max_right 1 u) _ hα
  have hU := univ_isTGUniverse (V := V) (Nat.pos_iff_ne_zero.mp
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 u)))
  exact hU.image_mem hα' fun a _ => hU.mem_of_subset_mem hα' sep_subset

section
variable {u : Nat}

theorem app_Eq438 {α a b : V} (hα : α ∈ˢ univ u) (ha : a ∈ˢ α) (hb : b ∈ˢ α) :
    app (app (app (coreM438 `Eq [u]) α) a) b = truthVal (a = b) := by
  rw [coreM438_eq (by decide)]; exact app_Eq hα ha hb

theorem app_Quot438 {α r : V} (hα : α ∈ˢ univ u) (hr : r ∈ˢ relSet α) :
    app (app (coreM438 `Quot [u]) α) r = image (cls α r) α := by
  rw [coreM438_Quot]
  have := apps_lamTel (M := M0) (ls := [u])
    (body := fun ρ => image (cls (ρ.getD 1 pt) (ρ.getD 0 pt)) (ρ.getD 1 pt)) (As := quotTel)
    (ρ := []) (xs := [α, r]) (.cons (by simpa [interp, VLevel.eval] using hα)
      (.cons (by rw [interp_relTy]; exact hr) .nil))
  simpa using this

theorem app_mk438 {α r a : V} (hα : α ∈ˢ univ u) (hr : r ∈ˢ relSet α) (ha : a ∈ˢ α) :
    app (app (app (coreM438 `Quot.mk [u]) α) r) a = cls α r a := by
  rw [coreM438_mk]
  have := apps_lamTel (M := M0) (ls := [u])
    (body := fun ρ => cls (ρ.getD 2 pt) (ρ.getD 1 pt) (ρ.getD 0 pt))
    (As := quotMkTel) (ρ := []) (xs := [α, r, a]) (.cons (by simpa [interp, VLevel.eval] using hα)
      (.cons (by rw [interp_relTy]; exact hr) (.cons (by simpa [interp] using ha) .nil)))
  simpa using this

end

/-! ## The constants inhabit their types -/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem mem_nq {c : Name} (hc : NQ c) {T : VExpr} (hT : ∀ x ∈ cnames T, NQ x) {ls : List Nat}
    {ρ : List V} (h : coreM c ls ∈ˢ interp coreM ls T ρ) : coreM438 c ls ∈ˢ interp coreM438 ls T ρ := by
  rw [coreM438_eq hc, interp438_eq hT]; exact h

theorem mem_Quot438 (ls : List Nat) (ρ : List V) :
    coreM438 `Quot ls ∈ˢ interp coreM438 ls quotConst438.type ρ := by
  rw [interp_closed coreM438 ls (by simp [quotConst438, quotLvl, quotTel, relTy, forallTel,
    VExpr.ClosedN]) ρ]
  show _ ∈ˢ interp coreM438 ls (forallTel quotTel (.sort quotLvl)) []
  rw [coreM438_Quot, lamTel_m0_438 (by simp [quotTel, relTy, ConstsIn])]
  refine lamTel_mem fun xs hxs => ?_
  obtain ⟨α, _, rfl, hα, r, _, rfl, -, rfl⟩ := by
    simpa only [quotTel, Ext_cons_iff, Ext_nil_iff] using hxs
  simp only [interp, VLevel.eval] at hα
  simpa [interp, VLevel.eval, quotLvl] using quot438_mem_univ (r := r) hα

theorem mem_Quot_mk438 (ls : List Nat) (hl : ls.length = 1) (ρ : List V) :
    coreM438 `Quot.mk ls ∈ˢ interp coreM438 ls quotMkConst.type ρ := by
  obtain ⟨u, rfl⟩ := ls1 hl
  rw [interp_closed coreM438 _ (by simp [quotMk_ty, quotMkTel, relTy, forallTel, VExpr.ClosedN]) ρ,
    quotMk_ty, coreM438_mk, lamTel_m0_438 (by simp [quotMkTel, relTy, ConstsIn])]
  refine lamTel_mem fun xs hxs => ?_
  obtain ⟨α, _, rfl, hα, r, _, rfl, hr, a, _, rfl, ha, rfl⟩ := by
    simpa only [quotMkTel, Ext_cons_iff, Ext_nil_iff] using hxs
  rw [interp_relTy] at hr
  vsimp at hα ha
  vsimp
  rw [app_Quot438 hα hr]; exact mem_image.mpr ⟨a, ha, rfl⟩

theorem mem_Quot_lift438 (ls : List Nat) (hl : ls.length = 2) (ρ : List V) :
    coreM438 `Quot.lift ls ∈ˢ interp coreM438 ls quotLiftConst.type ρ := by
  obtain ⟨u, v, rfl⟩ := ls2 hl
  rw [interp_closed coreM438 _ (by simp [quotLift_ty, quotLiftTel, relTy, cTy, forallTel,
    VExpr.ClosedN]) ρ, quotLift_ty, coreM438_lift]
  refine lamTel_mem fun xs hxs => ?_
  obtain ⟨α, _, rfl, hα, r, _, rfl, hr, β, _, rfl, hβ, f, _, rfl, hf, c, _, rfl, -,
    q, _, rfl, hq, rfl⟩ := by simpa only [quotLiftTel, Ext_cons_iff, Ext_nil_iff] using hxs
  rw [interp_relTy] at hr
  vsimp at hα hβ hf hq
  rw [app_Quot438 hα hr] at hq
  vsimp
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
  exact app_mem_cpi hf (mem_cls.mp (eps_mem (mem_cls_self (r := r) ha))).1

theorem mem_Quot_ind438 (ls : List Nat) (hl : ls.length = 1) (ρ : List V) :
    coreM438 `Quot.ind ls ∈ˢ interp coreM438 ls quotIndConst.type ρ := by
  obtain ⟨u, rfl⟩ := ls1 hl
  rw [interp_closed coreM438 _ (by simp [quotInd_ty, quotIndTel, relTy, forallTel,
    VExpr.ClosedN]) ρ, quotInd_ty, coreM438_eq (by decide),
    coreM_pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ← lamTel_pt (M := coreM438) (ls := [u]) (As := quotIndTel) (ρ := [])]
  refine lamTel_mem fun xs hxs => ?_
  obtain ⟨α, _, rfl, hα, r, _, rfl, hr, mot, _, rfl, hmot, h, _, rfl, hh, q, _, rfl, hq, rfl⟩ := by
    simpa only [quotIndTel, Ext_cons_iff, Ext_nil_iff] using hxs
  rw [interp_relTy] at hr
  vsimp at hα hmot hh hq
  rw [app_Quot438 hα hr] at hq hmot
  vsimp
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
  have h1 := app_mem_cpi hh ha
  rw [app_mk438 hα hr ha] at h1
  exact pt_mem_of_mem_prop (app_mem_cpi hmot hq) h1

theorem mem_Quot_sound438 (ls : List Nat) (hl : ls.length = 1) (ρ : List V) :
    coreM438 `Quot.sound ls ∈ˢ interp coreM438 ls Quot_sound_c438.type ρ := by
  obtain ⟨u, rfl⟩ := ls1 hl
  rw [interp_closed coreM438 _ (by simp [Quot_sound_c438, Quot_sound_tel, Quot_sound_res438, quotLvl,
    forallTel, VExpr.ClosedN]) ρ, coreM438_eq (by decide),
    coreM_pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ← lamTel_pt (M := coreM438) (ls := [u]) (As := Quot_sound_tel) (ρ := [])]
  refine lamTel_mem fun xs hxs => ?_
  obtain ⟨α, _, rfl, hα, r, _, rfl, hr, a, _, rfl, ha, b, _, rfl, hb, h, _, rfl, hh, rfl⟩ := by
    simpa only [Quot_sound_tel, Ext_cons_iff, Ext_nil_iff] using hxs
  vsimp at hα hr ha hb hh
  have hr' : r ∈ˢ relSet α := by simpa [relSet] using hr
  vsimp [Quot_sound_res438, quotLvl]
  rw [app_Quot438 hα hr', app_mk438 hα hr' ha, app_mk438 hα hr' hb,
    app_Eq438 (quot438_mem_univ hα) (mem_image.mpr ⟨a, ha, rfl⟩) (mem_image.mpr ⟨b, hb, rfl⟩)]
  exact pt_mem_truthVal (cls_eq (.rel ⟨ha, hb, pt_mem_of_mem_prop (app_rel_prop hr' ha hb) hh⟩))

/-! ## The iota rules -/

theorem iota_nq {df : VDefEq} (h1 : ∀ x ∈ cnames df.lhs, NQ x) (h2 : ∀ x ∈ cnames df.rhs, NQ x)
    (h3 : ∀ x ∈ cnames df.type, NQ x) {ls : List Nat} {ρ : List V}
    (H : interp coreM ls df.lhs ρ = interp coreM ls df.rhs ρ ∧
      interp coreM ls df.lhs ρ ∈ˢ interp coreM ls df.type ρ) :
    interp coreM438 ls df.lhs ρ = interp coreM438 ls df.rhs ρ ∧
      interp coreM438 ls df.lhs ρ ∈ˢ interp coreM438 ls df.type ρ := by
  rw [interp438_eq h1, interp438_eq h2, interp438_eq h3]; exact H

theorem iota_Quot438 (ls : List Nat) (hl : ls.length = 2) (ρ : List V) :
    interp coreM438 ls quotDefEq.lhs ρ = interp coreM438 ls quotDefEq.rhs ρ ∧
    interp coreM438 ls quotDefEq.lhs ρ ∈ˢ interp coreM438 ls quotDefEq.type ρ := by
  obtain ⟨u, v, rfl⟩ := ls2 hl
  refine iota_of quotDefEq_eq (by rw [defeq_eq]; simp [relTy, cTy, VExpr.ClosedN])
    (fun xs hxs => ?_) ρ
  obtain ⟨α, _, rfl, hα, r, _, rfl, hr, β, _, rfl, hβ, f, _, rfl, hf, c, _, rfl, hc,
    a, _, rfl, ha, rfl⟩ := by simpa only [quotIotaTel, Ext_cons_iff, Ext_nil_iff] using hxs
  have hα1 := hα; have hβ1 := hβ; have hf1 := hf; have ha1 := ha
  rw [interp_relTy] at hr
  vsimp at hα1 hβ1 hf1 ha1
  have hExt : Ext coreM438 [u, v] quotLiftTel [] [α, r, β, f, c, cls α r a] := by
    simp only [quotLiftTel, Ext_cons_iff, Ext_nil_iff]
    refine ⟨_, _, rfl, hα, _, _, rfl, by rw [interp_relTy]; exact hr, _, _, rfl, hβ, _, _, rfl, hf,
      _, _, rfl, hc, _, _, rfl, ?_, rfl⟩
    vsimp; rw [app_Quot438 hα1 hr]; exact mem_image.mpr ⟨a, ha1, rfl⟩
  have hap := apps_lamTel (body := fun ρ => app (ρ.getD 2 pt) (eps (ρ.getD 0 pt))) hExt
  simp only [List.foldl, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_nil, List.getD_cons_zero, List.getD_cons_succ] at hap
  vsimp [quotIotaL]
  rw [app_mk438 hα1 hr ha1, coreM438_lift, hap]
  refine ⟨?_, app_mem_cpi hf1 ha1⟩
  have hc' : c ∈ˢ interp coreM [u, v] cTy [f, β, r, α] := by
    rw [← interp438_eq (by decide)]; exact hc
  exact (respects hβ1 hf1 hc' (mem_cls.mp (eps_mem (mem_cls_self (r := r) ha1))).2).symm

/-! ## The model -/

theorem coreM438_model : IsModel (coreM438 (V := V)) coreEnv438 := by
  constructor
  · intro c ci h ls hl ρ
    have := lookupC_mem h
    simp only [coreConsts438, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_nq (by decide) (by decide) (mem_Eq ls ρ)
    · exact mem_nq (by decide) (by decide) (mem_Eq_refl ls hl ρ)
    · exact mem_nq (by decide) (by decide) (mem_Eq_rec ls hl ρ)
    · exact mem_nq (by decide) (by decide) (mem_Iff ls ρ)
    · exact mem_nq (by decide) (by decide) (mem_Iff_intro ls hl ρ)
    · exact mem_nq (by decide) (by decide) (mem_Iff_rec ls hl ρ)
    · exact mem_nq (by decide) (by decide) (mem_Nonempty ls ρ)
    · exact mem_nq (by decide) (by decide) (mem_Nonempty_intro ls hl ρ)
    · exact mem_nq (by decide) (by decide) (mem_Nonempty_rec ls hl ρ)
    · exact mem_nq (by decide) (by decide) (mem_propext ls hl ρ)
    · exact mem_nq (by decide) (by decide) (mem_choice ls hl ρ)
    · exact mem_Quot438 ls ρ
    · exact mem_Quot_mk438 ls hl ρ
    · exact mem_Quot_lift438 ls hl ρ
    · exact mem_Quot_ind438 ls hl ρ
    · exact mem_Quot_sound438 ls hl ρ
  · intro df h ls hl ρ
    simp only [coreEnv438, coreDefeqs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact iota_nq (by decide) (by decide) (by decide) (iota_Eq ls hl ρ)
    · exact iota_nq (by decide) (by decide) (by decide) (iota_Iff ls hl ρ)
    · exact iota_nq (by decide) (by decide) (by decide) (iota_Nonempty ls hl ρ)
    · exact iota_Quot438 ls hl ρ

theorem core438_constsIn {e : VExpr} (h : ∀ c ∈ cnames e, c ∈ coreConsts438.map Prod.fst) :
    ConstsIn (Dom coreEnv438) e :=
  constsIn_of_cnames fun c hc => lookupC_ne_none (h c hc)

theorem coreEnv438_good : Good coreEnv438 := by
  refine ⟨⟨fun {n ci} h => ?_, fun {df} h => ?_⟩, ⟨fun {n ci} h => ?_, fun {df} h => ?_⟩⟩
  · refine ⟨.zero, ?_, trivial⟩
    have := lookupC_mem h
    simp only [coreConsts438, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [VConstVal.toVConstant, Eq_c, Eq_ty, Eq_refl_c, Eq_refl_ty, Eq_rec_c, Eq_rec_ty, Iff_c,
      Iff_ty, Iff_intro_c, Iff_intro_ty, Iff_rec_c, Iff_rec_ty, Nonempty_c, Nonempty_ty,
      Nonempty_intro_c, Nonempty_intro_ty, Nonempty_rec_c, Nonempty_rec_ty, propext_c, propext_ty,
      Classical_choice_c, Classical_choice_ty, Quot_sound_c438, Quot_sound_tel, Quot_sound_res438,
      quotConst438, quotLvl, quotMk_ty, quotLift_ty, quotInd_ty, quotTel, quotMkTel, quotLiftTel,
      quotIndTel, relTy, cTy, forallTel, VExpr.ClosedN]
  · simp only [coreEnv438, coreDefeqs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · simp [Eq_rec_iota0, VExpr.ClosedN]
    · simp [Iff_rec_iota0, VExpr.ClosedN]
    · simp [Nonempty_rec_iota0, VExpr.ClosedN]
    · rw [defeq_eq]; simp [relTy, cTy, VExpr.ClosedN]
  · refine ⟨.zero, ?_, trivial⟩
    have := lookupC_mem h
    simp only [coreConsts438, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact core438_constsIn (by decide)
  · simp only [coreEnv438, coreDefeqs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
    exact ⟨⟨core438_constsIn (by decide), core438_constsIn (by decide)⟩, core438_constsIn (by decide),
      core438_constsIn (by decide)⟩

/-! ## Sub-bases -/

theorem coreEnvOf438_le (S : List CoreGroup) : coreEnvOf438 S ≤ coreEnv438 := by
  refine ⟨fun h => lookupC_filter coreConsts438_nodup h, fun {df} h => ?_⟩
  obtain ⟨g, -, h⟩ := h
  show df ∈ coreDefeqs
  simp only [coreDefeqsG, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  simp only [coreDefeqs, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

def depOK438 (g : CoreGroup) (c : Name) : Bool :=
  c ∈ coreConsts438.map Prod.fst && match groupOf c with
    | some h => h == g || g.deps.contains h
    | none => false

theorem coreConsts438_deps : coreConsts438.all (fun p => match groupOf p.1 with
    | some g => (cnames p.2.type).all (depOK438 g)
    | none => false) = true := by decide +kernel

theorem coreDefeqsG_deps438 : coreDefeqsG.all (fun p =>
    (cnames p.1.lhs ++ cnames p.1.rhs ++ cnames p.1.type).all (depOK438 p.2)) = true := by
  decide +kernel

theorem depOK438_dom {S : List CoreGroup} (hS : Closed S) {g : CoreGroup} (hgS : g ∈ S) {c : Name}
    (h : depOK438 g c = true) : Dom (coreEnvOf438 S) c := by
  unfold depOK438 at h
  obtain ⟨hc, h⟩ := Bool.and_eq_true_iff.mp h
  have hc := List.contains_iff_mem.mp hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  unfold Dom coreEnvOf438
  refine lookupC_ne_none (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩)
  unfold inGroups
  rcases hg : groupOf p.1 with _ | g'
  · rw [hg] at h; cases h
  · rw [hg] at h; simp only [hg]
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with rfl | h
    · exact List.contains_iff_mem.mpr hgS
    · exact List.contains_iff_mem.mpr (hS _ hgS _ h)

theorem coreEnvOf438_good (S : List CoreGroup) (hS : Closed S) : Good (coreEnvOf438 S) := by
  have hle := coreEnvOf438_le S
  refine ⟨coreEnv438_good.1.mono hle id, ⟨fun {n ci} h => ⟨.zero, ?_, trivial⟩, fun {df} h => ?_⟩⟩
  · obtain ⟨hm, hgS⟩ := List.mem_filter.mp (lookupC_mem h)
    have hall := List.all_eq_true.mp coreConsts438_deps _ hm
    unfold inGroups at hgS
    split at hgS
    · rename_i g e
      simp only [e] at hall
      exact constsIn_of_cnames fun c hc =>
        depOK438_dom hS (List.contains_iff_mem.mp hgS) (List.all_eq_true.mp hall c hc)
    · cases hgS
  · obtain ⟨g, hg, hm⟩ := h
    have hall := List.all_eq_true.mp (List.all_eq_true.mp coreDefeqsG_deps438 _ hm)
    have P : ∀ e, (∀ c ∈ cnames e, depOK438 g c = true) → ConstsIn (Dom (coreEnvOf438 S)) e :=
      fun e he => constsIn_of_cnames fun c hc => depOK438_dom hS hg (he c hc)
    exact ⟨⟨P _ fun c hc => hall c (by simp [hc]), P _ fun c hc => hall c (by simp [hc])⟩,
      P _ fun c hc => hall c (by simp [hc]), P _ fun c hc => hall c (by simp [hc])⟩

theorem dom438_iff {c : Name} : Dom coreEnv438 c ↔ Dom coreEnv c := by
  have hk : coreConsts438.map Prod.fst = coreConsts.map Prod.fst := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp h
    exact lookupC_ne_none (hk ▸ List.mem_map_of_mem (f := Prod.fst) (lookupC_mem hci))
  · obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp h
    exact lookupC_ne_none (hk.symm ▸ List.mem_map_of_mem (f := Prod.fst) (lookupC_mem hci))

theorem litInv_coreEnvOf438 (S : List CoreGroup) : LitInv (coreM438 (V := V)) (coreEnvOf438 S) :=
  fun s => ⟨fun hs => absurd (dom438_iff.mp (Dom.mono (coreEnvOf438_le S) hs)) (Core.not_dom_litName s),
    fun hs => absurd (dom438_iff.mp (Dom.mono (coreEnvOf438_le S) hs)) (Core.not_dom_litNameQ s)⟩

theorem litInv_coreM438 : LitInv (coreM438 (V := V)) coreEnv438 :=
  coreEnvOf438_all ▸ litInv_coreEnvOf438 CoreGroup.all

/-! ## The base of a profile -/

noncomputable def coreMK (p : Spec.KProfile) : CInterp V := bif p.quotMax1 then coreM438 else coreM

theorem coreMK_k436 : coreMK (V := V) .k436 = coreM := rfl

theorem coreMK_model (p : Spec.KProfile) : IsModel (coreMK (V := V) p) (coreEnvK p) := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩
  · exact coreM_model
  · exact coreM438_model

theorem coreEnvK_good (p : Spec.KProfile) : Good (coreEnvK p) := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩
  · exact coreEnv_good
  · exact coreEnv438_good

theorem coreEnvOfK_le (p : Spec.KProfile) (S : List CoreGroup) : coreEnvOfK p S ≤ coreEnvK p := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩
  · exact coreEnvOf_le S
  · exact coreEnvOf438_le S

theorem coreEnvOfK_good (p : Spec.KProfile) (S : List CoreGroup) (hS : Closed S) : Good (coreEnvOfK p S) := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩
  · exact coreEnvOf_good S hS
  · exact coreEnvOf438_good S hS

theorem litInv_coreEnvOfK (p : Spec.KProfile) (S : List CoreGroup) :
    LitInv (coreMK (V := V) p) (coreEnvOfK p S) := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩
  · exact Nested.Core.litInv_coreEnvOf S
  · exact litInv_coreEnvOf438 S

theorem litInv_coreMK (p : Spec.KProfile) : LitInv (coreMK (V := V) p) (coreEnvK p) := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩
  · exact Nested.Core.litInv_coreM
  · exact litInv_coreM438

end Soulgem.Core

namespace Soulgem.Nested
open ConLeche ConLeche.SetTheory Lean4Lean Soulgem Spec

universe u

theorem Admits.model_coreK {V : Type u} [SetTheory V] (p : KProfile) {env : VEnv} {rec : List RBlock}
    (H : Admits kp (Core.coreEnvK p) env rec) :
    ∃ (M' : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
      IsModel M' env ∧ Good env ∧ RecInv kp M' env rec MJf envJf envJ₁f ∧ LitInv M' env ∧
        Core.coreEnvK p ≤ env ∧ ∀ c, Dom (Core.coreEnvK p) c → M' c = Core.coreMK p c :=
  Admits.model (Core.coreMK_model p) (Core.coreEnvK_good p) (Core.litInv_coreMK p) H

theorem Core.consistency_subK (V : Type u) [SetTheory V] (p : KProfile) (S : List Core.CoreGroup)
    (hS : Core.Closed S) {env : VEnv} {rec : List RBlock} (H : Admits kp (Core.coreEnvOfK p S) env rec) (U : Nat) :
    ¬ ∃ e, env.HasType U [] e VExpr.false :=
  consistency_admits (isModel_anti (Core.coreEnvOfK_le p S) (Core.coreMK_model (V := V) p))
    (Core.coreEnvOfK_good p S hS) (Core.litInv_coreEnvOfK p S) H U

theorem Core.consistency_nestedK (V : Type u) [SetTheory V] (p : KProfile) {env : VEnv} {rec : List RBlock}
    (H : Admits kp (Core.coreEnvK p) env rec) (U : Nat) : ¬ ∃ e, env.HasType U [] e VExpr.false :=
  consistency_admits (Core.coreMK_model (V := V) p) (Core.coreEnvK_good p) (Core.litInv_coreMK p) H U

end Soulgem.Nested
