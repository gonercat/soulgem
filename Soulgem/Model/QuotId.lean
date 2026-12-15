import Soulgem.CoreModel
import Soulgem.Model.BlockMinor

/-!
# The identity quotient

`Admits.quot` adds Lean4Lean's `addQuot` over an environment's own `Eq` (`VEnv.QuotReady`). Its model extends any
model `M` of that environment by the identity quotient: `Quot α r := α`, `Quot.mk r a := a`,
`Quot.lift f h q := f q`, and `Quot.ind` as the proof point. Neither membership nor `quotDefEq` reads what `M` gives
`Eq`, so the extension needs no fact about the log's `Eq`.

Soundness: the identity quotient does not model `Quot.sound`. It is sound for Spec because
Spec has no axiom step: an environment holds `Quot.sound` only from a base that holds the quotient too, and then
`addQuot` fails on the taken names. A step that admits an axiom over a quotient `Admits.quot` added needs the
canonical quotient (`Core.coreM`'s) instead.
-/

namespace Soulgem.QuotId
open ConLeche ConLeche.SetTheory Lean4Lean Soulgem Soulgem.Core

universe u
variable {V : Type u} [SetTheory V]

/-! ## `addQuot` -/

/-- The four names `addQuot` adds. -/
def quotNames : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

/-- What `addQuot` does: the four names were absent, and it adds them with Lean4Lean's types and `quotDefEq`. -/
theorem addQuot_spec {env env' : VEnv} (h : env.addQuot = some env') :
    (∀ c ∈ quotNames, env.constants c = none) ∧
    (∀ n, env'.constants n =
      if n = `Quot.ind then some quotIndConst else if n = `Quot.lift then some quotLiftConst
      else if n = `Quot.mk then some quotMkConst else if n = `Quot then some quotConst
      else env.constants n) ∧
    (∀ df, env'.defeqs df ↔ df = quotDefEq ∨ env.defeqs df) := by
  simp only [VEnv.addQuot, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, h5⟩ := h
  cases h5
  unfold VEnv.addConst at h1 h2 h3 h4
  split at h1; · cases h1
  rename_i f1; cases h1
  split at h2; · cases h2
  rename_i f2; cases h2
  split at h3; · cases h3
  rename_i f3; cases h3
  split at h4; · cases h4
  rename_i f4; cases h4
  simp only [ite_eq_right (by decide : (`Quot : Name) ≠ `Quot.mk), ite_eq_right (by decide : (`Quot : Name) ≠ `Quot.lift),
    ite_eq_right (by decide : (`Quot.mk : Name) ≠ `Quot.lift), ite_eq_right (by decide : (`Quot : Name) ≠ `Quot.ind),
    ite_eq_right (by decide : (`Quot.mk : Name) ≠ `Quot.ind), ite_eq_right (by decide : (`Quot.lift : Name) ≠ `Quot.ind)]
    at f2 f3 f4
  refine ⟨?_, fun n => ?_, fun df => ?_⟩
  · simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl) <;> assumption
  · simp only [VEnv.addDefEq]
    by_cases e4 : n = `Quot.ind
    · subst e4; simp
    by_cases e3 : n = `Quot.lift
    · subst e3; simp
    by_cases e2 : n = `Quot.mk
    · subst e2; simp
    by_cases e1 : n = `Quot
    · subst e1; simp
    simp [e1, e2, e3, e4, Ne.symm e1, Ne.symm e2, Ne.symm e3, Ne.symm e4]
  · simp [VEnv.addDefEq]

theorem addQuot_le {env env' : VEnv} (h : env.addQuot = some env') : env ≤ env' := by
  obtain ⟨hf, hc, hd⟩ := addQuot_spec h
  refine ⟨fun {n a} hn => ?_, fun hdf => (hd _).mpr (.inr hdf)⟩
  have hn' : n ∉ quotNames := fun hm => by rw [hf n hm] at hn; cases hn
  simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
  rw [hc, ite_eq_right hn'.2.2.2, ite_eq_right hn'.2.2.1, ite_eq_right hn'.2.1, ite_eq_right hn'.1, hn]

/-- The names `addQuot` adds are the quotient's four, none of them a reserved literal name. -/
theorem addQuot_new {env env' : VEnv} (h : env.addQuot = some env') :
    ∀ c, Dom env' c → ¬ Dom env c → c ∈ quotNames := by
  obtain ⟨-, hc, -⟩ := addQuot_spec h
  intro c h1 h2
  refine Classical.byContradiction fun hm => ?_
  simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
  apply h2; unfold Dom at h1 ⊢
  rwa [hc, ite_eq_right hm.2.2.2, ite_eq_right hm.2.2.1, ite_eq_right hm.2.1, ite_eq_right hm.1] at h1

/-! ## The interpretation -/

/-- `Quot` and `Quot.mk` over `M`. Their telescopes name no constant, so `M` there is a formality. -/
noncomputable def qStage (M : CInterp V) : CInterp V := fun c ls =>
  if c = `Quot then lamTel M0 ls quotTel (fun ρ => ρ.getD 1 pt) []
  else if c = `Quot.mk then lamTel M0 ls quotMkTel (fun ρ => ρ.getD 0 pt) []
  else M c ls

/-- The identity quotient over `M`. `Quot.lift`'s telescope names `Quot` and the environment's `Eq`. -/
noncomputable def qModel (M : CInterp V) : CInterp V := fun c ls =>
  if c = `Quot.lift then lamTel (qStage M) ls quotLiftTel (fun ρ => app (ρ.getD 2 pt) (ρ.getD 0 pt)) []
  else if c = `Quot.ind then pt
  else qStage M c ls

variable {M : CInterp V}

theorem qModel_other {c : Name} (h : c ∉ quotNames) : qModel M c = M c := by
  simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  funext ls
  simp only [qModel, qStage, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2.1, ite_eq_right h.2.2.2]

theorem qModel_stage {c : Name} (h1 : c ≠ `Quot.lift) (h2 : c ≠ `Quot.ind) : qModel M c = qStage M c := by
  funext ls; simp only [qModel, ite_eq_right h1, ite_eq_right h2]

theorem qModel_quot (ls : List Nat) :
    qModel M `Quot ls = lamTel (qModel M) ls quotTel (fun ρ => ρ.getD 1 pt) [] := by
  simp only [qModel, qStage, ite_eq_right (by decide : (`Quot : Name) ≠ `Quot.lift),
    ite_eq_right (by decide : (`Quot : Name) ≠ `Quot.ind), ite_eq_left rfl]
  exact lamTel_congrM fun A hA => by simp [quotTel, relTy, ConstsIn] at hA ⊢; rcases hA with rfl | rfl <;> trivial

theorem qModel_mk (ls : List Nat) :
    qModel M `Quot.mk ls = lamTel (qModel M) ls quotMkTel (fun ρ => ρ.getD 0 pt) [] := by
  simp only [qModel, qStage, ite_eq_right (by decide : (`Quot.mk : Name) ≠ `Quot.lift),
    ite_eq_right (by decide : (`Quot.mk : Name) ≠ `Quot.ind), ite_eq_right (by decide : (`Quot.mk : Name) ≠ `Quot),
    ite_eq_left rfl]
  exact lamTel_congrM fun A hA => by
    simp [quotMkTel, relTy, ConstsIn] at hA ⊢; rcases hA with rfl | rfl | rfl <;> trivial

theorem qModel_lift (ls : List Nat) :
    qModel M `Quot.lift ls =
      lamTel (qModel M) ls quotLiftTel (fun ρ => app (ρ.getD 2 pt) (ρ.getD 0 pt)) [] := by
  simp only [qModel, ite_eq_left rfl]
  refine lamTel_congrM fun A hA => ?_
  simp only [quotLiftTel, relTy, cTy, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ConstsIn, qModel_stage (M := M) (c := `Eq) (by decide) (by decide),
      qModel_stage (M := M) (c := `Quot) (by decide) (by decide)]

theorem qModel_ind (ls : List Nat) : qModel M `Quot.ind ls = pt := by
  unfold qModel; rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem app_quot {u : Nat} {α r : V} (hα : α ∈ˢ univ u) (hr : r ∈ˢ relSet α) :
    app (app (qModel M `Quot [u]) α) r = α := by
  rw [qModel_quot]
  have := apps_lamTel (M := qModel M) (ls := [u]) (body := fun ρ => ρ.getD 1 pt) (As := quotTel)
    (ρ := []) (xs := [α, r]) (.cons (by simpa [interp, VLevel.eval] using hα)
      (.cons (by rw [interp_relTy]; exact hr) .nil))
  simpa using this

theorem app_mk {u : Nat} {α r a : V} (hα : α ∈ˢ univ u) (hr : r ∈ˢ relSet α) (ha : a ∈ˢ α) :
    app (app (app (qModel M `Quot.mk [u]) α) r) a = a := by
  rw [qModel_mk]
  have := apps_lamTel (M := qModel M) (ls := [u]) (body := fun ρ => ρ.getD 0 pt) (As := quotMkTel)
    (ρ := []) (xs := [α, r, a]) (.cons (by simpa [interp, VLevel.eval] using hα)
      (.cons (by rw [interp_relTy]; exact hr) (.cons (by simpa [interp] using ha) .nil)))
  simpa using this

/-! ## The four constants inhabit their types -/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem mem_quot (ls : List Nat) (ρ : List V) :
    qModel M `Quot ls ∈ˢ interp (qModel M) ls quotConst.type ρ := by
  rw [interp_closed (qModel M) ls (by simp [quot_ty, quotTel, relTy, forallTel, VExpr.ClosedN]) ρ,
    quot_ty, qModel_quot]
  refine lamTel_mem fun xs hxs => ?_
  obtain ⟨α, _, rfl, hα, r, _, rfl, -, rfl⟩ := by
    simpa only [quotTel, Ext_cons_iff, Ext_nil_iff] using hxs
  simpa [interp, VLevel.eval] using hα

theorem mem_mk (ls : List Nat) (hl : ls.length = 1) (ρ : List V) :
    qModel M `Quot.mk ls ∈ˢ interp (qModel M) ls quotMkConst.type ρ := by
  obtain ⟨u, rfl⟩ := ls1 hl
  rw [interp_closed (qModel M) _ (by simp [quotMk_ty, quotMkTel, relTy, forallTel, VExpr.ClosedN]) ρ,
    quotMk_ty, qModel_mk]
  refine lamTel_mem fun xs hxs => ?_
  obtain ⟨α, _, rfl, hα, r, _, rfl, hr, a, _, rfl, ha, rfl⟩ := by
    simpa only [quotMkTel, Ext_cons_iff, Ext_nil_iff] using hxs
  rw [interp_relTy] at hr
  vsimp at hα ha
  vsimp
  rw [app_quot hα hr]; exact ha

theorem mem_lift (ls : List Nat) (hl : ls.length = 2) (ρ : List V) :
    qModel M `Quot.lift ls ∈ˢ interp (qModel M) ls quotLiftConst.type ρ := by
  obtain ⟨u, v, rfl⟩ := ls2 hl
  rw [interp_closed (qModel M) _ (by simp [quotLift_ty, quotLiftTel, relTy, cTy, forallTel,
    VExpr.ClosedN]) ρ, quotLift_ty, qModel_lift]
  refine lamTel_mem fun xs hxs => ?_
  obtain ⟨α, _, rfl, hα, r, _, rfl, hr, β, _, rfl, hβ, f, _, rfl, hf, c, _, rfl, -,
    q, _, rfl, hq, rfl⟩ := by simpa only [quotLiftTel, Ext_cons_iff, Ext_nil_iff] using hxs
  rw [interp_relTy] at hr
  vsimp at hα hβ hf hq
  rw [app_quot hα hr] at hq
  vsimp
  exact app_mem_cpi hf hq

theorem mem_ind (ls : List Nat) (hl : ls.length = 1) (ρ : List V) :
    qModel M `Quot.ind ls ∈ˢ interp (qModel M) ls quotIndConst.type ρ := by
  obtain ⟨u, rfl⟩ := ls1 hl
  rw [interp_closed (qModel M) _ (by simp [quotInd_ty, quotIndTel, relTy, forallTel,
    VExpr.ClosedN]) ρ, quotInd_ty, qModel_ind,
    ← lamTel_pt (M := qModel M) (ls := [u]) (As := quotIndTel) (ρ := [])]
  refine lamTel_mem fun xs hxs => ?_
  obtain ⟨α, _, rfl, hα, r, _, rfl, hr, mot, _, rfl, hmot, h, _, rfl, hh, q, _, rfl, hq, rfl⟩ := by
    simpa only [quotIndTel, Ext_cons_iff, Ext_nil_iff] using hxs
  rw [interp_relTy] at hr
  vsimp at hα hmot hh hq
  rw [app_quot hα hr] at hq hmot
  vsimp
  have h1 := app_mem_cpi hh hq
  rw [app_mk hα hr hq] at h1
  exact pt_mem_of_mem_prop (app_mem_cpi hmot hq) h1

/-- `quotDefEq` holds: `Quot.lift f h (Quot.mk r a)` and `f a` are both `app f a`. -/
theorem iota_quot (ls : List Nat) (hl : ls.length = 2) (ρ : List V) :
    interp (qModel M) ls quotDefEq.lhs ρ = interp (qModel M) ls quotDefEq.rhs ρ ∧
    interp (qModel M) ls quotDefEq.lhs ρ ∈ˢ interp (qModel M) ls quotDefEq.type ρ := by
  obtain ⟨u, v, rfl⟩ := ls2 hl
  refine iota_of quotDefEq_eq (by rw [defeq_eq]; simp [relTy, cTy, VExpr.ClosedN])
    (fun xs hxs => ?_) ρ
  obtain ⟨α, _, rfl, hα, r, _, rfl, hr, β, _, rfl, hβ, f, _, rfl, hf, c, _, rfl, hc,
    a, _, rfl, ha, rfl⟩ := by simpa only [quotIotaTel, Ext_cons_iff, Ext_nil_iff] using hxs
  have hα1 := hα; have hf1 := hf; have ha1 := ha
  rw [interp_relTy] at hr
  vsimp at hα1 hf1 ha1
  have hExt : Ext (qModel M) [u, v] quotLiftTel [] [α, r, β, f, c, a] := by
    simp only [quotLiftTel, Ext_cons_iff, Ext_nil_iff]
    refine ⟨_, _, rfl, hα, _, _, rfl, by rw [interp_relTy]; exact hr, _, _, rfl, hβ, _, _, rfl, hf,
      _, _, rfl, hc, _, _, rfl, ?_, rfl⟩
    vsimp; rw [app_quot hα1 hr]; exact ha1
  have hap := apps_lamTel (body := fun ρ => app (ρ.getD 2 pt) (ρ.getD 0 pt)) hExt
  simp only [List.foldl, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_nil, List.getD_cons_zero, List.getD_cons_succ] at hap
  vsimp [quotIotaL]
  rw [app_mk hα1 hr ha1, qModel_lift]
  rw [hap]
  exact ⟨rfl, app_mem_cpi hf1 ha1⟩

/-! ## The step -/

theorem quotReady_dom {env : VEnv} (hq : env.QuotReady) : Dom env `Eq := by
  unfold Dom; rw [hq]; nofun

/-- Q-1 without `LitInv` and the records (`Admits.model`'s `quot` case adds those): the identity quotient models
`addQuot` over any good modelled environment whose `Eq` is Lean4Lean's. -/
theorem addQuot_model {M : CInterp V} {env env' : VEnv} (hM : IsModel M env) (hG : Good env)
    (hq : env.QuotReady) (h : env.addQuot = some env') :
    IsModel (qModel M) env' ∧ Good env' ∧ env ≤ env' ∧ ∀ c, Dom env c → qModel M c = M c := by
  obtain ⟨hf, hc, hd⟩ := addQuot_spec h
  have hle := addQuot_le h
  have hag : ∀ c, Dom env c → qModel M c = M c := fun c hc' =>
    qModel_other fun hm => hc' (hf c hm)
  have hD : ∀ c, c ∈ quotNames ∨ Dom env c → Dom env' c := fun c => by
    rintro (hm | hc')
    · simp only [quotNames, List.mem_cons, List.not_mem_nil, or_false] at hm
      unfold Dom; rw [hc]
      rcases hm with rfl | rfl | rfl | rfl <;> simp
    · exact Dom.mono hle hc'
  have hEq := quotReady_dom hq
  -- The constants the new types and `quotDefEq` name: `Eq` and the quotient's own.
  have hcn : ∀ e : VExpr, (∀ c ∈ Core.cnames e, c ∈ `Eq :: quotNames) → ConstsIn (Dom env') e :=
    fun e he => Core.constsIn_of_cnames fun c hc' => by
      rcases List.mem_cons.mp (he c hc') with rfl | hm
      · exact hD _ (.inr hEq)
      · exact hD _ (.inl hm)
  have hM' : IsModel (qModel M) env := hM.congr hG hag
  refine ⟨⟨fun {c ci} hci ls hl ρ => ?_, fun {df} hdf ls hl ρ => ?_⟩, ⟨⟨fun {c ci} hci => ?_,
    fun {df} hdf => ?_⟩, ⟨fun {c ci} hci => ?_, fun {df} hdf => ?_⟩⟩, hle, hag⟩
  · rw [hc] at hci
    split at hci; · cases hci; subst_vars; exact mem_ind ls hl ρ
    split at hci; · cases hci; subst_vars; exact mem_lift ls hl ρ
    split at hci; · cases hci; subst_vars; exact mem_mk ls hl ρ
    split at hci; · cases hci; subst_vars; exact mem_quot ls ρ
    exact hM'.const hci ls hl ρ
  · rcases (hd df).mp hdf with rfl | hdf
    · exact iota_quot ls hl ρ
    · exact hM'.defeq hdf ls hl ρ
  · refine ⟨.zero, ?_, trivial⟩
    rw [hc] at hci
    split at hci; · cases hci; simp [quotInd_ty, quotIndTel, relTy, forallTel, VExpr.ClosedN]
    split at hci; · cases hci; simp [quotLift_ty, quotLiftTel, relTy, cTy, forallTel, VExpr.ClosedN]
    split at hci; · cases hci; simp [quotMk_ty, quotMkTel, relTy, forallTel, VExpr.ClosedN]
    split at hci; · cases hci; simp [quot_ty, quotTel, relTy, forallTel, VExpr.ClosedN]
    exact (hG.1.1 hci).choose_spec.1
  · rcases (hd df).mp hdf with rfl | hdf
    · rw [defeq_eq]; simp [relTy, cTy, VExpr.ClosedN]
    · exact hG.1.2 hdf
  · refine ⟨.zero, ?_, trivial⟩
    rw [hc] at hci
    split at hci; · cases hci; exact hcn _ (by decide)
    split at hci; · cases hci; exact hcn _ (by decide)
    split at hci; · cases hci; exact hcn _ (by decide)
    split at hci; · cases hci; exact hcn _ (by decide)
    exact ((hG.2.1 hci).choose_spec.1).mono fun c => hD c ∘ .inr
  · rcases (hd df).mp hdf with rfl | hdf
    · exact ⟨⟨hcn _ (by decide), hcn _ (by decide)⟩, hcn _ (by decide), hcn _ (by decide)⟩
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hG.2.2 hdf
      exact ⟨⟨h1.mono fun c => hD c ∘ .inr, h2.mono fun c => hD c ∘ .inr⟩,
        h3.mono fun c => hD c ∘ .inr, h4.mono fun c => hD c ∘ .inr⟩

end Soulgem.QuotId
