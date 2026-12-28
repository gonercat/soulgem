module

public import Soulgem.Rules.Prj

/-! The projections of a structure can be added to the signature. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

theorem val_pushes {E₀ : Sig} {n : Nat} {S : Sys E₀ n} {K : Itp} {L : Literal → D} {v : Nat → Nat} {T : TyD} {A : Term} {i : Nat} {ρ : Nat → D} {σ : Nat → Term} {x : D} {s : Term} :
    val S K L v (A.subst (T.sub i)) (push x ρ) (push s σ) = val S K L v A (pushes ρ (flds' x i)) (pushes σ (prjs T.name s i)) := by
  rw [val_subst]
  congr 1 <;> funext k
  · rw [pushes_get, flds', List.length_map, List.length_range, ← List.map_reverse, List.getElem?_map]
    by_cases h : k < i
    · rw [List.getElem?_reverse (by simpa using h), List.length_range, List.getElem?_range (by omega)]
      simp only [TyD.sub, h, ite_true]; rfl
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp only [TyD.sub, h, ite_false]; rfl
  · rw [pushes_get, prjs, List.length_map, List.length_range, ← List.map_reverse, List.getElem?_map]
    by_cases h : k < i
    · rw [List.getElem?_reverse (by simpa using h), List.length_range, List.getElem?_range (by omega)]
      simp only [TyD.sub, h, ite_true]; rfl
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp only [TyD.sub, h, ite_false]; rfl

section
variable {E₀ E E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat}
variable {T : TyD} (hT : TyS E E₁ S T) {Fs : Tele} (hF : T.fields = some Fs) {K : Itp} (hI : IOK E S K (litV S K v) v) (hV : TyVal S v K T)
include hT hF hI hV

theorem TyS.projC {i : Nat} {A : Term} (hA : Fs[i]? = some A) (hi : IOK (T.stage E i) S K (litV S K v) v) : ProjC E S v K (T.projAt i A) := by
  intro ls as x s ρ σ hlen hsc ⟨k, hk, hft⟩ _ hc hs hx hR
  have hp := List.mem_of_getElem? (projs_get hF hA)
  obtain rfl := (hT.ty.hp _ hp k).1 hk
  have hl : LvOK E n T.const ls := ⟨hlen, hsc, hft.down hT.ty.le⟩
  obtain ⟨l, hls, hlw, hb, _, h0⟩ := hT.over_arg hl hF hft (v := v) hA
  have hE := (hT.ty.stage_ok hT.sig hF i).closed
  have hS : Closed (T.stage E i) S := hT.cl.mono (hT.stage_le hF i)
  have hcl := hT.sig₁.closed.proj _ (hT.projs _ hp) ls
  have hty : (T.projAt i A).type.instL ls = lams (Tele.instL T.params ls ++ [T.over ls]) ((A.instL ls).subst (T.sub i)) := by
    simp only [TyD.projAt, lams_instL, List.map_append, List.map_cons, List.map_nil, over_instL hlen, sub_instL]
  have hD : IsTel (T.stage E i) n [] (Tele.instL T.params ls ++ [T.over ls]) :=
    IsTel.append.2 ⟨(hT.ptele hl hl .rfl hF).1.tel.mono Sig.le_addProjs, ⟨_, by simpa using (hT.over_eq hl hl .rfl hF).mono Sig.le_addProjs⟩, trivial⟩
  have hsr {Γ : Ctx} : J (T.stage E i) n Γ (.sort l) (.sort l) (.sort l.succ) := .sort hls hls .rfl hlw
  have hb' : J (T.stage E i) n ((Tele.instL T.params ls ++ [T.over ls]).reverse ++ []) ((A.instL ls).subst (T.sub i)) ((A.instL ls).subst (T.sub i)) (.sort l) := by simpa using hb
  have hlam := lams_ty hD ⟨_, hsr⟩ hb'
  have hf := Body.val hS hi hE hb'
  have hg := hS.sub (Δ := []) hlam (σ := .var) (σ' := .var) ⟨nofun, nofun, nofun⟩
  have hv := (sound hS hi hE hlam (ρ := fun _ => bot) (σ := .var) (σ' := .var) .nil).ret
  rw [val_lams] at hv
  rw [val_closed hcl (ρ' := fun _ => bot) (σ' := .var), hty, val_lams, ← hv]
  have hc' : ∀ a ∈ as ++ [(x, s)], Coh a.1 := fun a ha => (List.mem_append.1 ha).elim (hc a) fun h => by cases List.mem_singleton.1 h; exact hx
  by_cases hG : as.length = T.tele.length ∧ Good S (Tele.instL T.tele ls) .var as
  · have h1 := hT.app_code hl hI hV hc hG.1 hG.2
    rw [hT.tele_eq hF] at hG h1
    have hn : as.length = (Tele.instL T.params ls).length := by simpa using hG.1
    generalize he : ret S K (litV S K v) v (Tele.instL T.params ls) (fun _ => bot) .var as = e at h1
    dsimp only at h1
    have e2 : e.2 = pushes .var (as.map (·.2)) := by rw [← he]; exact ret_snd hn
    obtain ⟨xs, hxs, e1⟩ := ret_fst (S := S) (I := K) (L := litV S K v) (v := v) (Δ := Tele.instL T.params ls) (ρ := fun _ => bot) (σ := .var) hn
    rw [he] at e1
    have hus : (vars T.params.length 0).map (·.subst e.2) = as.map (·.2) := by
      rw [e2, show T.params.length = (as.map (·.2)).length by simpa using hG.1.symm, vars_pushes]
    have hov : (T.over ls).subst e.2 = apps (.const T.name ls) (as.map (·.2)) := by rw [← hus]; exact subst_apps
    have h2 := h1.2
    have h3 : val S K (litV S K v) v (T.over ls) e.1 e.2 = T.code S v K ls e.1 e.2 := by
      have := hT.over_val hl hF hI hV (xs := xs) (us := as.map (·.2)) (by simpa using hxs) (by simpa using hG.1) (by rw [← e1, ← e2]; exact h1.1)
      rwa [← e1, ← e2] at this
    have hs' : S.Eq s s ((T.over ls).subst e.2) := hov ▸ hs
    have hR' : R S.ops (T.code S v K ls e.1 e.2) x (S.cls ((T.over ls).subst e.2) s) = x := by rw [hov, ← h2]; exact hR
    have hgood : Good S (Tele.instL T.params ls ++ [T.over ls]) .var (as ++ [(x, s)]) := (good_append hn).2 ⟨hG.2, by rw [← e2]; exact hs', trivial⟩
    have h4 := (appD_R hS hi hE hD hsr hf (EnvOK.nil (ρ := fun _ => bot) (σ := .var)) hg (by simp [hG.1]) hc').2 hgood
    have h5 : ret S K (litV S K v) v (Tele.instL T.params ls ++ [T.over ls]) (fun _ => bot) .var (as ++ [(x, s)]) = (push x e.1, push s e.2) := by
      rw [ret_append hn, he]; simp only [ret]; rw [h3, hR']
    rw [h5] at h4
    have h6 := sound hS hi hE hb' h4.1
    have h7 := h6.ret
    simp only [val, R_srtC] at h7
    have h8 : appD S (R S.ops (val S K (litV S K v) v (pis (Tele.instL T.params ls ++ [T.over ls]) (.sort l)) (fun _ => bot) .var)
        (Lams S K (litV S K v) v (Tele.instL T.params ls ++ [T.over ls]) (val S K (litV S K v) v ((A.instL ls).subst (T.sub i))) (fun _ => bot) .var)
        (S.cls ((pis (Tele.instL T.params ls ++ [T.over ls]) (.sort l)).subst .var) ((lams (Tele.instL T.params ls ++ [T.over ls]) ((A.instL ls).subst (T.sub i))).subst .var))) (as ++ [(x, s)]) =
        val S K (litV S K v) v ((A.instL ls).subst (T.sub i)) (push x e.1) (push s e.2) := by
      refine h4.2.2.trans ?_
      simp only [val, R_srtC]; exact h7
    refine (congrArg (R S.ops · _ _) h8).trans ?_
    by_cases hz : (T.level.inst ls).eval v = 0
    · have h9 : x = bot := by
        rw [← hR']; unfold TyD.code TyD.kind; rw [ite_eq_left hz]; exact R_propC
      rw [h0 hz] at h7
      rw [R_prop (lev_ok h7), h9]; rfl
    · rw [val_pushes]
      have h9 := (hT.prj_lab hl hF hft h1.1.1 hs' hA).2
      rw [hus] at h9
      show R S.ops _ (fldC i x) (S.cls (Projection.at (T.projAt i A) ls (as.map (·.2)) s) (.proj T.name i s)) = fldC i x
      rw [h9]
      exact hT.fld_ty_ret hl hF hft hI h1.1 hz hx hs' hR' hA
  · have h1 := hT.app_bad hl hI hV hc hG x (S.cls (apps (.const T.name ls) (as.map (·.2))) s)
    have h2 : x = bot := hR.symm.trans h1
    subst h2
    rw [hT.tele_eq hF] at hG
    refine Eq.trans ?_ (show bot = fldC i bot from rfl)
    by_cases hn : as.length = T.params.length
    · have h3 := (appD_R hS hi hE hD hsr hf (EnvOK.nil (ρ := fun _ => bot) (σ := .var)) hg (by simp [hn]) hc').1 fun h => hG ⟨hn, ((good_append (by simpa using hn)).1 h).1⟩
      exact (congrArg (R S.ops · _ _) h3).trans R_bot
    · exact R_noTy fun t ht => by obtain ⟨_, _, _, rfl⟩ := appD_fn hS hi hE hD hls hlw hf hg hc' (by simpa using hn) t ht; rfl

/-- The values of the type constructors serve for the projections too. -/
theorem TyS.projs_ok : ∀ p ∈ T.projs, ProjC E S v K p := by
  have key (i : Nat) : (∀ p ∈ T.projs.take i, ProjC E S v K p) := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro p hp
      rw [List.take_add_one] at hp
      rcases List.mem_append.1 hp with hp | hp
      · exact ih p hp
      · cases h : T.projs[i]? with
        | none => rw [h] at hp; cases hp
        | some q =>
          rw [h] at hp
          cases List.mem_singleton.1 hp
          obtain ⟨A, hA, rfl⟩ := projs_get' hF h
          exact hT.projC hF hI hV hA (hI.addProjs ih)
  intro p hp
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  exact key (i + 1) p (by rw [List.take_add_one, hi]; simp)
end
end Inj
