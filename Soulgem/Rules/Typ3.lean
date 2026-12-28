module

public import Soulgem.Rules.Typ2
public import Soulgem.Rules.Arity

/-! Values for the type constructors of a declaration. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj

open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits eval_of equiv_of)

theorem indC_congr {k k' : Kind} {nm : Name} {M M' : ArgLab} {m m' : Nat} {g g' : Nat → D → Lab → D} (hk : k = k') (hM : M = M') (hm : m = m')
    (h : k = .struct → ∀ i X d, Coh X → g i X d = g' i X d) : indC k nm M m g = indC k' nm M' m' g' := by
  subst hk hM hm
  refine D.ext fun t => ?_
  cases t with
  | scod i bs d t => exact and_congr_right fun h1 => and_congr_right fun h2 => iff_of_eq (congrFun (h h1 i (fin bs) d h2) t)
  | _ => exact .rfl

section
variable {E₀ E E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat}
variable {T : TyD} (hT : TyS E E₁ S T) {ls ls' : List Level} (hl : LvOK E n T.const ls) (hl' : LvOK E n T.const ls') (hq : LevelsEquiv ls ls')
include hT hl hl' hq

omit hl hl' hq in
theorem TyS.fits (h : T.kind v E₀.M ls = .struct) : Fits T.ph E.M ls := by
  unfold TyD.kind at h
  split at h
  · cases h
  · split at h
    · rename_i h1; rw [hT.bud]; exact h1.2
    · cases h

theorem TyS.level_eval : (T.level.inst ls).eval v = (T.level.inst ls').eval v := by
  rw [Level.eval_inst, Level.eval_inst, funext fun i => LevelsEquiv.get hq i v]

variable {K : Itp} (hI : IOK E S K (litV S K v) v)
include hI

theorem TyS.code_eq {ρ : Nat → D} {σ σ' : Nat → Term} (hρ : EnvOK S K (litV S K v) v (Tele.instL T.tele ls).reverse ρ σ σ') : T.code S v K ls ρ σ = T.code S v K ls' ρ σ' := by
  have he : (T.level.inst ls).eval v = (T.level.inst ls').eval v := hT.level_eval hl hl' hq
  have hA := hT.cl'.arg hT.ty.mem rfl hl hl'.2 hq hρ.1
  unfold TyD.code
  refine indC_congr (TyD.kind_equiv v hq) ?_ (by rw [he]) fun hk i X d hX => D.ext fun t => exists_congr fun Fs => and_congr_right fun hF => ?_
  · exact funext fun us => funext fun Ps => propext ⟨fun h => S.atrans (S.asymm hA) h, fun h => S.atrans hA h⟩
  · have hρ' : EnvOK S K (litV S K v) v (Tele.instL T.params ls).reverse ρ σ σ' := by simpa [TyD.tele, hT.ty.idx (by simp [hF])] using hρ
    rw [hT.scodB_eq hl hl' hq hF (hT.fits hk) hI hρ' hX d]

omit hl' hq in
theorem TyS.code_coh {ρ : Nat → D} {σ : Nat → Term} (hρ : EnvOK S K (litV S K v) v (Tele.instL T.tele ls).reverse ρ σ σ) : Coh (T.code S v K ls ρ σ) := by
  unfold TyD.code
  by_cases hk : T.kind v E₀.M ls = .struct
  case neg =>
    rw [indC_congr (g' := fun _ _ _ => bot) rfl rfl rfl fun h => (hk h).elim]
    exact coh_indC (fun _ t h => h) fun _ _ _ _ => coh_bot
  have hf := hT.fits hk
  cases hF : T.fields with
  | none => exact coh_indC (fun _ t ⟨_, h, _⟩ => by cases h) fun _ _ _ _ t _ ⟨_, h, _⟩ => by cases h
  | some Fs =>
    have hρ' : EnvOK S K (litV S K v) v (Tele.instL T.params ls).reverse ρ σ σ := by simpa [TyD.tele, hT.ty.idx (by simp [hF])] using hρ
    refine coh_indC (fun h t ⟨Fs, h1, h2⟩ => ⟨Fs, h1, (scodB_cont (J := fun _ => K) (ρ := fun _ => ρ) (fun _ _ => cont_const) (fun _ => cont_const) cont_id).mono h t h2⟩) fun i X d hX => ?_
    rintro t t' ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
    cases h1; cases h3
    exact hT.scodB_coh hl hl .rfl hF hf hI hρ' hX d h2 h4

omit hl' hq in
theorem TyS.code_body : Body S K (litV S K v) v ((Tele.instL T.tele ls).reverse ++ []) (T.code S v K ls) where
  eq := fun h => hT.code_eq hl hl .rfl hI (by simpa using h)
  cont := fun h => code_contB.env h
  coh := fun h => hT.code_coh hl hI (by simpa using h)

omit hl' hq in
/-- A type is a member of its universe. -/
theorem TyS.code_lev {ρ : Nat → D} {σ : Nat → Term} : lev S.ops.θ ((T.level.inst ls).eval v) (T.code S v K ls ρ σ) = T.code S v K ls ρ σ := by
  refine D.ext fun t => ?_
  unfold TyD.code
  cases t with
  | lvl m => exact .rfl
  | ind k c M =>
    refine ⟨fun h => h.1, fun h => ⟨h, by simp [head], fun h0 => ?_⟩⟩
    rw [h.1, TyD.kind, ite_eq_left h0]; trivial
  | scod i bs d t =>
    refine ⟨fun h => h.1, fun h => ⟨h, by simp [head], fun h0 => ?_⟩⟩
    have := h.1; rw [TyD.kind, ite_eq_left h0] at this; cases this
  | _ => exact ⟨fun h => h.1, fun h => h.elim⟩

theorem TyS.raw_eq : T.raw S v K ls = T.raw S v K ls' :=
  Lams_eq hT.cl' hI hT.sig.closed (hT.tele hl hl' hq).1 .nil fun h => hT.code_eq hl hl' hq hI (by simpa using h)

omit hl' hq in
theorem TyS.raw_coh : Coh (T.raw S v K ls) :=
  (Body.lams hT.cl' hI hT.sig.closed (hT.tele hl hl .rfl).1.tel (hT.code_body hl hI)).coh (σ := .var) .nil
end

section
variable {E₀ E : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat}

variable (S v) in
/-- The value of the constant `T` is its code. -/
def TyVal (K : Itp) (T : TyD) : Prop := ∀ ls, K T.name ls = R S.ops (val S K (litV S K v) v (T.const.type.instL ls) (fun _ => bot) .var) (T.raw S v K ls) (S.cls (T.const.type.instL ls) (.const T.name ls))

/-- The type constructors `Ts` get their codes as values. -/
theorem types_extend {Ts : List TyD} {I : Itp} (hE : SigOK E) (hc : New E (Ts.map TyD.const)) (hu : ∀ T ∈ Ts, ∀ T' ∈ Ts, T.name = T'.name → T = T')
    (hS : Closed (E.add (Ts.map TyD.const)) S) (hT : ∀ T ∈ Ts, ∃ E₁, TyS (E.add (Ts.map TyD.const)) E₁ S T) (hI : IOK E S I (litV S I v) v) :
    ∃ K, (∀ c, E.Has c → K c = I c) ∧ IOK (E.add (Ts.map TyD.const)) S K (litV S K v) v ∧ ∀ T ∈ Ts, TyVal S v K T := by
  let F : Itp → Itp := fun K c ls t => ∃ T ∈ Ts, T.name = c ∧ T.raw S v K ls t
  have hF {K : Itp} {T : TyD} (h : T ∈ Ts) (ls : List Level) : F K T.name ls = T.raw S v K ls := D.ext fun t =>
    ⟨fun ⟨T', h1, h2, h3⟩ => hu _ h1 _ h h2 ▸ h3, fun h1 => ⟨T, h, rfl, h1⟩⟩
  obtain ⟨K, h1, h2, h3⟩ := extend (F := F) hE hc hS hI
    (fun c ls J hJ => cont_exists fun T => cont_and (p := fun _ => T ∈ Ts) cont_const (cont_and (p := fun _ => T.name = c) cont_const (raw_contI hJ)))
    (fun K _ hK c hc ls hl => by
      obtain ⟨T, h, rfl⟩ := List.mem_map.1 hc
      obtain ⟨E₁, h1⟩ := hT T h
      show Coh (F K T.name ls)
      rw [hF h]; exact h1.raw_coh ⟨hl.1, hl.2, hl.3⟩ hK)
    (fun K _ hK c hc ls ls' hl hl' hq => by
      obtain ⟨T, h, rfl⟩ := List.mem_map.1 hc
      obtain ⟨E₁, h1⟩ := hT T h
      show F K T.name ls = F K T.name ls'
      rw [hF h, hF h]; exact h1.raw_eq ⟨hl.1, hl.2, hl.3⟩ ⟨hl'.1, hl'.2, hl'.3⟩ hq hK)
  refine ⟨K, h1, h2, fun T h ls => ?_⟩
  have := h3 _ (List.mem_map_of_mem h) ls
  rw [← hF h]; exact this
end

section
variable {E₀ E E₁ : Sig} {n : Nat} {S : Sys E₀ n} {v : Nat → Nat} {T : TyD} (hT : TyS E E₁ S T) {ls : List Level} (hl : LvOK E n T.const ls)
  {K : Itp} (hI : IOK E S K (litV S K v) v) (hV : TyVal S v K T)
include hT hl
omit hI hV in
theorem TyS.wl : Within (T.level.inst ls) E.M := hT.ty.wl.inst hl.3 (j := 1) hT.ty.lvl hl.1 (Nat.le_add_left _ _)
include hI hV

theorem TyS.const_eq : S.Eq (.const T.name ls) (.const T.name ls) ((pis (Tele.instL T.tele ls) (.sort (T.level.inst ls))).subst .var) := by
  have hs {Γ : Ctx} : J E n Γ (.sort (T.level.inst ls)) (.sort (T.level.inst ls)) (.sort (T.level.inst ls).succ) :=
    .sort (Level.inst_scoped hT.ty.lvl hl.1 hl.2) (Level.inst_scoped hT.ty.lvl hl.1 hl.2) .rfl (hT.wl hl)
  obtain ⟨_, h⟩ := (hT.tele hl hl .rfl).1.tel.pis (hs (Γ := (Tele.instL T.tele ls).reverse ++ []))
  have h1 : T.const.type.instL ls = pis (Tele.instL T.tele ls) (.sort (T.level.inst ls)) := LeanRules.Term.instL_pis
  exact hT.cl'.sub (h1 ▸ J.const hT.ty.mem hl.1 hl.2 hl.2 .rfl hl.3 (h1 ▸ h)) (Δ := []) (σ := .var) (σ' := .var) ⟨nofun, nofun, nofun⟩

/-- The value of a type at typed arguments. -/
theorem TyS.app_code {as : List (D × Term)} (hc : ∀ a ∈ as, Coh a.1) (hn : as.length = T.tele.length) (hg : Good S (Tele.instL T.tele ls) .var as) :
    let e := ret S K (litV S K v) v (Tele.instL T.tele ls) (fun _ => bot) .var as
    EnvOK S K (litV S K v) v (Tele.instL T.tele ls).reverse e.1 e.2 e.2 ∧ appD S (K T.name ls) as = T.code S v K ls e.1 e.2 := by
  have hs {Γ : Ctx} : J E n Γ (.sort (T.level.inst ls)) (.sort (T.level.inst ls)) (.sort (T.level.inst ls).succ) :=
    .sort (Level.inst_scoped hT.ty.lvl hl.1 hl.2) (Level.inst_scoped hT.ty.lvl hl.1 hl.2) .rfl (hT.wl hl)
  have h1 : T.const.type.instL ls = pis (Tele.instL T.tele ls) (.sort (T.level.inst ls)) := LeanRules.Term.instL_pis
  have h2 := (appD_R hT.cl' hI hT.sig.closed (hT.tele hl hl .rfl).1.tel hs (hT.code_body hl hI) (EnvOK.nil (ρ := fun _ => bot) (σ := .var)) (hT.const_eq hl hI hV) (by simp [hn]) hc).2 hg
  have h3 := hV ls
  rw [h1] at h3
  rw [subst_var] at h2
  rw [h3]
  refine ⟨by simpa using h2.1, h2.2.2.trans ?_⟩
  simp only [val, R_srtC]
  exact hT.code_lev hl hI

theorem TyS.app_fn {as : List (D × Term)} (hc : ∀ a ∈ as, Coh a.1) (h : ¬ (as.length = T.tele.length ∧ Good S (Tele.instL T.tele ls) .var as)) :
    ∀ t, appD S (K T.name ls) as t → ∃ bs d u, t = .fn bs d u := by
  have hls := Level.inst_scoped hT.ty.lvl hl.1 hl.2
  have hs {Γ : Ctx} : J E n Γ (.sort (T.level.inst ls)) (.sort (T.level.inst ls)) (.sort (T.level.inst ls).succ) := .sort hls hls .rfl (hT.wl hl)
  have h1 : T.const.type.instL ls = pis (Tele.instL T.tele ls) (.sort (T.level.inst ls)) := LeanRules.Term.instL_pis
  have h3 := hV ls
  rw [h1] at h3
  have hd := (hT.tele hl hl .rfl).1.tel
  have hg := hT.const_eq hl hI hV
  by_cases hn : as.length = T.tele.length
  · have h2 := (appD_R hT.cl' hI hT.sig.closed hd hs (hT.code_body hl hI) (EnvOK.nil (ρ := fun _ => bot) (σ := .var)) hg (by simp [hn]) hc).1 fun h2 => h ⟨hn, h2⟩
    rw [subst_var] at h2
    rw [h3]; exact fun t ht => ((congrFun h2 t).mp ht).elim
  · have h2 := appD_fn hT.cl' hI hT.sig.closed hd hls (hT.wl hl) (hT.code_body hl hI) (ρ := fun _ => bot) (σ := .var) hg hc (by simpa using hn)
    rw [subst_var] at h2
    rw [h3]; exact h2

theorem TyS.app_bad {as : List (D × Term)} (hc : ∀ a ∈ as, Coh a.1) (h : ¬ (as.length = T.tele.length ∧ Good S (Tele.instL T.tele ls) .var as)) (x : D) (c : Lab) :
    R S.ops (appD S (K T.name ls) as) x c = bot :=
  R_noTy fun t ht => by obtain ⟨_, _, _, rfl⟩ := hT.app_fn hl hI hV hc h t ht; rfl
end
end Inj
