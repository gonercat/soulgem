module

public import Soulgem.Rules.THost

/-! The recursors of a block as data of the model. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE
open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits blockKey)

/-- The levels that `motiveFirst` puts in. -/
def mL (B : Block) : List Level := if B.largeElim then mfl B.univs else Level.params B.univs

theorem mL_first {B : Block} {t : Term} : B.motiveFirst t = t.instL (mL B) := by
  unfold mL; rw [motiveFirst_eq]; split <;> simp [instL_params]

theorem mL_rec {B : Block} : B.recLevels.map (·.inst (mL B)) = Level.params B.recUnivs := by
  unfold Block.recLevels mL Block.recUnivs
  split
  · refine List.ext_getElem (by simp [Level.params]) fun i h h' => ?_
    cases i with
    | zero => simp [mfl, Level.params, Level.inst]
    | succ i =>
      have hi : i < B.univs := by simpa [Level.params] using h
      have : (mfl B.univs)[i]? = some (.param (i + 1)) := by
        rw [mfl, List.getElem?_append_left (by simpa using hi)]; simp [hi]
      simp [Level.params, Level.inst, this]
  · refine List.ext_getElem (by simp [Level.params]) fun i h h' => ?_
    simp only [List.getElem_map]; exact inst_params

theorem instL_wk {t : Term} {k : Nat} {ls : List Level} : (t.subst (wk k)).instL ls = (t.instL ls).subst (wk k) := by rw [LeanRules.Term.instL_subst]; rfl
theorem lst_instL {k : Nat} {ls : List Level} : (lst .var k).map (·.instL ls) = lst .var k := by simp only [lst, List.map_map]; rfl

theorem mL_len {B : Block} : (mL B).length = B.recUnivs := by
  unfold mL Block.recUnivs; split
  · exact mf_length
  · exact params_length
theorem mL_sc {B : Block} : ∀ l ∈ mL B, l.Scoped B.recUnivs := by
  unfold mL Block.recUnivs; split
  · exact mf_scoped
  · exact scoped_params
theorem mL_fits {B : Block} {M : Nat} : Fits M M (mL B) := fits_param (Nat.le_refl _) fun l hl => by
  unfold mL at hl; split at hl
  · rcases List.mem_append.1 hl with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; exact ⟨_, rfl⟩
    · exact ⟨_, List.mem_singleton.1 h⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl; exact ⟨_, rfl⟩

section
variable {E : Sig} (hE : SigOK E) {k m n : Nat} {ls : List Level} (hl : ls.length = m) (hs : ∀ l ∈ ls, l.Scoped n) (hf : Fits k E.M ls)
include hE hl hs hf

theorem _root_.Inj.IsTel.lvs {Γ : Ctx} (hΓ : CtxOK (E.at k) m Γ) {Δ : Tele} (h : IsTel (E.at k) m Γ Δ) : IsTel E n (Γ.map (·.instL ls)) (Δ.map (·.instL ls)) :=
  (IsTel.instL hE.closed hE.lev hl hs hs .rfl hf h (lvCtx hE.closed hE.lev hl hs hs .rfl hf hΓ)).1.tel
end

section
variable {E : Sig} (hE : SigOK E) {B : Block} {Γ : Ctx} (hΓ : CtxOK E B.recUnivs Γ)
include hE hΓ

/-- Typed equality at the levels of the recursor. -/
theorem at_mL {e e' A : Term} (h : J E B.recUnivs Γ e e' A) : J E B.recUnivs (Γ.map (·.instL (mL B))) (e.instL (mL B)) (e'.instL (mL B)) (A.instL (mL B)) :=
  J.lv (E := E) (k := E.M) hE.closed hE.lev mL_len mL_sc mL_sc .rfl mL_fits hΓ h
theorem tel_mL {Δ : Tele} (h : IsTel E B.recUnivs Γ Δ) : IsTel E B.recUnivs (Γ.map (·.instL (mL B))) (Δ.map (·.instL (mL B))) :=
  IsTel.lvs (E := E) (k := E.M) hE mL_len mL_sc mL_fits hΓ h
theorem args_mL {σ : Nat → Term} {Δ : Tele} {as as' : List Term} (h : Args E B.recUnivs Γ σ Δ as as') :
    Args E B.recUnivs (Γ.map (·.instL (mL B))) (fun i => (σ i).instL (mL B)) (Δ.map (·.instL (mL B))) (as.map (·.instL (mL B))) (as'.map (·.instL (mL B))) :=
  h.instL (E := E) (k := E.M) hE mL_len mL_sc mL_fits (lvCtx hE.closed hE.lev mL_len mL_sc mL_sc .rfl mL_fits hΓ)
end

section
variable {E : Sig} {n : Nat}

theorem _root_.Inj.Args.telS' {Γ : Ctx} {Δ : Tele} {as as' : List Term} : ∀ {ρ σ : Nat → Term}, Args E n Γ σ (TE.telS ρ Δ) as as' → Args E n Γ (cmp ρ σ) Δ as as' := by
  induction Δ generalizing as as' with
  | nil => intro _ _ h; cases as <;> cases as' <;> first | trivial | exact h.elim
  | cons A Δ ih =>
    intro ρ σ h
    cases as <;> cases as' <;> first | exact h.elim | skip
    refine ⟨by have := h.1; rwa [subst_cmp] at this, ?_⟩
    have := ih h.2
    rwa [cmp_push] at this

end

/-! ### The data before the levels are put in -/

/-- The number of variables between the parameters and what follows the prefix. -/
abbrev off (B : Block) : Nat := B.fams.length + B.minors.length

/-- The right side of a computation rule. -/
def rhsT (B : Block) (q : Nat) (c : Ctor) : Term :=
  apps ((Term.var (B.minors.length - 1 - q)).subst (wk c.fields.length)) (lst .var c.fields.length ++ c.recs.map (ihv (wk (off B)) (recv B) c.fields.length))
def cidxT (B : Block) (c : Ctor) : List Term := c.indices.map (·.subst (upn c.fields.length (wk (off B))))
/-- The constructor of a rule at its fields. -/
def conT (B : Block) (f : Family) (c : Ctor) : Term := apps (((f.at B c.name).subst (wk (off B))).subst (wk c.fields.length)) (lst .var c.fields.length)
/-- The arguments of the recursor in a rule. -/
def rargsT (B : Block) (f : Family) (c : Ctor) : List Term := lst (wk c.fields.length) B.recPrefix.length ++ (cidxT B c ++ [conT B f c])
def idxT (B : Block) (f : Family) : Tele := telS (wk (off B)) f.indices
def majT (B : Block) (f : Family) : Term := (maj B f).subst (upn f.indices.length (wk (off B)))
def resT (B : Block) (j : Nat) (f : Family) : Term := apps ((Cv B j).subst (wk (f.indices.length + 1))) (lst .var (f.indices.length + 1))
def fldT (B : Block) (c : Ctor) : Tele := telS (wk (off B)) (B.types c)
def teleT (B : Block) (f : Family) : Tele := B.recPrefix ++ (idxT B f ++ [majT B f])

theorem recTy_eq {B : Block} {j : Nat} {f : Family} : recTy B j f = pis (teleT B f) (resT B j f) := by exact pis_append.symm

section
variable {E : Sig} {B : Block} (hD : Data E B B.recUnivs) {j : Nat} {f : Family} (hf : B.fams[j]? = some f)
include hD hf

theorem tele_ok : IsTel E B.recUnivs [] (teleT B f) ∧ ∃ l, J E B.recUnivs ((teleT B f).reverse) (resT B j f) (resT B j f) (.sort l) := by
  obtain ⟨l, h⟩ := recTy_ty hD hf
  rw [recTy_eq] at h
  have := pis_inv hD.ok.closed (Γ := []) trivial h fun e => by simp [teleT] at e
  simpa using this

variable {q : Nat} {c : Ctor} (hq : B.allCtors[q]? = some (j, f, c))
include hq

theorem fld_ok : IsTel E B.recUnivs B.recPrefix.reverse (fldT B c) :=
  ((alg_pre hD).par.upn hD.ok.closed (hD.ctor j f hf c (allCtors_mem (List.mem_of_getElem? hq)).2).1.tele).1

theorem rule_ctx : CtxOK E B.recUnivs ((fldT B c).reverse ++ B.recPrefix.reverse) :=
  (fld_ok hD hf hq).ctx (by simpa using (prefix_ty hD).ctx (Γ := []) trivial)

theorem rargs_ok : Args E B.recUnivs ((fldT B c).reverse ++ B.recPrefix.reverse) .var (teleT B f) (rargsT B f c) (rargsT B f c) := by
  have hE := hD.ok.closed
  have hc := (allCtors_mem (List.mem_of_getElem? hq)).2
  have hA := alg_pre hD
  have hΓ := rule_ctx hD hf hq
  have hw := SubEq.wk hE hΓ
  rw [List.length_reverse, fldT, telS_length, types_length] at hw
  have h1 := (SubEq.args (Δ := B.recPrefix) (Θ := []) (by simpa using hw)).closed hD.ok.closed (σ' := .var) (prefix_ty hD) nofun
  refine h1.append ?_
  -- the variables of the prefix
  have e : ∀ i, i < B.recPrefix.length → pushes .var (lst (wk c.fields.length) B.recPrefix.length) i = wk c.fields.length i := fun i hi => by
    have := congrFun (pushes_lst (k := B.recPrefix.length) (τ := wk c.fields.length)) i
    rw [← this]; exact pushes_base (by rw [lst_length]; exact hi)
  have h2 : Args E B.recUnivs ((fldT B c).reverse ++ B.recPrefix.reverse) (wk c.fields.length) (idxT B f ++ [majT B f]) (cidxT B c ++ [conT B f c]) (cidxT B c ++ [conT B f c]) := by
    have h3 := idx_args hD hA hf hc
    refine (Args.telS h3).append (.one ?_)
    have hl : (cidxT B c).length = f.indices.length := by simpa [cidxT] using h3.length.1
    rw [show pushes (wk c.fields.length) (List.map (fun x => x.subst (upn c.fields.length (wk (B.fams.length + B.minors.length)))) c.indices) = pushes (wk c.fields.length) (cidxT B c) from rfl,
      majT, subst_cmp, ← hl, upn_pushes, maj_pushes hl]
    exact con_ty hD hA hf hc
  have h3 := (tele_ok hD hf).1
  exact h2.closed hD.ok.closed (by have := (IsTel.append.1 h3).2; rwa [List.append_nil] at this) fun i hi => (e i (by simpa using hi)).symm

theorem res_at : (resT B j f).subst (pushes .var (rargsT B f c)) = res B (wk (off B)) (Cv B) j f c := by
  have hc := (allCtors_mem (List.mem_of_getElem? hq)).2
  have hl : (cidxT B c).length = f.indices.length := by simpa [cidxT] using (idx_args hD (alg_pre hD) hf hc).length.1
  have hl' : (cidxT B c ++ [conT B f c]).length = f.indices.length + 1 := by simp [hl]
  rw [resT, subst_apps, rargsT, pushes_append, subst_cmp, ← hl', wk_pushes, lst_subst]
  have e : cmp .var (pushes (pushes .var (lst (wk c.fields.length) B.recPrefix.length)) (cidxT B c ++ [conT B f c])) = pushes (pushes .var (lst (wk c.fields.length) B.recPrefix.length)) (cidxT B c ++ [conT B f c]) := rfl
  rw [e, lst_pushes]
  have hj : B.minors.length + (B.fams.length - 1 - j) < B.recPrefix.length := by
    have := (List.getElem?_eq_some_iff.1 hf).1
    rw [prefix_length]; omega
  have h1 : (Cv B j).subst (pushes .var (lst (wk c.fields.length) B.recPrefix.length)) = (Cv B j).subst (wk c.fields.length) := by
    have := congrFun (pushes_lst (k := B.recPrefix.length) (τ := wk c.fields.length)) (B.minors.length + (B.fams.length - 1 - j))
    exact (pushes_base (by rw [lst_length]; exact hj)).trans this
  rw [h1]; rfl

theorem res_ok : J E B.recUnivs ((fldT B c).reverse ++ B.recPrefix.reverse) (res B (wk (off B)) (Cv B) j f c) (res B (wk (off B)) (Cv B) j f c) (.sort B.motiveLevel) :=
  res_ty hD (alg_pre hD) hf (allCtors_mem (List.mem_of_getElem? hq)).2

theorem sides_ok (hR : ∀ c ∈ B.recConsts, c ∈ E.consts) (hH : ∀ c ∈ B.recConsts, E.H.c c.name = E.M) :
    let l := apps (.const (B.recName j) B.recLevels) (rargsT B f c)
    J E B.recUnivs ((fldT B c).reverse ++ B.recPrefix.reverse) l l (res B (wk (off B)) (Cv B) j f c) ∧
    J E B.recUnivs ((fldT B c).reverse ++ B.recPrefix.reverse) (rhsT B q c) (rhsT B q c) (res B (wk (off B)) (Cv B) j f c) := by
  obtain ⟨h1, h2⟩ := iota_ty hD (alg_pre hD) hf (allCtors_mem (List.mem_of_getElem? hq)).2 (fun j f hf => recv_ty hD hR hH hf) (minor_var hD hq)
  refine ⟨?_, h2⟩
  have e : (recv B j).subst (wk c.fields.length) = apps (.const (B.recName j) B.recLevels) (lst (wk c.fields.length) B.recPrefix.length) := by
    rw [recv, subst_apps, lst_subst]; rfl
  rw [e, ← apps_append] at h1
  exact h1
end

/-! ### The equations of the block -/

theorem iota_get {B : Block} {q j : Nat} {f : Family} {c : Ctor} (hq : B.allCtors[q]? = some (j, f, c)) :
    B.iotaEqns[q]? = some ⟨B.recUnivs, B.motiveFirst (lams (B.recPrefix ++ fldT B c) (apps (.const (B.recName j) B.recLevels) (rargsT B f c))), B.motiveFirst (lams (B.recPrefix ++ fldT B c) (rhsT B q c))⟩ := by
  simp only [Block.iotaEqns, List.getElem?_mapIdx, hq, Option.map_some, Option.some.injEq, Eqn.mk.injEq, true_and]
  have e0 : Tele.shift (B.types c) (B.fams.length + B.minors.length) 0 = fldT B c := tele_shift
  have e1 : c.indices.map (·.shift (B.fams.length + B.minors.length) c.fields.length) = cidxT B c := List.map_congr_left fun a _ => shift_upn
  constructor
  · rw [e0, e1, shift_wk, ← wk_wk (a := B.fams.length + B.minors.length), ← subst_cmp, vars_eq, ← prefix_length]; rfl
  · rw [e0]
    simp only [recApp_eq]
    refine congrArg (fun t => B.motiveFirst (lams _ t)) ?_
    have e2 : c.recs.map (ihv (wk (off B)) (recv B) c.fields.length) = c.recs.map fun x =>
        lams (x.2.1.mapIdx fun e => Block.move (B.fams.length + B.minors.length) c.fields.length x.1 0 e) (apps ((recv B x.2.2.1).subst (wk (x.2.1.length + c.fields.length)))
          (x.2.2.2.map (Block.move (B.fams.length + B.minors.length) c.fields.length x.1 0 x.2.1.length) ++ [apps (.var (x.2.1.length + (c.fields.length - 1 - x.1))) (vars x.2.1.length 0)])) := by
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨p, γ, j', is⟩ := x
      have hp : p ≤ c.fields.length := Nat.le_of_lt (recs_lt' hx)
      simp only [ihv]
      rw [tele_move hp, wk_zero, cmp_var, Nat.add_comm c.fields.length γ.length]
      congr 3
      exact List.map_congr_left fun a _ => by rw [move_eq hp, wk_zero, cmp_var]
    rw [rhsT, e2, Term.subst, wk, Nat.add_comm (B.minors.length - 1 - q)]
    rfl
end TE
