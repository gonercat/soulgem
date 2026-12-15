import Sgcheck.U.GluedCtorRow

/-! # Backward ι: the recursor's token

Backward ι builds a recursor token from the rule's own entries. Two generic pieces come first.
- `hasType_appN_inv`: the arguments of a typed spine are typed at the head's binder types, where Π-injectivity
  holds (the block's prefix, by the walk).
- `telRaw_cover`: a telescope's argument terms with ideal (possibly infinite) observation sets, each set realizable
  at its binder under the ideal environment, give finite entries meeting any finite demand on the final
  environment. Realizability reads finitely many tokens (`RealAt.finite`) and observations are continuous
  (`cont_list`), so the demand moves back binder by binder. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem

/-! ## Spine inversion -/

/-- The head of a typed spine is typed. -/
theorem appN_head_typed {env : VEnv} (henv : env.Ordered) {U : Nat} {Γ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) : ∀ (as : List VExpr) (f : VExpr) {R : VExpr},
    env.HasType U Γ (appN f as) R → ∃ T, env.HasType U Γ f T
  | [], _, _, h => ⟨_, h⟩
  | a :: as, f, _, h => by
    obtain ⟨T, hT⟩ := appN_head_typed henv hΓ as (.app f a) h
    obtain ⟨A, B, hf, -⟩ := HasType.app_inv henv hΓ hT
    exact ⟨_, hf⟩

/-- Each argument of a typed spine is typed at its binder of the head's Π-telescope, instantiated with the
earlier arguments. -/
theorem hasType_appN_inv {env : VEnv} (hI : env.InjChain) (henv : env.Ordered) {U : Nat} {Γ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) : ∀ (as tel : List VExpr) (f res : VExpr) (σ : Subst) {R : VExpr},
    as.length ≤ tel.length → env.HasType U Γ (appN f as) R →
    env.HasType U Γ f ((forallTel tel res).subst σ) →
    ∀ p (hp : p < as.length) (hq : p < tel.length),
      env.HasType U Γ (as[p]'hp) ((tel[p]'hq).subst (tσ σ (as.take p)))
  | [], _, _, _, _, _, _, _, _, p, hp, _ => absurd hp (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, hl, _, _, _, _, _ => absurd hl (by simp)
  | a :: as, A :: tel, f, res, σ, _, hl, h, hf, p, hp, hq => by
    obtain ⟨T, hT⟩ := appN_head_typed henv hΓ as (.app f a) h
    obtain ⟨A', B', hf', ha⟩ := HasType.app_inv henv hΓ hT
    obtain ⟨u, e⟩ := hI.uniq henv hΓ hf hf'
    obtain ⟨⟨v, eA⟩, -⟩ := hI.forallE_inv' henv hΓ ⟨_, e⟩
    have ha' : env.HasType U Γ a (A.subst σ) := .defeqDF eA.symm ha
    cases p with
    | zero => simpa [tσ] using ha'
    | succ p =>
      have hfa : env.HasType U Γ (.app f a) ((forallTel tel res).subst (σ.cons a)) := by
        have := IsDefEq.appDF hf ha'; rwa [inst_subst_lift] at this
      have := hasType_appN_inv hI henv hΓ as tel (.app f a) res (σ.cons a) (by simpa using hl) h hfa p
        (by simpa using hp) (by simpa using hq)
      simpa [tσ] using this

/-! ## Covering a telescope by finite entries -/

/-- Ideal arguments of a telescope: terms typed at their binders, each with an observation set realizable at its
binder under the ideal environment of the earlier sets. -/
inductive TelIdeal (K : Base) (O : Oracle) : List VExpr → Subst → SEnv → List VExpr → List (Tok → Prop) → Prop where
  | nil {σ : Subst} {ρ : SEnv} : TelIdeal K O [] σ ρ [] []
  | cons {A : VExpr} {tel : List VExpr} {σ : Subst} {ρ : SEnv} {t : VExpr} {S : Tok → Prop}
      {ts : List VExpr} {Ss : List (Tok → Prop)} :
      K.env.HasType K.U K.Γ t (A.subst σ) →
      (∀ b, S b → RealAt K (Down K (Raw K O A σ ρ)) t (A.subst σ) b) →
      TelIdeal K O tel (σ.cons t) (ρ.cons S) ts Ss → TelIdeal K O (A :: tel) σ ρ (t :: ts) (S :: Ss)

/-- The ideal environment a telescope's sets reach. -/
def idealρ : SEnv → List (Tok → Prop) → SEnv
  | ρ, [] => ρ
  | ρ, S :: Ss => idealρ (ρ.cons S) Ss

section Cover
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- Finite entries for ideal arguments: any finite demand `F` on the final ideal environment comes from a finite
demand `G` on the starting one, and from any actual start meeting `G` there are entries with the ideal terms,
tokens drawn from the ideal sets, whose final environment meets `F`. -/
theorem telRaw_cover {tel : List VExpr} {σ : Subst} {ρI : SEnv} {ts : List VExpr} {Ss : List (Tok → Prop)}
    (h : TelIdeal K O tel σ ρI ts Ss) :
    ∀ F : Nat → List Tok, (∀ i, ∀ b ∈ F i, idealρ ρI Ss i b) →
    ∃ G : Nat → List Tok, (∀ i, ∀ b ∈ G i, ρI i b) ∧ ∀ ρ : SEnv, (∀ i, ∀ b ∈ G i, Down K (ρ i) b) →
      ∃ es σ' ρ', TelRaw K O tel σ ρ es σ' ρ' ∧ entArgs es = ts ∧
        List.Forall₂ (fun e S => ∀ b ∈ e.2.2, S b) es Ss ∧ ∀ i, ∀ b ∈ F i, Down K (ρ' i) b := by
  induction h with
  | nil =>
    intro F hF
    exact ⟨F, hF, fun ρ hρ => ⟨[], _, _, .nil, rfl, .nil, hρ⟩⟩
  | @cons A tel σ ρI t S ts Ss ht hS _ ih =>
    intro F hF
    obtain ⟨G', hG', H⟩ := ih F hF
    -- the first entry's tokens are the rest's demand at the first binder
    have hx : RealAtL K (Down K (Raw K O A σ ρI)) t (A.subst σ) (G' 0) :=
      (realAtL_iff _).2 fun b hb => hS b (hG' 0 b hb)
    obtain ⟨L, hL, rL⟩ := RealAtL.finite _ hx
    obtain ⟨Hf, hHf, dH⟩ := cont_list henv hΓ₀ (fun τ hτ => Raw_cont henv hΓ₀ A σ ρI τ hτ) L hL
    refine ⟨fun i => Hf i ++ G' (i + 1), fun i b hb => ?_, fun ρ hρ => ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact hHf i b hb
      · exact hG' (i + 1) b hb
    have hxr : RealAtL K (Down K (Raw K O A σ ρ)) t (A.subst σ) (G' 0) := by
      refine RealAtL.mono (fun b hb => ?_) _ rL
      exact Obs_mono henv hΓ₀ (fun i c hc => hρ i c (List.mem_append_left _ hc)) (dH b hb)
    obtain ⟨es, σ', ρ', htel, hts, hSs, hF'⟩ := H (ρ.cons (· ∈ G' 0)) (fun i b hb => by
      cases i with
      | zero => exact Down.self hb
      | succ i => exact hρ i b (List.mem_append_right _ hb))
    exact ⟨_, σ', ρ', .cons ht hxr htel, by simp [entArgs] at hts ⊢; exact hts,
      .cons (fun b hb => hG' 0 b hb) hSs, hF'⟩

/-- Arguments typed in a context `Γι` the substitution `σ'` fits are ideal arguments: the term is the argument
under `σ'`, its set the argument's raw observations. The telescope's binders sit over `P` outer variables, which
`θ` sends into `Γι` and which `σ0`, `ρ0` read as `θ` then `σ'`, `ρ'` do. -/
theorem telIdeal_of_typed {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {Γι : List VExpr}
    (hΓ : OnCtx Γι (E.IsType K.U)) {σ' : Subst} {ρ' : SEnv} (hf : Fits K O Γι σ' σ' ρ') :
    ∀ (tel as : List VExpr) (P : Nat) (θ σ0 : Subst) (ρ0 : SEnv), as.length = tel.length →
    (∀ i < P, (θ i).subst σ' = σ0 i) → (∀ i < P, Raw K O (θ i) σ' ρ' = ρ0 i) →
    (∀ a (ha : a < as.length) (hb : a < tel.length), (tel[a]'hb).ClosedN (P + a) ∧
      E.HasType K.U Γι (as[a]'ha) ((tel[a]'hb).subst (tσ θ (as.take a)))) →
    TelIdeal K O tel σ0 ρ0 (as.map (·.subst σ')) (as.map fun a => Raw K O a σ' ρ')
  | [], [], _, _, _, _, _, _, _, _ => .nil
  | [], _ :: _, _, _, _, _, hl, _, _, _ => absurd hl (by simp)
  | _ :: _, [], _, _, _, _, hl, _, _, _ => absurd hl (by simp)
  | A :: tel, a :: as, P, θ, σ0, ρ0, hl, hσ, hρ, h => by
    obtain ⟨hcl, ha⟩ := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero, List.take_zero] at hcl ha
    replace ha : E.HasType K.U Γι a (A.subst θ) := ha
    have hA : (A.subst θ).subst σ' = A.subst σ0 := by
      rw [subst_subst]; exact subst_congr_closed hcl fun i hi => hσ i hi
    have ht := subst_defeq henv hΓ₀ hf (ha.mono hv.le)
    rw [hA] at ht
    have s := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ ha)
    refine .cons ht (fun b hb => ?_) ?_
    · have r := (s σ' σ' ρ' hf).2.1 b hb
      rw [hA] at r
      refine RealAt.mono (fun τ hτ => Down.mono (fun τ' h' => ?_) hτ) b r
      rw [Raw_subst] at h'
      exact Raw_closed hcl (fun i hi => hσ i hi) (fun i hi => hρ i hi) τ' h'
    · refine telIdeal_of_typed hE hv hΓ hf tel as (P + 1) (θ.cons a) _ _ (by simpa using hl) (fun i hi => ?_)
        (fun i hi => ?_) (fun i hi hj => ?_)
      · cases i with
        | zero => rfl
        | succ i => exact hσ i (by omega)
      · cases i with
        | zero => rfl
        | succ i => exact hρ i (by omega)
      · obtain ⟨h1, h2⟩ := h (i + 1) (by simpa using hi) (by simpa using hj)
        exact ⟨by simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1] using h1, h2⟩

end Cover

/-! ## The constructor application observes its chain -/

section Intro
open Soulgem.Spec
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

omit henv hΓ₀ in
theorem getElem_map_snd_eq {l l' : List (VExpr × VExpr × List Tok)} (h : l.map (·.2) = l'.map (·.2)) {i : Nat}
    (hi : i < l.length) (hi' : i < l'.length) : (l[i]'hi).2 = (l'[i]'hi').2 := by
  have e := List.getElem_of_eq h (by simpa using hi)
  rwa [List.getElem_map, List.getElem_map] at e

omit henv hΓ₀ in
/-- `ctor_fields_eq` over an ι-shaped telescope. -/
theorem ctor_fields_eqG {E : VEnv} (hE : E.Ordered) {b : SBlock} {d q pre : Nat} {tel : List VExpr}
    (hS : IotaShape b d q pre tel) (hF : CtorFacts E b d q)
    {ls : List VLevel} {O : Oracle} {es esC : List (VExpr × VExpr × List Tok)} {σ' σM : Subst} {ρ' ρM : SEnv}
    (htel : TelRaw K O (tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hCt : TelRaw K O (ctorTel b d q ls) .id ρnil esC σM ρM)
    (hmap : esC.map (·.2) = (es.take b.nparams ++ es.drop pre).map (·.2)) :
    esC.drop b.nparams = es.drop pre := by
  have hesl : es.length = pre + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq htel, List.length_map, hS.len]
  have hCl : esC.length = b.nparams + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq hCt]; simp [ctorTel, hF.plen]
  have hnp := hS.np
  have hTI := telAt_of_telRaw htel
  have hTC := telAt_of_telRaw hCt
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  have hj : j < (iCtor b d q).fields.length := by simp at h1; omega
  rw [List.getElem_drop, List.getElem_drop]
  have hsnd : ∀ i (hi : i < esC.length), (esC[i]'hi).2 = ((es.take b.nparams ++ es.drop pre)[i]'(by
      simp; omega)).2 := fun i hi => getElem_map_snd_eq hmap hi (by simp; omega)
  have e2 : (esC[b.nparams + j]'(by omega)).2 = (es[pre + j]'(by omega)).2 := by
    rw [hsnd _ (by omega), List.getElem_append_right (by simp; omega), List.getElem_drop]
    congr 2; simp; omega
  refine Prod.ext ?_ e2
  obtain ⟨d1, -, -⟩ := hTC.2 (b.nparams + j) (by omega) (by rw [← hTC.1]; omega)
  obtain ⟨d2, -, -⟩ := hTI.2 (pre + j) (by omega) (by rw [← hTI.1]; omega)
  rw [d1, d2]
  have hct : (ctorTel b d q ls)[b.nparams + j]'(by rw [← hTC.1]; omega) =
      ((iCtor b d q).fields[j]!).ty.instL (blockLs b ls) := by
    simp only [ctorTel, List.getElem_map]
    rw [List.getElem_append_right (by rw [hF.plen]; omega), List.getElem_map, getElem!_pos _ j hj]
    simp [hF.plen]
  have hit : (tel.map (VExpr.instL ls))[pre + j]'(by rw [← hTI.1]; omega) =
      Spec.place (b.nparams + j) (b.σ1 pre) (pre + j) (((iCtor b d q).fields[j]!).ty.instL (blockLs b ls)) := by
    rw [← getElem!_pos _ _ (by rw [← hTI.1]; omega)]; exact hS.field_get ls hj
  rw [hct, hit]
  have htk : (es.take (pre + j)).length = pre + j := by simp; omega
  have hpl := place_entσ (d0 := b.nparams + j) (m := b.σ1 pre) ((hF.fclosed hE hj).instL (ls := blockLs b ls))
    (es := es.take (pre + j)) (fun L hL => by rw [htk]; simp only [SBlock.σ1]; split <;> omega) .id
  rw [htk] at hpl
  rw [hpl]
  congr 1
  refine (ent_congr ?_ .id ρnil).1.symm
  apply List.ext_getElem (by simp; omega)
  intro i g1 g2
  have hil : i < b.nparams + j := by simp at g1 g2; omega
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [hsnd _ (by omega)]
  by_cases hi : i < b.nparams
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take,
      getElem!_pos _ _ (by simp only [SBlock.σ1, hi, if_true]; simp; omega)]
    simp [SBlock.σ1, hi]
  · obtain ⟨a, rfl⟩ : ∃ a, i = b.nparams + a := ⟨i - b.nparams, by omega⟩
    have hσ : b.σ1 pre (b.nparams + a) = pre + a := by simp only [SBlock.σ1]; split <;> omega
    rw [List.getElem_append_right (by simp; omega), List.getElem_drop,
      getElem!_pos _ _ (by rw [hσ]; simp at g1 ⊢; omega)]
    simp only [hσ, List.getElem_take]
    congr 2; simp; omega

omit henv hΓ₀ in
/-- The constructor telescope's field entries are the ι telescope's field entries: same terms and tokens, and the
same binder types, since both are the field type at the selected entries. -/
theorem ctor_fields_eq {E : VEnv} (hE : E.Ordered) {b : SBlock} {d q : Nat} (hF : CtorFacts E b d q)
    {ls : List VLevel} {O : Oracle} {es esC : List (VExpr × VExpr × List Tok)} {σ' σM : Subst} {ρ' ρM : SEnv}
    (htel : TelRaw K O ((iotaTel b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hCt : TelRaw K O (ctorTel b d q ls) .id ρnil esC σM ρM)
    (hmap : esC.map (·.2) = (es.take b.nparams ++ es.drop b.pre).map (·.2)) :
    esC.drop b.nparams = es.drop b.pre :=
  ctor_fields_eqG hE (iotaShape_iotaTel b d q) hF htel hCt hmap

omit henv hΓ₀ in
/-- A variable of the ι telescope, read at the telescope's entries: its entry's term and tokens. -/
theorem var_ent_read {O : Oracle} {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (hσ : σ' = entσ .id es) (hρ : ρ' = entρ ρnil es) {L : Nat} (hL : L < es.length)
    {e : VExpr × VExpr × List Tok} (he : e.2 = (es[L]'hL).2) :
    TmEq K e.1 e.2.1 ((Spec.var es.length L).subst σ') ∧
      ∀ c ∈ e.2.2, Down K (Raw K O (Spec.var es.length L) σ' ρ') c := by
  refine ⟨Or.inl (by rw [hσ, var_entσ hL, he]), fun c hc => Down.self ?_⟩
  show ρ' (es.length - 1 - L) c
  rw [hρ, var_entρ hL]
  show c ∈ (es[L]'hL).2.2
  rw [← he]; exact hc

/-- `intro_chain` over an ι-shaped telescope: the constructor applied to the parameters and fields observes the
chain of the field entries. The level hypothesis `hl` replaces `b.level.isNeverZero`. -/
theorem intro_chainG (hP : P.Mono) {b : SBlock} {d q pre : Nat} {tel : List VExpr}
    (hS : IotaShape b d q pre tel)
    (hT : ∀ O ls, P O (b.types[d]!).name ls = typeRow K b d O ls)
    (hC : ∀ O ls, P O (iCtor b d q).name ls = ctorRow b d (iCtor b d q) ls)
    (hcT : K.env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩)
    (hcC : K.env.constants (iCtor b d q).name = some ⟨b.uvars, (iCtor b d q).type⟩)
    {E : VEnv} (hE : E.Ordered) (hv : Valid K (rowO K P) E) (hF : CtorFacts E b d q)
    (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hl : ¬b.level.inst (blockLs b ls) ≈ .zero)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K (rowO K P) (tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hη : K.etaT (b.types[d]!).name → ∃ f ∈ es.drop pre, f.2.2 ≠ [])
    (hηI : K.etaT (b.types[d]!).name → (b.types[d]!).indices = []) :
    Raw K (rowO K P)
      ((appN (.const (iCtor b d q).name b.blockLevels)
        (Spec.vars (pre + (iCtor b d q).fields.length) 0 b.nparams ++
          Spec.vars (pre + (iCtor b d q).fields.length) pre (iCtor b d q).fields.length)).instL ls) σ' ρ'
      (mkChain (es.drop pre) (.cnil (b.types[d]!).name (iCtor b d q).name (blockLs b ls))) := by
  obtain ⟨esM, esC, σM, ρM, hM, hCt, hm1, hm2⟩ := telRaw_ctorG henv hΓ₀ hE hv hS hF hls htel
  have hmap := hm2.trans hm1
  have hrow := ctorRow_chain henv hΓ₀ hP hT hC hcT hcC hE hv hF hidx hls hl hM hCt hm2
    (fun h => by rw [ctor_fields_eqG hE hS hF htel hCt hmap]; exact hη h) hηI
  rw [ctor_fields_eqG hE hS hF htel hCt hmap] at hrow
  have hesl : es.length = pre + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq htel, List.length_map, hS.len]
  have hCl : esC.length = b.nparams + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq hCt]; simp [ctorTel, hF.plen]
  have hnp := hS.np
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  have hintro : (appN (.const (iCtor b d q).name b.blockLevels)
        (Spec.vars (pre + (iCtor b d q).fields.length) 0 b.nparams ++
          Spec.vars (pre + (iCtor b d q).fields.length) pre (iCtor b d q).fields.length)).instL ls =
      appN (.const (iCtor b d q).name (blockLs b ls))
      (Spec.vars es.length 0 b.nparams ++ Spec.vars es.length pre (iCtor b d q).fields.length) := by
    rw [instL_appN, List.map_append, vars_instL, vars_instL, hesl]; rfl
  rw [hintro]
  refine (raw_appN _ _ _).2 ⟨esC, hrow, forall₂_of_get (by simp [Spec.vars]; omega) fun i h h' => ?_⟩
  have hsnd := getElem_map_snd_eq hmap h (by simp; omega)
  by_cases hi : i < b.nparams
  · have ha : (Spec.vars es.length 0 b.nparams ++ Spec.vars es.length pre (iCtor b d q).fields.length)[i]'h' =
        Spec.var es.length i := by
      rw [List.getElem_append_left (by simpa [Spec.vars] using hi)]; simp [Spec.vars]
    rw [ha]
    refine var_ent_read hσ hρ (by omega) ?_
    rw [hsnd, List.getElem_append_left (by simp; omega), List.getElem_take]
  · obtain ⟨a, rfl⟩ : ∃ a, i = b.nparams + a := ⟨i - b.nparams, by omega⟩
    have ha : (Spec.vars es.length 0 b.nparams ++ Spec.vars es.length pre (iCtor b d q).fields.length)[b.nparams + a]'h' =
        Spec.var es.length (pre + a) := by
      rw [List.getElem_append_right (by simp [Spec.vars])]; simp [Spec.vars]
    rw [ha]
    refine var_ent_read hσ hρ (by omega) ?_
    rw [hsnd, List.getElem_append_right (by simp; omega), List.getElem_drop]
    congr 2; simp; omega

#print axioms intro_chainG

/-- The ι rule's constructor application, read at the rule's telescope entries, observes the chain of the
field entries (at a level instance where the block's level is not zero and no member is an η type). -/
theorem intro_chain (hP : P.Mono) {b : SBlock} {d q : Nat}
    (hT : ∀ O ls, P O (b.types[d]!).name ls = typeRow K b d O ls)
    (hC : ∀ O ls, P O (iCtor b d q).name ls = ctorRow b d (iCtor b d q) ls)
    (hcT : K.env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩)
    (hcC : K.env.constants (iCtor b d q).name = some ⟨b.uvars, (iCtor b d q).type⟩)
    {E : VEnv} (hE : E.Ordered) (hv : Valid K (rowO K P) E) (hF : CtorFacts E b d q)
    (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hnz : b.level.isNeverZero = true)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K (rowO K P) ((iotaTel b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hη : K.etaT (b.types[d]!).name → ∃ f ∈ es.drop b.pre, f.2.2 ≠ [])
    (hηI : K.etaT (b.types[d]!).name → (b.types[d]!).indices = []) :
    Raw K (rowO K P) ((iIntro b d q).instL ls) σ' ρ'
      (mkChain (es.drop b.pre) (.cnil (b.types[d]!).name (iCtor b d q).name (blockLs b ls))) :=
  intro_chainG henv hΓ₀ hP (iotaShape_iotaTel b d q) hT hC hcT hcC hE hv hF hidx hls (inst_ne_zero hnz _) htel hη hηI

end Intro

/-! ## The recursor's telescope -/

section RecTel
open Soulgem.Spec

/-- The index binders of `I_d.rec`. -/
def recIdx (b : SBlock) (d : Nat) : List VExpr :=
  (List.range (b.types[d]!).indices.length).map fun a =>
    b.binder (place (b.nparams + a) (b.σ1 b.pre) (b.pre + a) (b.types[d]!).indices[a]!)

/-- The major premise binder of `I_d.rec`. -/
def recMaj (b : SBlock) (d : Nat) : VExpr :=
  Spec.appN (b.tconst d) (vars (b.pre + (b.types[d]!).indices.length) 0 b.nparams ++
    vars (b.pre + (b.types[d]!).indices.length) b.pre (b.types[d]!).indices.length)

/-- The binders of `I_d.rec`: shared ones, indices, major premise. -/
def recTel (b : SBlock) (d : Nat) : List VExpr := b.preTel ++ recIdx b d ++ [recMaj b d]

/-- The result type of `I_d.rec`: the motive at the indices and the major premise. -/
def recRes (b : SBlock) (d : Nat) : VExpr :=
  .app (Spec.appN (var (b.pre + (b.types[d]!).indices.length + 1) (b.nparams + d))
    (vars (b.pre + (b.types[d]!).indices.length + 1) b.pre (b.types[d]!).indices.length))
    (var (b.pre + (b.types[d]!).indices.length + 1) (b.pre + (b.types[d]!).indices.length))

theorem recType_eq (b : SBlock) (d : Nat) : b.recType d = Soulgem.forallTel (recTel b d) (recRes b d) := by
  rw [← spec_forallTel_eq]; rfl

theorem recTel_length (b : SBlock) (d : Nat) :
    (recTel b d).length = b.pre + (b.types[d]!).indices.length + 1 := by
  simp [recTel, recIdx, preTel_length b d 0]; omega

/-- The binders of a closed Π-telescope are closed over the earlier ones. -/
theorem forallTel_closed : ∀ (tel : List VExpr) (res : VExpr) (k : Nat), (Soulgem.forallTel tel res).ClosedN k →
    (∀ p (hp : p < tel.length), (tel[p]'hp).ClosedN (k + p)) ∧ res.ClosedN (k + tel.length)
  | [], _, _, h => ⟨fun p hp => absurd hp (Nat.not_lt_zero _), h⟩
  | A :: tel, res, k, h => by
    obtain ⟨h1, h2⟩ := forallTel_closed tel res (k + 1) h.2
    refine ⟨fun p hp => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using h2⟩
    cases p with
    | zero => exact h.1
    | succ p => simpa [Nat.add_assoc, Nat.add_comm 1] using h1 p (by simpa using hp)

theorem tσ_append (σ : Subst) (l1 l2 : List VExpr) : tσ σ (l1 ++ l2) = tσ (tσ σ l1) l2 := by
  simp [tσ, List.foldl_append]

theorem var_tσ (σ : Subst) {ts : List VExpr} {L : Nat} (h : L < ts.length) :
    (Spec.var ts.length L).subst (tσ σ ts) = ts[L] := by
  simp only [Spec.var, subst_bvar, tσ_apply, dif_pos (show ts.length - 1 - L < ts.length by omega),
    List.getElem_reverse, show ts.length - 1 - (ts.length - 1 - L) = L by omega]

theorem idealρ_apply : ∀ (ρ : SEnv) (Ss : List (Tok → Prop)) (i : Nat),
    idealρ ρ Ss i = if h : i < Ss.length then Ss.reverse[i]'(by simpa using h) else ρ (i - Ss.length)
  | ρ, [], i => by simp [idealρ]
  | ρ, S :: Ss, i => by
    show idealρ (ρ.cons S) Ss i = _
    rw [idealρ_apply]
    simp only [List.length_cons, List.reverse_cons]
    by_cases h : i < Ss.length
    · rw [dif_pos h, dif_pos (by omega), List.getElem_append_left (by simpa using h)]
    · rw [dif_neg h]
      by_cases h' : i = Ss.length
      · subst h'
        rw [dif_pos (by omega), List.getElem_append_right (by simp)]
        simp [SEnv.cons]
      · rw [dif_neg (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, i = Ss.length + 1 + k := ⟨i - Ss.length - 1, by omega⟩
        rw [show Ss.length + 1 + k - Ss.length = k + 1 by omega,
          show Ss.length + 1 + k - (Ss.length + 1) = k by omega]
        rfl

/-- The recursor's arguments in the ι rule's left side. -/
def recArgs (b : SBlock) (d q : Nat) : List VExpr :=
  vars (b.pre + (iCtor b d q).fields.length) 0 b.pre ++ iIdx b d q ++ [iIntro b d q]

theorem iIdx_length (b : SBlock) (d q : Nat) : (iIdx b d q).length = (iCtor b d q).idx.length := by
  simp [iIdx, SBlock.rulePieces, iCtor]

theorem app_instL (f a : VExpr) (ls : List VLevel) : (VExpr.app f a).instL ls = .app (f.instL ls) (a.instL ls) := rfl

/-- The ι rule's result type is the recursor's result type at the recursor's arguments. -/
theorem iotaRes_eq (b : SBlock) (d q : Nat) (hd : d < b.ntypes)
    (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length) (ls : List VLevel) :
    (iotaRes b d q).instL ls =
      ((recRes b d).instL ls).subst (tσ .id ((recArgs b d q).map (VExpr.instL ls))) := by
  have hl : ((recArgs b d q).map (VExpr.instL ls)).length = b.pre + (b.types[d]!).indices.length + 1 := by
    simp [recArgs, iIdx_length, hidx, Spec.vars]; omega
  have hpre : b.nparams + d < b.pre := by simp only [SBlock.pre, SBlock.ntypes] at hd ⊢; omega
  have hv : ∀ L (h : L < ((recArgs b d q).map (VExpr.instL ls)).length),
      (Spec.var (b.pre + (b.types[d]!).indices.length + 1) L).subst
        (tσ .id ((recArgs b d q).map (VExpr.instL ls))) = ((recArgs b d q).map (VExpr.instL ls))[L] := by
    intro L h; rw [← hl]; exact var_tσ _ h
  have hpl : (Spec.vars (b.pre + (iCtor b d q).fields.length) 0 b.pre).length = b.pre := by simp [Spec.vars]
  have r : (recRes b d).instL ls = .app (appN (Spec.var (b.pre + (b.types[d]!).indices.length + 1)
      (b.nparams + d)) (Spec.vars (b.pre + (b.types[d]!).indices.length + 1) b.pre (b.types[d]!).indices.length))
      (Spec.var (b.pre + (b.types[d]!).indices.length + 1) (b.pre + (b.types[d]!).indices.length)) := by
    simp only [recRes, spec_appN_eq]; rw [app_instL, instL_appN, vars_instL]; rfl
  have i : (iotaRes b d q).instL ls = .app (appN (Spec.var (b.pre + (iCtor b d q).fields.length) (b.nparams + d))
      ((iIdx b d q).map (VExpr.instL ls))) ((iIntro b d q).instL ls) := by
    simp only [iotaRes]; rw [app_instL, instL_appN]; rfl
  rw [r, i, subst_app, subst_appN]
  congr 1
  · congr 1
    · rw [hv _ (by omega)]
      simp only [recArgs, List.map_append, List.getElem_map]
      rw [List.getElem_append_left (by simp [Spec.vars, iIdx_length, hidx]; omega),
        List.getElem_append_left (by simp [Spec.vars]; omega)]
      simp [Spec.vars, Spec.var]
      rfl
    · apply List.ext_getElem (by simp [Spec.vars, iIdx_length, hidx])
      intro j h1 h2
      have hm : j < (b.types[d]!).indices.length := by
        have := h1; simp only [List.length_map, iIdx_length] at this; rw [hidx] at this; exact this
      simp only [List.getElem_map, Spec.vars, List.getElem_range]
      rw [hv _ (by rw [hl]; omega)]
      simp only [recArgs, List.map_append, List.getElem_map]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_map, hpl, iIdx_length, hidx]; omega),
        List.getElem_append_right (by simp [Spec.vars])]
      simp [Spec.vars]
  · rw [hv _ (by omega)]
    simp only [recArgs, List.map_append, List.getElem_map]
    rw [List.getElem_append_right (by simp [Spec.vars, iIdx_length, hidx])]
    simp [Spec.vars, iIdx_length, hidx]

end RecTel

end Glued

end VEnv
end Lean4Lean
