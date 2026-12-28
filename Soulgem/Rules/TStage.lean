module

public import Soulgem.Rules.TRec

/-! The recursors of a block and their computation rules: stages (d) and (e). -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits)

theorem _root_.Inj.SigOK.uses_mono {E E' : Sig} (hs : E.Le E') {t : Term} (h : Uses E.Has t) : Uses E'.Has t := Uses.mono (fun _ => .mono hs) h

theorem ok_axs {E : Sig} (hE : SigOK E) {cs : List Const} (h : ∀ c ∈ cs, ConstTyped E c) : SigOK (axs cs E) where
  closed := ⟨fun c hc ls => (List.mem_append.1 hc).elim (fun hc => (below_instL.2 ((h c hc).choose_spec.free hE.closed.at).1).closed) fun hc => hE.closed.const c hc ls, hE.closed.eqn, hE.closed.proj, hE.closed.prf⟩
  lev := ⟨fun c hc => (List.mem_append.1 hc).elim (fun hc => (h c hc).choose_spec.levels.1) (hE.lev.const c), hE.lev.eqn, hE.lev.proj⟩
  const c hc := SigOK.uses_mono le_axs ((List.mem_append.1 hc).elim (fun hc => ((h c hc).choose_spec.uses).1) (hE.const c))
  eqn q hq := ⟨SigOK.uses_mono le_axs (hE.eqn q hq).1, SigOK.uses_mono le_axs (hE.eqn q hq).2⟩
  proj p hp := ⟨.mono le_axs (hE.proj p hp).1, SigOK.uses_mono le_axs (hE.proj p hp).2⟩

theorem fits_param {k M : Nat} (h : k ≤ M) {ls : List Level} (hl : ∀ l ∈ ls, ∃ i, l = .param i) : Fits k M ls :=
  ⟨h, fun l h1 b v hv => by obtain ⟨i, rfl⟩ := hl l h1; have := hv i; simp only [Level.eval]; omega⟩

theorem name_inj {cs : List Const} (h : (cs.map (·.name)).Nodup) {c c' : Const} (hc : c ∈ cs) (hc' : c' ∈ cs) (e : c.name = c'.name) : c = c' := by
  induction cs with
  | nil => cases hc
  | cons d cs ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    cases hc with
    | head => cases hc' with
      | head => rfl
      | tail _ hc' => exact (h1 (List.mem_map.2 ⟨c', hc', e.symm⟩)).elim
    | tail _ hc => cases hc' with
      | head => exact (h1 (List.mem_map.2 ⟨c, hc, e⟩)).elim
      | tail _ hc' => exact ih h2 hc hc'

variable {B : Block}

/-- The signature with the types and the constructors of the block. -/
abbrev E₂ (S : Sig) (B : Block) : Sig := axs B.ctorConsts (E₁ S B)

/-- The signature with all constants of the block. -/
abbrev E₃ (S : Sig) (B : Block) : Sig := axs B.recConsts (E₂ S B)

theorem mem_fams_get {f : Family} (h : f ∈ B.fams) : ∃ j : Nat, B.fams[j]? = some f := List.getElem?_of_mem h

theorem recUnivs_le : B.univs ≤ B.recUnivs := by unfold Block.recUnivs; split <;> omega

section
variable {E : Env} {S : Sig} {t : Nat} (hB : BlockJ E S t B) (hG₁ : Good (E₁ S B)) (hN : ((E₁ S B).consts.map (·.name)).Nodup)
include hB hG₁

theorem wf₂ : SigOK (E₂ S B) := ok_axs hG₁.ok (ctors_typed hB hG₁)

include hN

/-- A constructor of a family at the parameters of the block. -/
theorem con_at {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {c : Ctor} (hc : c ∈ f.ctors) :
    J (E₂ S B) B.univs B.params.reverse (f.at B c.name) (f.at B c.name) (B.ctorType f c) := by
  have hf' := List.mem_of_getElem? hf
  have hE₂ := wf₂ hB hG₁
  rcases List.mem_append.1 hf' with ho | hn
  · rw [own_at (hB.own f ho)]
    have h1 : ⟨c.name, B.univs, pis B.params (B.ctorType f c)⟩ ∈ B.ctorConsts := List.mem_flatMap.2 ⟨f, ho, List.mem_map.2 ⟨c, hc, rfl⟩⟩
    exact J.cst_vars hE₂ (List.mem_append_left _ h1) ((ctors_typed hB hG₁ _ h1).mono le_axs) (Nat.le_of_eq (hB.key _ (List.mem_append_left _ h1))) (hB.params.mono (hB.up₁.trans le_axs))
  · obtain ⟨ls, Ds, B₀, g, h⟩ := hB.nested f hn
    have hat (x : Name) : f.at B x = apps (.const x ls) Ds := by simp only [Family.at, h.outer]
    obtain ⟨hd, hg, hgn, hl⟩ := h.decl
    have hΓ := params_ctx hB hG₁
    have cg : ⟨g.name, B₀.univs, pis B₀.params (B₀.famType g)⟩ ∈ S.consts :=
      hB.sub _ (List.mem_flatMap.2 ⟨_, hd, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))⟩)
    have ht := h.typed
    rw [hat] at ht
    obtain ⟨⟨c', hc', hn', hl', hs, hft⟩, _⟩ := head_lv ht
    obtain rfl := name_inj hN hc' (List.mem_append_right _ cg) (hn'.trans hgn.symm)
    have h1 := J.cst (Γ := B.params.reverse) hG₁.ok (List.mem_append_right _ cg) (hG₁.typed _ (List.mem_append_right _ cg)) hl' hs hft
    rw [show (Const.mk g.name B₀.univs (pis B₀.params (B₀.famType g))).name = f.name from hgn] at h1
    have h2 := hG₁.args_of hΓ (σ := .var) (Δ := B₀.params.map (·.instL ls)) (B := (B₀.famType g).instL ls) (by rw [subst_var, ← pis_instL]; exact h1) ht (.inl <| by simpa using hl)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
    have e := congrArg (·[i]?) h.inst.ctors.1
    simp only [List.getElem?_map, hi, Option.map_some] at e
    obtain ⟨c₀, hi₀, e1⟩ := Option.map_eq_some_iff.1 e.symm
    have hc₀ := List.mem_of_getElem? hi₀
    have e2 := h.inst.ctors.2 i c c₀ hi hi₀
    have cc : ⟨c₀.name, B₀.univs, pis B₀.params (B₀.ctorType g c₀)⟩ ∈ S.consts :=
      hB.sub _ (List.mem_flatMap.2 ⟨_, hd, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨c₀, hc₀, rfl⟩⟩))⟩)
    have h4 := J.cst (Γ := B.params.reverse) hG₁.ok (List.mem_append_right _ cc) (hG₁.typed _ (List.mem_append_right _ cc)) hl' hs (h.fits c₀ hc₀)
    have h5 := apps_ty hG₁.ok.closed hΓ (σ := .var) (Δ := B₀.params.map (·.instL ls)) (B := (B₀.ctorType g c₀).instL ls) (by rw [subst_var, ← pis_instL]; exact h4) h2
    rw [← instMany_eq] at h5
    obtain ⟨_, h6⟩ := ctorType_ty hB hG₁ hf' (ctorF hB hG₁ hf hc)
    rw [hat, ← e1]; exact (h5.conv (.symmS (hG₁.levels hΓ h6 e2 h5.levels.2.2))).mono le_axs

omit hN in
theorem jl₂ {Γ : Ctx} (hΓ : CtxOK (E₂ S B) B.univs Γ) {e e' A : Term} (h : J (E₂ S B) B.univs Γ e e' A) : J (E₂ S B) B.recUnivs Γ e e' A :=
  h.lift (k := S.M) (wf₂ hB hG₁).closed (wf₂ hB hG₁).lev recUnivs_le (Nat.le_refl _) hΓ
omit hN in
theorem tl₂ {Γ : Ctx} (hΓ : CtxOK (E₂ S B) B.univs Γ) {Δ : Tele} (h : IsTel (E₂ S B) B.univs Γ Δ) : IsTel (E₂ S B) B.recUnivs Γ Δ :=
  h.lift (k := S.M) (wf₂ hB hG₁).closed (wf₂ hB hG₁).lev recUnivs_le (Nat.le_refl _) hΓ
omit hN in
theorem al₂ {Γ : Ctx} (hΓ : CtxOK (E₂ S B) B.univs Γ) {Δ : Tele} {σ : Nat → Term} {as as' : List Term} (h : Args (E₂ S B) B.univs Γ σ Δ as as') : Args (E₂ S B) B.recUnivs Γ σ Δ as as' :=
  Args.lift (k := S.M) (wf₂ hB hG₁) recUnivs_le (Nat.le_refl _) hΓ h

/-- The block over its types and constructors, at the levels of the recursors. -/
theorem data₂ : Data (E₂ S B) B B.recUnivs where
  ok := wf₂ hB hG₁
  lev := by unfold Block.motiveLevel Block.recUnivs; split <;> simp [Level.Scoped]
  wl := fun b v hv => by
    have h1 : 0 < S.M := Nat.lt_of_lt_of_le hB.pos hB.le
    show _ ≤ b + S.M
    unfold Block.motiveLevel; split
    · have := hv B.univs; simp only [Level.eval]; omega
    · exact Nat.zero_le _
  params := tl₂ hB hG₁ (Γ := []) trivial (hB.params.mono (hB.up₁.trans le_axs))
  fam f hf := jl₂ hB hG₁ ((params_ctx hB hG₁).mono le_axs) ((fam_ty hB hG₁ hf).mono le_axs)
  indices f hf := tl₂ hB hG₁ ((params_ctx hB hG₁).mono le_axs) ((hB.indices f hf).mono (hB.up₁.trans le_axs))
  ctor j f hf c hc := by
    have hp := (params_ctx hB hG₁).mono (le_axs (cs := B.ctorConsts))
    refine ⟨?_, jl₂ hB hG₁ hp (con_at hB hG₁ hN hf hc)⟩
    have h := ctorF hB hG₁ hf hc
    have ht := h.tele.mono (le_axs (cs := B.ctorConsts))
    have hq (p : Nat) : CtxOK (E₂ S B) B.univs (((B.types c).take p).reverse ++ B.params.reverse) :=
      (IsTel.append.1 (by rw [List.take_append_drop]; exact ht : IsTel (E₂ S B) B.univs B.params.reverse ((B.types c).take p ++ (B.types c).drop p))).1.ctx hp
    refine ⟨tl₂ hB hG₁ hp ht, al₂ hB hG₁ (ht.ctx hp) (h.args.mono le_axs),
      fun p a ha => (h.lev p a ha).imp fun _ h => ⟨h.1, jl₂ hB hG₁ (hq p) (h.2.mono le_axs)⟩, fun p a γ j' is ha hr => ?_⟩
    obtain ⟨f', hf', h⟩ := h.recur p a γ j' is ha hr
    exact ⟨f', hf', h.lt, tl₂ hB hG₁ (hq p) (h.tele.mono le_axs), al₂ hB hG₁ ((h.tele.mono le_axs).ctx (hq p)) (h.args.mono le_axs),
      fun A hA => (h.conv A hA).imp fun _ h => jl₂ hB hG₁ (hq p) (h.mono le_axs)⟩
end

theorem Data.mono {E E' : Sig} {n : Nat} (hs : E.Le E') (hE' : SigOK E') (h : Data E B n) : Data E' B n where
  ok := hE'
  lev := h.lev
  wl := h.wl.mono hs.bud
  params := h.params.mono hs
  fam f hf := (h.fam f hf).mono hs
  indices f hf := (h.indices f hf).mono hs
  ctor j f hf c hc := by
    obtain ⟨h1, h2⟩ := h.ctor j f hf c hc
    refine ⟨⟨h1.tele.mono hs, h1.args.mono hs, fun p a ha => (h1.lev p a ha).imp fun _ h => ⟨h.1, h.2.mono hs⟩, fun p a γ j' is ha hr => ?_⟩, h2.mono hs⟩
    obtain ⟨f', hf', h⟩ := h1.recur p a γ j' is ha hr
    exact ⟨f', hf', h.lt, h.tele.mono hs, h.args.mono hs, fun A hA => (h.conv A hA).imp fun _ h => h.mono hs⟩

/-! ### The terms of the rules -/

theorem motives_eq : B.motives = nd 0 (B.fams.map (mot B)) := by
  refine List.ext_getElem (by simp [Block.motives, nd]) fun j h h' => ?_
  simp only [Block.motives, nd, List.getElem_mapIdx, List.getElem_map, mot]
  rw [pis_subst, telS_append, tele_shift]
  simp only [telS, maj, subst_apps, lst_upn, subst_cmp, wk_upn, wk_wk, Nat.add_zero, shift_wk]
  rfl

theorem motives_length : B.motives.length = B.fams.length := by simp [Block.motives]

theorem move_eq {X K p s e : Nat} (hp : p ≤ K) {t : Term} : Block.move X K p s e t = t.subst (upn e (cmp (fld K p (wk X)) (wk s))) := by
  rw [Block.move, shift_upn, shift_upn, subst_cmp]
  congr 1
  refine (upn_ext (fun i hi => ?_) fun m => ?_).symm
  · simp only [cmp, upn_lt (show i < p + e by omega), Term.subst, upn_lt hi]
  · by_cases hm : m < p
    · simp only [cmp, upn_lt (show m + e < p + e by omega), Term.subst, upn_ge, fld, upn_lt (show m + (K - p) < K by omega), wk]
      congr 2; omega
    · obtain ⟨i, rfl⟩ : ∃ i, m = i + p := ⟨m - p, by omega⟩
      simp only [cmp, fld]
      rw [show i + p + e = i + (p + e) by omega, show i + p + (K - p) = i + K by omega, upn_ge, upn_ge]
      simp only [wk, Term.shift, Nat.not_lt_zero, ite_false, Term.subst]
      rw [show i + X + (p + e) = (i + X + p) + e by omega, upn_ge]
      simp only [wk, Term.shift, Nat.not_lt_zero, ite_false]
      congr 1; omega

theorem fld_self {K : Nat} {ρ : Nat → Term} : fld K K ρ = upn K ρ := by funext i; simp [fld]

theorem tele_move {X K p s : Nat} (hp : p ≤ K) {γ : Tele} : γ.mapIdx (Block.move X K p s) = telS (cmp (fld K p (wk X)) (wk s)) γ :=
  telS_mapIdx fun i A _ => move_eq hp

theorem minor_eq {q j : Nat} {f : Family} {c : Ctor} :
    B.minor q j f c = minT B (wk (B.fams.length + q)) (fun j => .var (q + (B.fams.length - 1 - j))) j f c := by
  unfold Block.minor minT
  simp only
  rw [pis_append, tele_shift]
  congr 1
  congr 1
  · refine List.ext_getElem (by simp [nd]) fun s h h' => ?_
    have hs : s < c.recs.length := by simpa using h
    have hr := recs_lt' (List.getElem_mem hs)
    simp only [nd, List.getElem_mapIdx, List.getElem_map]
    generalize c.recs[s] = r at hr ⊢
    obtain ⟨p, γ, j', is⟩ := r
    have hp : p ≤ c.fields.length := Nat.le_of_lt hr
    simp only [hyp, Nat.add_zero]
    rw [tele_move hp, pis_subst, telS_telS, telS_length, subst_apps, List.map_append, List.map_map]
    congr 2
    · simp only [Term.subst, wk]
      rw [show q + (B.fams.length - 1 - j') + (c.fields.length + γ.length) = (q + (B.fams.length - 1 - j') + c.fields.length) + γ.length by omega, upn_ge]
      simp only [wk, Term.shift, Nat.not_lt_zero, ite_false]; congr 1; omega
    · congr 1
      · exact List.map_congr_left fun a _ => by rw [move_eq hp, Function.comp, subst_cmp, cmp_upn]
      · simp only [List.map_cons, List.map_nil, fapp, subst_apps, lst_upn]
        congr 2
        rw [Term.subst, Nat.add_comm γ.length (c.fields.length - 1 - p), upn_ge]
        simp only [wk, Term.shift, Nat.not_lt_zero, ite_false]
        congr 1; omega
  · simp only [res]
    rw [subst_apps, List.map_append, List.map_map, List.map_cons, List.map_nil, subst_apps, lst_subst]
    congr 1
    · simp only [Term.subst, wk]; congr 1; omega
    · congr 1
      · exact List.map_congr_left fun a _ => by rw [move_eq (Nat.le_refl _), Function.comp, subst_cmp, fld_self]; rfl
      · simp only [shift_wk, subst_cmp, wk_wk]; rfl

theorem allCtors_mem {j : Nat} {f : Family} {c : Ctor} (h : (j, f, c) ∈ B.allCtors) : B.fams[j]? = some f ∧ c ∈ f.ctors := by
  obtain ⟨⟨f', j'⟩, h1, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨c', hc, e⟩ := List.mem_map.1 h2
  cases e
  exact ⟨List.mem_zipIdx_iff_getElem?.1 h1, hc⟩

section
variable {E : Sig} {n : Nat} (hD : Data E B n)
include hD

theorem motives_ty : IsTel E n B.params.reverse B.motives := by
  rw [motives_eq]
  exact nd_ty hD.ok.closed (Ξ := []) hD.pctx fun A hA => by obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA; exact mot_ty hD hf

/-- The parameters and motives as variables. -/
theorem alg_at {Ψ : Ctx} (h : CtxOK E n (Ψ ++ (B.motives.reverse ++ B.params.reverse))) :
    Alg E B n (Ψ ++ (B.motives.reverse ++ B.params.reverse)) (wk (B.fams.length + Ψ.length)) (fun j => .var (Ψ.length + (B.fams.length - 1 - j))) := by
  have hE := hD.ok.closed
  have h1 := (motives_ty hD).ctx hD.pctx
  have h2 := SubEq.wk hE h1
  have h3 := SubEq.wk hE h
  rw [List.length_reverse, motives_length] at h2
  have h4 := h2.cmp hE h3
  rw [wk_wk] at h4
  refine ⟨h4, fun j f hf => ?_⟩
  have h5 := var_ty hE h1 (j := j) (A := (mot B f).subst (wk j)) (by rw [motives_eq]; simp [nd, hf])
  have hj := (List.getElem?_eq_some_iff.1 hf).1
  rw [motives_length, subst_cmp, wk_wk, show j + (B.fams.length - j) = B.fams.length by omega] at h5
  have h6 := h5.subst hE h3
  rw [subst_cmp, wk_wk] at h6
  simpa only [Term.subst, wk, Nat.add_comm] using h6

theorem minors_ty : IsTel E n (B.motives.reverse ++ B.params.reverse) B.minors := by
  refine teleOK_of fun q A hA hq => ?_
  have h1 := hq.ctx ((motives_ty hD).ctx hD.pctx)
  have h2 := alg_at hD h1
  have hl : (B.minors.take q).reverse.length = q := by have := (List.getElem?_eq_some_iff.1 hA).1; simp; omega
  rw [hl] at h2
  simp only [Block.minors, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA
  obtain ⟨⟨j, f, c⟩, hm, rfl⟩ := hA
  obtain ⟨hf, hc⟩ := allCtors_mem (List.mem_of_getElem? hm)
  rw [minor_eq]
  exact minT_ty hD h2 hf hc

theorem prefix_ty : IsTel E n [] B.recPrefix := by
  unfold Block.recPrefix
  rw [List.append_assoc]
  exact IsTel.append.2 ⟨hD.params, by simpa using IsTel.append.2 ⟨motives_ty hD, minors_ty hD⟩⟩
end

theorem prefix_ctx : B.recPrefix.reverse = B.minors.reverse ++ (B.motives.reverse ++ B.params.reverse) := by simp [Block.recPrefix]

/-- The motives below the minor premises. -/
abbrev Cv (B : Block) (j : Nat) : Term := .var (B.minors.length + (B.fams.length - 1 - j))

theorem alg_pre {E : Sig} {n : Nat} (hD : Data E B n) : Alg E B n B.recPrefix.reverse (wk (B.fams.length + B.minors.length)) (Cv B) := by
  rw [prefix_ctx]
  have := alg_at hD ((minors_ty hD).ctx ((motives_ty hD).ctx hD.pctx))
  rwa [List.length_reverse] at this

/-- The minor premise `q` as a variable. -/
theorem minor_var {E : Sig} {n : Nat} (hD : Data E B n) {q j : Nat} {f : Family} {c : Ctor} (hq : B.allCtors[q]? = some (j, f, c)) :
    J E n B.recPrefix.reverse (.var (B.minors.length - 1 - q)) (.var (B.minors.length - 1 - q)) (minT B (wk (B.fams.length + B.minors.length)) (Cv B) j f c) := by
  have h := (minors_ty hD).ctx ((motives_ty hD).ctx hD.pctx)
  have h1 := var_ty hD.ok.closed h (j := q) (A := B.minor q j f c) (by simp [Block.minors, hq])
  have hl : q < B.minors.length := by have := (List.getElem?_eq_some_iff.1 hq).1; simpa [Block.minors] using this
  rw [← prefix_ctx, minor_eq, minT_subst, wk_wk, show B.fams.length + q + (B.minors.length - q) = B.fams.length + B.minors.length by omega] at h1
  rwa [show (fun j => (Term.var (q + (B.fams.length - 1 - j))).subst (wk (B.minors.length - q))) = Cv B from funext fun j => by
    simp only [Term.subst, wk, Cv]; congr 1; omega] at h1

/-- The type of a recursor before its levels are ordered. -/
def recTy (B : Block) (j : Nat) (f : Family) : Term := pis B.recPrefix (recT B (wk (B.fams.length + B.minors.length)) (Cv B) j f)

theorem recConst_get {j : Nat} {f : Family} (hf : B.fams[j]? = some f) : B.recConsts[j]? = some ⟨B.recName j, B.recUnivs, B.motiveFirst (recTy B j f)⟩ := by
  simp only [Block.recConsts, List.getElem?_mapIdx, hf, Option.map_some, Option.some.injEq, Const.mk.injEq, true_and]
  rw [recTy, recT, List.append_assoc, pis_append, tele_shift]
  congr 3
  · simp only [maj, subst_apps, lst_upn, subst_cmp, wk_upn, wk_wk, shift_wk]; rfl
  · simp only [Cv, Term.subst, wk]
    congr 1
    congr 1; omega

theorem recConst_eq {j : Nat} {f : Family} (hf : B.fams[j]? = some f) : (⟨B.recName j, B.recUnivs, B.motiveFirst (recTy B j f)⟩ : Const) ∈ B.recConsts :=
  List.mem_iff_getElem?.2 ⟨j, recConst_get hf⟩

theorem recConst_mem {c : Const} (h : c ∈ B.recConsts) : ∃ (j : Nat) (f : Family), B.fams[j]? = some f ∧ c = ⟨B.recName j, B.recUnivs, B.motiveFirst (recTy B j f)⟩ := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  obtain ⟨f, hf⟩ : ∃ f, B.fams[j]? = some f := by
    have := (List.getElem?_eq_some_iff.1 hj).1
    exact ⟨_, List.getElem?_eq_getElem (by simpa [Block.recConsts] using this)⟩
  refine ⟨j, f, hf, ?_⟩
  have h1 : B.recConsts[j]? = some ⟨B.recName j, B.recUnivs, B.motiveFirst (recTy B j f)⟩ := by
    simp only [Block.recConsts, List.getElem?_mapIdx, hf, Option.map_some, Option.some.injEq, Const.mk.injEq, true_and]
    rw [recTy, recT, List.append_assoc, pis_append, tele_shift]
    congr 3
    · simp only [maj, subst_apps, lst_upn, subst_cmp, wk_upn, wk_wk, shift_wk]; rfl
    · simp only [Cv, Term.subst, wk]
      congr 1
      congr 1; omega
  exact Option.some.inj (hj.symm.trans h1)

/-! ### Order of the level parameters -/

def mfl (u : Nat) : List Level := (List.range u).map (.param <| · + 1) ++ [.param 0]

theorem motiveFirst_eq {t : Term} : B.motiveFirst t = if B.largeElim then t.instL (mfl B.univs) else t := rfl

theorem mf_scoped {u : Nat} : ∀ l ∈ mfl u, l.Scoped (u + 1) := fun l hl => by
  rcases List.mem_append.1 hl with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h; exact Nat.succ_lt_succ (List.mem_range.1 hi)
  · cases List.mem_singleton.1 h; exact Nat.succ_pos _

theorem mf_fits {u M : Nat} : Fits M M (mfl u) := fits_param (Nat.le_refl _) fun l hl => by
  rcases List.mem_append.1 hl with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; exact ⟨_, rfl⟩
  · exact ⟨_, List.mem_singleton.1 h⟩

theorem mf_length {u : Nat} : (mfl u).length = u + 1 := by simp [mfl]

theorem _root_.Inj.J.first {E : Sig} (hE : SigOK E) {e e' A : Term} (h : J E B.recUnivs [] e e' A) : J E B.recUnivs [] (B.motiveFirst e) (B.motiveFirst e') (B.motiveFirst A) := by
  simp only [motiveFirst_eq]
  split
  · rename_i hl
    simp only [Block.recUnivs, hl, ite_true] at h ⊢
    exact J.lv (E := E) (k := E.M) (Γ := []) hE.closed hE.lev mf_length mf_scoped mf_scoped .rfl mf_fits trivial h
  · exact h

theorem mf_levels {u : Nat} : (mfl u).map (·.inst (.param u :: Level.params u)) = Level.params (u + 1) := by
  refine List.ext_getElem (by simp [mfl, Level.params]) fun i h h' => ?_
  have hi : i < u + 1 := by simpa [mfl] using h
  by_cases h1 : i < u
  · simp [mfl, Level.params, List.getElem_append, h1, Level.inst]
  · obtain rfl : i = u := by omega
    simp [mfl, Level.params, Level.inst]

theorem mf_inst {t : Term} (h : LScoped B.recUnivs t) : (B.motiveFirst t).instL B.recLevels = t := by
  rw [motiveFirst_eq, Block.recLevels]
  split
  · rename_i hl
    simp only [Block.recUnivs, hl, ite_true] at h
    rw [instL_instL (by rw [mf_length]; exact h), mf_levels, instL_params]
  · exact instL_params

theorem recLevels_ok : B.recLevels.length = B.recUnivs ∧ ∀ l ∈ B.recLevels, l.Scoped B.recUnivs := by
  unfold Block.recLevels Block.recUnivs
  split
  · refine ⟨by simp [Level.params], fun l hl => ?_⟩
    cases hl with
    | head => exact Nat.lt_succ_self _
    | tail _ hl => obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl; exact Nat.lt_succ_of_lt (List.mem_range.1 hi)
  · exact ⟨by simp [Level.params], scoped_params⟩

theorem recLevels_param : ∀ l ∈ B.recLevels, ∃ i, l = .param i := by
  have h : ∀ l ∈ Level.params B.univs, ∃ i, l = .param i := fun l hl => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl; exact ⟨_, rfl⟩
  unfold Block.recLevels; split
  · exact fun l hl => (List.mem_cons.1 hl).elim (fun h => ⟨_, h⟩) (h l)
  · exact h

/-! ### Stages (d) and (e) -/

theorem recTy_ty {E : Sig} (hD : Data E B B.recUnivs) {j : Nat} {f : Family} (hf : B.fams[j]? = some f) : ∃ l, J E B.recUnivs [] (recTy B j f) (recTy B j f) (.sort l) := by
  obtain ⟨l, h⟩ := recT_ty hD (alg_pre hD) hf
  exact IsTel.pis (prefix_ty hD) (by simpa using h)

theorem recs_typed_of {E : Sig} (hD : Data E B B.recUnivs) (hH : ∀ c ∈ B.recConsts, E.H.c c.name = E.M) : ∀ c ∈ B.recConsts, ConstTyped E c := fun c hc => by
  obtain ⟨j, f, hf, rfl⟩ := recConst_mem hc
  obtain ⟨l, h⟩ := recTy_ty hD hf
  have h1 := h.first hD.ok
  unfold ConstTyped
  rw [show E.H.c _ = E.M from hH _ hc]
  rw [motiveFirst_eq (t := .sort l)] at h1
  split at h1
  · exact ⟨_, h1⟩
  · exact ⟨_, h1⟩

/-- The recursor at the variables for parameters, motives and minor premises. -/
def recv (B : Block) (j : Nat) : Term := apps (.const (B.recName j) B.recLevels) (lst .var B.recPrefix.length)

theorem recv_ty {E : Sig} (hD : Data E B B.recUnivs) (hR : ∀ c ∈ B.recConsts, c ∈ E.consts) (hH : ∀ c ∈ B.recConsts, E.H.c c.name = E.M) {j : Nat} {f : Family} (hf : B.fams[j]? = some f) :
    J E B.recUnivs B.recPrefix.reverse (recv B j) (recv B j) (recT B (wk (B.fams.length + B.minors.length)) (Cv B) j f) := by
  have hE := hD.ok.closed
  have hc := recConst_eq hf
  obtain ⟨l, h0⟩ := recTy_ty hD hf
  have hw := h0.levels.1
  have hcl := (h0.free hE).1
  have h1 := J.cst (Γ := B.recPrefix.reverse) hD.ok (hR _ hc) (recs_typed_of hD hH _ hc) recLevels_ok.1 recLevels_ok.2 (fits_param (Nat.le_of_eq (hH _ hc)) recLevels_param)
  simp only [mf_inst hw] at h1
  have hΓ := (prefix_ty hD).ctx (Γ := []) trivial
  have h2 := apps_lst hE (Θ := []) (SubEq.id hE hΓ) (f := .const (B.recName j) B.recLevels) (B := recT B (wk (B.fams.length + B.minors.length)) (Cv B) j f) (by
    rw [show pis B.recPrefix _ = recTy B j f from rfl, Below.closed hcl]; simpa using h1)
  rw [subst_var] at h2
  simpa [recv] using h2

theorem prefix_length : B.recPrefix.length = B.params.length + (B.fams.length + B.minors.length) := by simp [Block.recPrefix, motives_length]

theorem recApp_eq {j e : Nat} {as : List Term} : apps (.const (B.recName j) B.recLevels) (vars (B.params.length + (B.fams.length + B.minors.length)) e ++ as) =
    apps ((recv B j).subst (wk e)) as := by
  rw [apps_append, recv, subst_apps, lst_wk, prefix_length]; rfl

/-- The left side of an equation: a variable, a projection, or a constant with as many arguments as its type has binders. -/
inductive Shape (cs : List Const) (l : Term) : Prop
  | var (i : Nat) : l = .var i → Shape cs l
  | proj (S : Name) (i : Nat) (s : Term) : l = .proj S i s → Shape cs l
  | const (c : Const) (ls : List Level) (ts : List Term) (Ξ : Tele) (S : Term) : c ∈ cs → l = apps (.const c.name ls) ts → c.type = pis Ξ S → Ξ.length = ts.length → Shape cs l

theorem Shape.mono {cs cs' : List Const} (h : ∀ c ∈ cs, c ∈ cs') {l : Term} : Shape cs l → Shape cs' l
  | .var i e => .var i e
  | .proj S i s e => .proj S i s e
  | .const c ls ts Ξ S hc e1 e2 e3 => .const c ls ts Ξ S (h c hc) e1 e2 e3

/-- Both sides of an equation have one type under one telescope. -/
structure Sides (E : Sig) (q : Eqn) (Θ : Tele) (l r R : Term) : Prop where
  lhs : q.lhs = lams Θ l
  rhs : q.rhs = lams Θ r
  tele : IsTel E q.univs [] Θ
  ty : ∃ a, J E q.univs Θ.reverse R R (.sort a)
  left : J E q.univs Θ.reverse l l R
  right : J E q.univs Θ.reverse r r R
  shape : Shape E.consts l

def EqnTele (E : Sig) (q : Eqn) : Prop := ∃ Θ l r R, Sides E q Θ l r R

theorem EqnTele.typed {E : Sig} (hE : ClosedEnv E) {q : Eqn} (h : EqnTele E q) : ∃ A a, J E q.univs [] A A (.sort a) ∧ J E q.univs [] q.lhs q.lhs A ∧ J E q.univs [] q.rhs q.rhs A := by
  obtain ⟨Θ, l, r, R, h⟩ := h
  obtain ⟨a, h0⟩ := h.ty
  obtain ⟨b, h1⟩ := IsTel.pis (Γ := []) h.tele (by simpa using h0)
  exact ⟨pis Θ R, b, h1, by rw [h.lhs]; exact lams_ty h.tele ⟨a, by simpa using h0⟩ (by simpa using h.left), by rw [h.rhs]; exact lams_ty h.tele ⟨a, by simpa using h0⟩ (by simpa using h.right)⟩

theorem Sides.mono {E E' : Sig} (hs : E.Le E') {q : Eqn} {Θ : Tele} {l r R : Term} (h : Sides E q Θ l r R) : Sides E' q Θ l r R :=
  ⟨h.lhs, h.rhs, h.tele.mono hs, h.ty.imp fun _ h => h.mono hs, h.left.mono hs, h.right.mono hs, h.shape.mono hs.consts⟩

theorem EqnTele.mono {E E' : Sig} (hs : E.Le E') {q : Eqn} : EqnTele E q → EqnTele E' q :=
  fun ⟨Θ, l, r, R, h⟩ => ⟨Θ, l, r, R, h.mono hs⟩

/-- An equation of terms with the motive level last, after the levels are ordered. -/
theorem first_tele {E : Sig} (hE : SigOK E) {Θ : Tele} {l r R : Term} {a : Level} (h : IsTel E B.recUnivs [] Θ) (hR : J E B.recUnivs Θ.reverse R R (.sort a)) (hl : J E B.recUnivs Θ.reverse l l R)
    (hr : J E B.recUnivs Θ.reverse r r R)
    (hc : ∃ c ∈ E.consts, ∃ ls ts Ξ S, l = apps (.const c.name ls) ts ∧ c.type = B.motiveFirst (pis Ξ S) ∧ Ξ.length = ts.length) :
    EqnTele E ⟨B.recUnivs, B.motiveFirst (lams Θ l), B.motiveFirst (lams Θ r)⟩ := by
  obtain ⟨c, hc, us, ts, Ξ, S, rfl, h3, h4⟩ := hc
  simp only [motiveFirst_eq] at h3 ⊢
  split
  · rename_i hl'
    simp only [Block.recUnivs, hl', ite_true] at h hl hr hR h3 ⊢
    have hΓ : CtxOK E (B.univs + 1) Θ.reverse := by have := h.ctx (Γ := []) trivial; rwa [List.append_nil] at this
    have mv {e A : Term} (h : J E (B.univs + 1) Θ.reverse e e A) := J.lv (E := E) (k := E.M) hE.closed hE.lev mf_length mf_scoped mf_scoped .rfl mf_fits hΓ h
    exact ⟨Θ.map fun t => t.instL (mfl B.univs), (apps (.const c.name us) ts).instL (mfl B.univs), r.instL (mfl B.univs), R.instL (mfl B.univs), lams_instL, lams_instL,
      (IsTel.instL (k := E.M) hE.closed hE.lev mf_length mf_scoped mf_scoped .rfl mf_fits h .nil).1.tel,
      ⟨_, by rw [← List.map_reverse]; exact mv hR⟩, by rw [← List.map_reverse]; exact mv hl, by rw [← List.map_reverse]; exact mv hr,
      .const c (us.map (·.inst (mfl B.univs))) (ts.map (·.instL (mfl B.univs))) (Ξ.map (·.instL (mfl B.univs))) (S.instL (mfl B.univs)) hc (by rw [instL_apps]; rfl) (by rw [h3, pis_instL]) (by simpa using h4)⟩
  · rename_i hl'
    simp only [hl'] at h3
    exact ⟨Θ, _, r, R, rfl, rfl, h, ⟨_, hR⟩, hl, hr, .const c us ts Ξ S hc rfl h3 h4⟩

theorem iota_typed_of {E : Sig} (hD : Data E B B.recUnivs) (hR : ∀ c ∈ B.recConsts, c ∈ E.consts) (hH : ∀ c ∈ B.recConsts, E.H.c c.name = E.M) : ∀ q ∈ B.iotaEqns, EqnTele E q := fun e he => by
  have hE := hD.ok.closed
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 he
  simp only [Block.iotaEqns, List.getElem?_mapIdx, Option.map_eq_some_iff] at hq
  obtain ⟨⟨j, f, c⟩, hq, rfl⟩ := hq
  obtain ⟨hf, hc⟩ := allCtors_mem (List.mem_of_getElem? hq)
  have hA := alg_pre hD
  obtain ⟨h1, h2⟩ := iota_ty hD hA hf hc (fun j f hf => recv_ty hD hR hH hf) (minor_var hD hq)
  have hΘ : IsTel E B.recUnivs [] (B.recPrefix ++ Tele.shift (B.types c) (B.fams.length + B.minors.length) 0) := by
    rw [tele_shift]
    exact IsTel.append.2 ⟨prefix_ty hD, by simpa using (hA.par.upn hE (hD.ctor j f hf c hc).1.tele).1⟩
  have hctx : (B.recPrefix ++ Tele.shift (B.types c) (B.fams.length + B.minors.length) 0).reverse ++ [] =
      (telS (wk (B.fams.length + B.minors.length)) (B.types c)).reverse ++ B.recPrefix.reverse := by rw [tele_shift]; simp
  rw [List.append_nil] at hctx
  refine first_tele hD.ok hΘ (R := res B (wk (B.fams.length + B.minors.length)) (Cv B) j f c) (by rw [hctx]; exact res_ty hD hA hf hc) ?_ ?_ ?_
  · rw [hctx]
    simp only [recApp_eq]
    have e1 : c.indices.map (·.shift (B.fams.length + B.minors.length) c.fields.length) = c.indices.map (·.subst (upn c.fields.length (wk (B.fams.length + B.minors.length)))) :=
      List.map_congr_left fun a _ => shift_upn
    rw [e1, shift_wk, ← wk_wk (a := B.fams.length + B.minors.length), ← subst_cmp]
    exact h1
  · rw [hctx]
    simp only [recApp_eq]
    have e2 : c.recs.map (ihv (wk (B.fams.length + B.minors.length)) (recv B) c.fields.length) = c.recs.map fun x =>
        lams (x.2.1.mapIdx fun e => Block.move (B.fams.length + B.minors.length) c.fields.length x.1 0 e) (apps ((recv B x.2.2.1).subst (wk (x.2.1.length + c.fields.length)))
          (x.2.2.2.map (Block.move (B.fams.length + B.minors.length) c.fields.length x.1 0 x.2.1.length) ++ [apps (.var (x.2.1.length + (c.fields.length - 1 - x.1))) (vars x.2.1.length 0)])) := by
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨p, γ, j', is⟩ := x
      have hp : p ≤ c.fields.length := Nat.le_of_lt (recs_lt' hx)
      simp only [ihv]
      rw [tele_move hp, wk_zero, cmp_var, Nat.add_comm c.fields.length γ.length]
      congr 3
      exact List.map_congr_left fun a _ => by rw [move_eq hp, wk_zero, cmp_var]
    rw [e2, Term.subst, wk, Nat.add_comm (B.minors.length - 1 - q)] at h2
    exact h2
  · refine ⟨_, hR _ (recConst_eq hf), B.recLevels, _, B.recPrefix ++ (telS (wk (B.fams.length + B.minors.length)) f.indices ++
      [(maj B f).subst (upn f.indices.length (wk (B.fams.length + B.minors.length)))]), _, rfl, congrArg B.motiveFirst pis_append.symm, ?_⟩
    have := (hD.ctor j f hf c hc).1.args.length.1
    simp only [List.length_append, prefix_length, telS_length, vars, this, List.length_map, List.length_reverse, List.length_range, List.length_singleton]

section
variable {E : Env} {S : Sig} {t : Nat} (hB : BlockJ E S t B) (hG₁ : Good (E₁ S B)) (hN : ((E₁ S B).consts.map (·.name)).Nodup)
include hB hG₁ hN

/-- (d) -/
theorem recs_typed : ∀ c ∈ B.recConsts, ConstTyped (E₂ S B) c := recs_typed_of (data₂ hB hG₁ hN) fun c h => hB.key c (List.mem_append_right _ h)

theorem wf₃ : SigOK (E₃ S B) := ok_axs (wf₂ hB hG₁) (recs_typed hB hG₁ hN)

/-- (e) for the computation rules, over the constants of the block alone. -/
theorem iota_typed : ∀ q ∈ B.iotaEqns, EqnTele (E₃ S B) q :=
  iota_typed_of ((data₂ hB hG₁ hN).mono le_axs (wf₃ hB hG₁ hN)) (fun _ h => List.mem_append_left _ h) fun c h => hB.key c (List.mem_append_right _ h)
end
end TE
