module

public import Soulgem.Rules.TRecE

/-! The parts of a block as data for the values. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE
open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits blockKey)

theorem pj_mem {B : Block} {p : Projection} (hp : p ∈ B.projections) : ∃ f ∈ B.own, f.hasProj ∧ ∃ c ∈ f.ctors, ∃ i A, (B.types c)[i]? = some A ∧ p = pj B f c i A := by
  rw [projections_eq] at hp
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  split at hp
  · cases hp
  · rename_i hh
    obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    simp only [pjs, List.getElem?_mapIdx, Option.map_eq_some_iff] at hi
    obtain ⟨A, hA, rfl⟩ := hi
    exact ⟨f, hf, by simpa using hh, c, hc, i, A, hA, rfl⟩

theorem pj_const {d : Decl} {p : Projection} (hp : p ∈ d.projections) : p.typeName ∈ d.consts.map (·.name) := by
  cases d <;> first | cases hp; done | skip
  rename_i B
  obtain ⟨f, hf, _, c, _, i, A, _, rfl⟩ := pj_mem hp
  exact List.mem_map.2 ⟨⟨f.name, B.univs, pis B.params (B.famType f)⟩, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩)), rfl⟩

variable {H : Name → Nat}

theorem names_env {S : Sig} {E : Env} {B : Block} (hS : S.consts = E.consts) (h : ((Env.consts (.induct B :: E)).map (·.name)).Nodup) :
    ((E₁ S B).consts.map (·.name)).Nodup ∧ ((E₂ S B).consts.map (·.name)).Nodup ∧ ((E₃ S B).consts.map (·.name)).Nodup := by
  have h3 : ((E₃ S B).consts.map (·.name)).Nodup := by
    refine (List.Perm.map _ ?_).nodup_iff.1 h
    show ((B.typeConsts ++ B.ctorConsts ++ B.recConsts) ++ E.consts).Perm (B.recConsts ++ (B.ctorConsts ++ (B.typeConsts ++ S.consts)))
    rw [hS]
    have a1 := List.perm_append_comm (l₁ := B.typeConsts ++ B.ctorConsts) (l₂ := B.recConsts)
    have a2 := List.perm_append_comm (l₁ := B.typeConsts) (l₂ := B.ctorConsts)
    have a3 := (a1.trans (a2.append_left _)).append_right E.consts
    simpa only [List.append_assoc] using a3
  have h2 : ((E₂ S B).consts.map (·.name)).Nodup := h3.sublist ((List.sublist_append_right _ _).map _)
  exact ⟨h2.sublist ((List.sublist_append_right _ _).map _), h2, h3⟩

section
variable {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : Blk H E B t Con) {Ω : Sig} (hΩ : SigOK Ω) (hle : (bsg H (.induct B :: E) B).Le Ω)
include hB hΩ hle

theorem fullΩ {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) {c : Ctor} (hc : c ∈ f.ctors) : Full Ω B f c :=
  (full₀ hB.bj hB.g₁ hB.n₁ hf hp hc).mono ((le_F₁ hB).trans hle) hΩ

/-- The equation of a projection, opened. -/
theorem pj_open {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) {c : Ctor} (hc : c ∈ f.ctors) {i : Nat} {A : Term} (hA : (B.types c)[i]? = some A) :
    J Ω B.univs ((B.types c).reverse ++ B.params.reverse) (.proj f.name i (mkv B f c)) (.var (c.fields.length - 1 - i)) (A.subst (wk (c.fields.length - i))) := by
  have hF := fullΩ hB hΩ hle hf hp hc
  have hi : i < c.fields.length := types_length (B := B) ▸ (List.getElem?_eq_some_iff.1 hA).1
  have hq : ∀ j, j < c.fields.length → pjEqn B f c j ∈ Ω.eqns := fun j hj => hle.eqn _ (by
    refine List.mem_append_left E.eqns (List.mem_append_left _ (List.mem_append_right _ ?_))
    rw [projEqns_eq]
    exact List.mem_flatMap.2 ⟨f, hf, by simp only [hp, Bool.not_true]; exact List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩⟩)
  obtain ⟨A', h1, h2, h3, h4⟩ := pjEqn_typed hF i hi fun j hj => hq j (by omega)
  cases hA.symm.trans h1
  exact eqn_open hF hi h2 (hq i hi) hA h3 h4
end
end TE

namespace Inj
open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits blockKey)

variable {H : Name → Nat} {M : Nat}

/-- Constants with fresh names and types over the signature. -/
theorem new_of {E : Sig} {cs : List Const} (hn : ((TE.axs cs E).consts.map (·.name)).Nodup) (hc : ∀ c ∈ cs, TE.ConstTyped E c) : New E cs where
  new c h := fun ⟨d, h1, h2⟩ => by
    have h3 : (cs ++ E.consts).map (·.name) = cs.map (·.name) ++ E.consts.map (·.name) := List.map_append
    have h4 := (List.nodup_append.1 (h3 ▸ hn)).2.2
    exact h4 _ (List.mem_map_of_mem h) _ (List.mem_map_of_mem h1) h2.symm
  uniq c h d h' e := TE.name_inj' hn (List.mem_append_left _ h) (List.mem_append_left _ h') e
  ty c h := (hc c h).imp fun _ h => h

section
variable {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : TE.Blk H E B t Con) {Ω : Sig} (hΩ : SigOK Ω) (hle : (TE.sg H M (.induct B :: E)).Le Ω)
include hB hΩ hle

theorem projs_mem {f : Family} (hf : f ∈ B.own) : ∀ p ∈ (tyD H B f).projs, p ∈ Ω.projections := fun p hp => by
  by_cases h : f.hasProj
  · obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 (hB.bj.proj f hf h).1
    rw [projs_pjs (hB.bj.own f hf) h hc] at hp
    refine hle.proj _ (List.mem_append_left E.projections ?_)
    show p ∈ B.projections
    rw [TE.projections_eq]
    exact List.mem_flatMap.2 ⟨f, hf, by simp only [h, Bool.not_true]; exact List.mem_flatMap.2 ⟨c, hc ▸ .head _, hp⟩⟩
  · simp [TyD.projs, tyD, h] at hp

theorem prjEq {f : Family} (hf : f ∈ B.own) {c : Ctor} (hc : c ∈ f.ctors) : PrjEq Ω (ctD H B f c) := fun Fs j A hF hA => by
  have hp : f.hasProj := tyD_proj (H := H) (B := B) (by have h : (tyD H B f).fields = _ := hF; rw [h]; rfl)
  obtain ⟨_, c', hc', rfl⟩ := tyD_fields (hB.bj.proj f hf hp).1 hF
  have e : Ω.H.c (ctD H B f c).name = H (blockKey B) + 2 := by rw [← hle.ht]; exact congrArg (· + 2) (hB.lvl.con hf hc)
  rw [hc'] at hc; cases List.mem_singleton.1 hc
  have h1 := (TE.pj_open hB hΩ.at (to_Ω hB hle) hf hp (hc' ▸ .head _) hA)
  have e1 : (ctD H B f c).tele.reverse = (B.types c).reverse ++ B.params.reverse := List.reverse_append
  have e2 : apps (.const c.name (Level.params B.univs)) (vars (ctD H B f c).tele.length 0) = TE.mkv B f c := by
    have : (ctD H B f c).tele.length = B.params.length + c.fields.length := by simp [CtD.tele, ctD, tyD, TE.types_length]
    rw [this, TE.mkv, TE.own_at (hB.bj.own f hf), TE.shift_wk, subst_apps, TE.lst_subst, ← apps_append]
    exact congrArg (apps _) (TE.lst_add (τ := .var))
  rw [e, e1, TE.types_length, TE.shift_wk]
  show J _ _ _ (.proj f.name j (apps (.const c.name (Level.params B.univs)) (vars (ctD H B f c).tele.length 0))) _ _
  rw [e2]; exact h1
end

open Classical in
/-- The recursor of a family, with a chosen place for its type. -/
noncomputable def recPart (H : Name → Nat) (E : Env) (B : Block) (j : Nat) (f : Family) : RecD :=
  if h : ∃ x : List Level × List Term × Block × Family, TE.Host H E B f x.1 x.2.1 x.2.2.1 x.2.2.2 then recD H B j f h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
  else recD H B j f [] [] B f

noncomputable def blockParts (H : Name → Nat) (E : Env) (B : Block) : Parts where
  types := B.own.map (tyD H B)
  ctors := B.own.flatMap fun f => f.ctors.map (ctD H B f)
  recs := B.fams.mapIdx (recPart H E B)
  projs := B.projections
  eqns := B.iotaEqns ++ B.projEqns ++ B.etaEqns

/-- The constructors of earlier blocks. -/
def OldC (H : Name → Nat) (E : Env) (C : CtD) : Prop := ∃ B, .induct B ∈ E ∧ ∃ f ∈ B.own, ∃ c ∈ f.ctors, C = ctD H B f c

section
variable {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : TE.Blk H E B t Con)
include hB

theorem recPart_host {j : Nat} {f : Family} (hf : B.fams[j]? = some f) : ∃ ls Ds B₀ g, TE.Host H E B f ls Ds B₀ g ∧ recPart H E B j f = recD H B j f ls Ds B₀ g := by
  have h : ∃ x : List Level × List Term × Block × Family, TE.Host H E B f x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    obtain ⟨a, b, c, d, h⟩ := TE.host hB (List.mem_of_getElem? hf); exact ⟨(a, b, c, d), h⟩
  exact ⟨_, _, _, _, h.choose_spec, dite_eq_left h⟩

theorem parts_types : (blockParts H E B).types.map TyD.const = B.typeConsts := by
  simp only [blockParts, Block.typeConsts, List.map_map]; exact List.map_congr_left fun f _ => tyD_const

theorem parts_ctors : (blockParts H E B).ctors.map Parts.ctC = B.ctorConsts := by
  simp only [blockParts, Block.ctorConsts, List.flatMap_def, List.map_flatten, List.map_map]
  refine congrArg _ (List.map_congr_left fun f hf => ?_)
  simp only [Function.comp, List.map_map]
  exact List.map_congr_left fun c _ => ctC_eq (hB.bj.own f hf)

theorem parts_recs : (blockParts H E B).recs.map Parts.recC = B.recConsts := by
  refine List.ext_getElem? fun j => ?_
  simp only [blockParts, List.getElem?_map, List.getElem?_mapIdx]
  cases hf : B.fams[j]? with
  | none => simp [Block.recConsts, hf]
  | some f =>
    rw [TE.recConst_get hf]
    obtain ⟨ls, Ds, B₀, g, h, e⟩ := recPart_host hB hf
    simp only [Option.map_some, e]
    refine congrArg some (congrArg (Const.mk _ _) ?_)
    show pis (recD H B j f ls Ds B₀ g).tele _ = _
    rw [recD_tele h, TE.recTy_eq, TE.mL_first, pis_instL]; rfl

/-! ### Equations -/

theorem iota_shape {e : Eqn} (he : e ∈ B.iotaEqns) : ∃ j f, B.fams[j]? = some f ∧ ∀ ls Ds B₀ g, TE.Host H E B f ls Ds B₀ g →
    ∃ r ∈ (recD H B j f ls Ds B₀ g).rules, e = r.eqn (recD H B j f ls Ds B₀ g) := by
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 he
  have hl : B.iotaEqns.length = B.allCtors.length := by simp [Block.iotaEqns]
  obtain ⟨⟨j, f, c⟩, h1⟩ : ∃ x, B.allCtors[q]? = some x := ⟨_, List.getElem?_eq_getElem (hl ▸ (List.getElem?_eq_some_iff.1 hq).1)⟩
  cases hq.symm.trans (TE.iota_get h1)
  obtain ⟨hf, hc⟩ := TE.allCtors_mem (List.mem_of_getElem? h1)
  refine ⟨j, f, hf, fun ls Ds B₀ g h => ?_⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  have h3 := List.getElem?_eq_getElem (l := g.ctors) (h.clen ▸ (List.getElem?_eq_some_iff.1 hi).1)
  exact ⟨_, (rules_mem hB hf h).2 ⟨q, i, c, _, h1, hi, h3, rfl⟩, (ruleD_eqn h hi h3).1.symm⟩

theorem fields_some {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) : (tyD H B f).fields.isSome := by
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 (hB.bj.proj f hf hp).1
  simp [tyD, hp, hc]

theorem con_vars {f : Family} (hf : f ∈ B.own) {c : Ctor} : apps (.const c.name (Level.params B.univs)) (vars (ctD H B f c).tele.length 0) = TE.mkv B f c := by
  have : (ctD H B f c).tele.length = B.params.length + c.fields.length := by simp [CtD.tele, ctD, tyD, TE.types_length]
  rw [this, TE.mkv, TE.own_at (hB.bj.own f hf), TE.shift_wk, subst_apps, TE.lst_subst, ← apps_append]
  exact congrArg (apps _) (TE.lst_add (τ := .var))

theorem proj_shape {e : Eqn} (he : e ∈ B.projEqns) : ∃ f ∈ B.own, f.hasProj ∧ ∃ c ∈ f.ctors, ∃ i, i < (ctD H B f c).fields.length ∧ e = (ctD H B f c).prjEqn i := by
  rw [TE.projEqns_eq] at he
  obtain ⟨f, hf, he⟩ := List.mem_flatMap.1 he
  split at he
  · cases he
  rename_i hh
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have hl : (ctD H B f c).fields.length = c.fields.length := TE.types_length
  refine ⟨f, hf, by simpa using hh, c, hc, i, hl ▸ List.mem_range.1 hi, ?_⟩
  rw [CtD.prjEqn, hl]
  show _ = Eqn.mk _ (lams _ (.proj _ _ (apps (.const c.name (Level.params B.univs)) (vars (ctD H B f c).tele.length 0)))) _
  rw [con_vars hB hf]; rfl

theorem eta_shape {e : Eqn} (he : e ∈ B.etaEqns) : ∃ f ∈ B.own, f.hasProj ∧ ∃ c ∈ f.ctors, e = (ctD H B f c).etaEqn := by
  rw [TE.etaEqns_eq] at he
  obtain ⟨f, hf, he⟩ := List.mem_flatMap.1 he
  split at he
  · cases he
  rename_i hh
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  refine ⟨f, hf, (hB.bj.eta f hf (by simpa using hh)).1, c, hc, ?_⟩
  have h0 := hB.bj.own f hf
  have hl : (ctD H B f c).fields.length = c.fields.length := TE.types_length
  rw [CtD.etaEqn, CtD.etaR, hl]
  show _ = Eqn.mk _ (lams (B.params ++ [(tyD H B f).over (Level.params B.univs)]) _) (lams (B.params ++ [(tyD H B f).over (Level.params B.univs)]) _)
  rw [over_at h0, TE.etaEqn, TE.own_at h0 (c := c.name), TE.shift_wk, subst_apps, TE.lst_subst, ← apps_append]
  rfl

/-- The projections of an element as arguments of the constructor. -/
theorem eta_args {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) {c : Ctor} (hc : c ∈ f.ctors) :
    let C := ctD H B f c
    let F := TE.F₀ (TE.bsg H E B) B
    IsTel F C.T.univs [] (C.T.params ++ [C.T.over (Level.params C.T.univs)]) ∧
      Args F C.T.univs (C.T.over (Level.params C.T.univs) :: C.T.params.reverse) (fun i => .var (i + (C.T.params.length + 1))) C.tele (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) C.fields.length) (vars C.T.params.length 1 ++ prjs C.T.name (.var 0) C.fields.length) := by
  have hF := TE.full₀ hB.bj hB.g₁ hB.n₁ hf hp hc
  have hE := hF.wf.closed
  show IsTel _ B.univs [] (B.params ++ [(tyD H B f).over (Level.params B.univs)]) ∧ Args _ B.univs ((tyD H B f).over (Level.params B.univs) :: B.params.reverse) (fun i => .var (i + (B.params.length + 1))) (B.params ++ B.types c) (vars B.params.length 1 ++ prjs f.name (.var 0) (B.types c).length) (vars B.params.length 1 ++ prjs f.name (.var 0) (B.types c).length)
  rw [over_at (hB.bj.own f hf)]
  refine ⟨hF.dom, ?_⟩
  have hΓ : CtxOK (TE.F₀ (TE.bsg H E B) B) B.univs (f.at B f.name :: B.params.reverse) := ⟨⟨_, hF.ty⟩, hF.pctx⟩
  have hw := SubEq.wk hE (Δ := [f.at B f.name]) (Γ := B.params.reverse) hΓ
  have hv := (SubEq.id hE hΓ).left 0 _ rfl
  rw [LeanRules.Term.subst_var, TE.shift_wk] at hv
  have h2 := TE.prs_args hF.toStruct (Nat.le_refl _) hF.below hw hv
  rw [List.take_of_length_le (by rw [TE.types_length]; exact Nat.le_refl _)] at h2
  have h1 := SubEq.args (Δ := B.params) (Θ := []) (τ := wk 1) (by simpa using hw)
  have h3 := h1.append (by rw [pushes_lst]; exact h2)
  rw [TE.types_length]
  have e : (fun i => wk 1 (i + B.params.length)) = fun i => Term.var (i + (B.params.length + 1)) := funext fun i => congrArg Term.var (by omega)
  rw [e] at h3; exact h3

/-! ### The signatures -/

theorem same_axs {F : Sig} {G : Sig} (h : F.Same G) {cs : List Const} : (TE.axs cs F).Same (G.add cs) :=
  ⟨⟨fun c hc => List.mem_append.2 ((List.mem_append.1 hc).symm.imp_left (h.1.consts c)), h.1.eqns, h.1.projections, h.1.prf, h.1.ht, h.1.bud⟩,
   ⟨fun c hc => List.mem_append.2 ((List.mem_append.1 hc).symm.imp_right (h.2.consts c)), h.2.eqns, h.2.projections, h.2.prf, h.2.ht, h.2.bud⟩⟩

theorem same₁ : (TE.E₁ (TE.sg H M E) B).Same ((blockParts H E B).s₁ (TE.sg H M E)) := by unfold Parts.s₁; rw [parts_types hB]; exact same_axs hB ⟨.refl, .refl⟩
theorem same₂ : (TE.E₂ (TE.sg H M E) B).Same ((blockParts H E B).s₂ (TE.sg H M E)) := by unfold Parts.s₂; rw [parts_ctors hB]; exact same_axs hB (same₁ hB)
theorem same₃ : (TE.E₃ (TE.sg H M E) B).Same ((blockParts H E B).s₃ (TE.sg H M E)) := by unfold Parts.s₃; rw [parts_recs hB]; exact same_axs hB (same₂ hB)
theorem same₄ : (TE.F₀ (TE.sg H M E) B).Same ((blockParts H E B).s₄ (TE.sg H M E)) :=
  have h := same₃ hB
  ⟨⟨h.1.consts, h.1.eqns, fun p hp => List.mem_append.2 ((List.mem_append.1 hp).symm.imp_left (h.1.projections p)), h.1.prf, h.1.ht, h.1.bud⟩,
   ⟨h.2.consts, h.2.eqns, fun p hp => List.mem_append.2 ((List.mem_append.1 hp).symm.imp_right (h.2.projections p)), h.2.prf, h.2.ht, h.2.bud⟩⟩
theorem same₅ : (TE.sg H M (.induct B :: E)).Same ((blockParts H E B).s₅ (TE.sg H M E)) := by
  have h := same₄ (M := M) hB
  have h' := TE.same_F (H := H) (M := M) hB.bj
  exact ⟨h'.2.trans ⟨h.1.consts, fun p hp => List.mem_append.2 ((List.mem_append.1 hp).symm.imp_left (h.1.eqns p)), h.1.projections, h.1.prf, h.1.ht, h.1.bud⟩,
   Sig.Le.trans (E' := TE.F₁ (TE.sg H M E) B) ⟨h.2.consts, fun p hp => List.mem_append.2 ((List.mem_append.1 hp).symm.imp_right (h.2.eqns p)), h.2.projections, h.2.prf, h.2.ht, h.2.bud⟩ h'.1⟩
end

section
variable {E : Env} {B : Block} {t : Nat} {Con : TyD → Prop} (hB : TE.Blk H E B t Con) {Ω : Sig} (hΩ : SigOK Ω) (hM : Ω.M = M)

section
include hB
theorem le₁ : (TE.E₁ (TE.sg H M E) B).Le (TE.sg H M (.induct B :: E)) := (TE.le_axs.trans (TE.le_axs.trans (TE.le_addPj.trans TE.le_addEq))).trans (TE.same_F hB.bj).1
theorem le₂ : (TE.E₂ (TE.sg H M E) B).Le (TE.sg H M (.induct B :: E)) := (TE.le_axs.trans (TE.le_addPj.trans TE.le_addEq)).trans (TE.same_F hB.bj).1
theorem ok₁ : SigOK (TE.E₁ (TE.sg H M E) B) := hB.g₁.ok.at (M := M)
end

include hΩ hM

theorem ctIn {E : Env} (hE : TE.Steps H E) (hle : (TE.sg H M E).Le Ω) {C : CtD} (h : OldC H E C) : CtIn Ω (TE.sg H M E) C := by
  obtain ⟨B, hB, f, hf, c, hc, rfl⟩ := h
  obtain ⟨E', t, Con, hb, h1⟩ := hE.mem hB
  have h2 := (h1 M).trans hle
  refine ⟨⟨_, ok₁ (M := M) hb, (le₁ hb).trans (h1 M), hM.symm, tyOK hb.lvl hb.bj hb.g₁ hb.n₁ hf, ctOK hb.lvl hb.bj hb.g₁ hf hc⟩, ?_, projs_mem hb hΩ h2 hf, prjEq hb hΩ h2 hf hc⟩
  rw [ctC_eq (hb.bj.own f hf)]
  exact ((le₂ hb).trans (h1 M)).const _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨c, hc, rfl⟩⟩))

include hB
/-- The typed facts about a block. -/
theorem parts_ok (hle : (TE.sg H M (.induct B :: E)).Le Ω) :
    (blockParts H E B).OK (TE.sg H M E) (TE.E₁ (TE.sg H M E) B) (TE.E₂ (TE.sg H M E) B) (TE.E₃ (TE.sg H M E) B) (TE.F₀ (TE.sg H M E) B) Ω (OldC H E) := by
  obtain ⟨n1, n2, n3⟩ := TE.names_env (S := TE.sg H M E) rfl hB.nd
  have t1 := TE.types_typed hB.bj
  have t2 := TE.ctors_typed hB.bj hB.g₁
  have t3 := TE.recs_typed hB.bj hB.g₁ hB.n₁
  have uq {α : Type} {xs : List α} {g : α → Const} {F : Sig} {cs : List Const} (hn : ((TE.axs cs F).consts.map (·.name)).Nodup) (e : xs.map g = cs) : ∀ a ∈ xs, ∀ b ∈ xs, (g a).name = (g b).name → a = b := by
    subst e
    have : (xs.map fun a => (g a).name).Nodup := by
      have h1 : ((xs.map g ++ F.consts).map (·.name)).Nodup := hn
      rw [List.map_append, List.map_map] at h1; exact (List.nodup_append.1 h1).1
    exact fun a ha b hb e => TE.name_inj' this ha hb e
  have hct {f : Family} (hf : f ∈ B.own) {c : Ctor} (hc : c ∈ f.ctors) : ctD H B f c ∈ (blockParts H E B).ctors := List.mem_flatMap.2 ⟨f, hf, List.mem_map_of_mem hc⟩
  have hqk {q : Eqn} (hq : q ∈ B.iotaEqns ++ B.projEqns ++ B.etaEqns) {f : Family} (hf : f ∈ B.own) {c : Ctor} (hc : c ∈ f.ctors) : ∀ j, Ω.H.q q j → j = Ω.H.c (ctD H B f c).name := fun j hj => by
    rw [← hle.ht] at hj ⊢
    exact Eq.trans hj ((congrArg (· + 2) (hB.lvl.eqn hq)).trans (congrArg (· + 2) (hB.lvl.con hf hc)).symm)
  constructor
  case sig => exact hB.typed.at M
  case bud => exact hM.symm
  case sig₁ => exact hΩ
  case sig₄ => exact (TE.wf_F₀ hB.bj hB.g₁ hB.n₁).at (M := M)
  case le => exact (same₅ hB).2.trans hle
  case new₁ => rw [parts_types hB]; exact new_of n1 t1
  case new₂ => rw [parts_ctors hB]; exact new_of n2 t2
  case new₃ => rw [parts_recs hB]; exact new_of n3 t3
  case utypes => exact uq n1 (parts_types hB)
  case uctors => exact uq n2 (parts_ctors hB)
  case urecs => exact uq n3 (parts_recs hB)
  case types =>
    intro T h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
    exact ⟨tyOK hB.lvl hB.bj hB.g₁ hB.n₁ hf, projs_mem hB hΩ hle hf⟩
  case ctors =>
    intro C h
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.1 h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact ⟨List.mem_map_of_mem hf, ctOK hB.lvl hB.bj hB.g₁ hf hc, prjEq hB hΩ hle hf hc⟩
  case old => exact fun C h => ctIn hΩ hM hB.steps (TE.le_cons.trans hle) h
  case recs =>
    intro E₀ n S v R h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
    simp only [blockParts, List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
    obtain ⟨f, hf, rfl⟩ := hj
    obtain ⟨ls, Ds, B₀, g, h, e⟩ := recPart_host hB hf
    rw [e]; exact recOK hB hf h hΩ hle
  case projs =>
    intro p hp
    obtain ⟨f, hf, hh, c, hc, i, A, hA, rfl⟩ := TE.pj_mem hp
    refine ⟨_, List.mem_map_of_mem hf, ?_⟩
    obtain ⟨c', hc'⟩ := List.length_eq_one_iff.1 (hB.bj.proj f hf hh).1
    rw [projs_pjs (hB.bj.own f hf) hh hc']
    rw [hc'] at hc; cases List.mem_singleton.1 hc
    exact List.mem_iff_getElem?.2 ⟨i, by simp [TE.pjs, hA]⟩
  case eqns =>
    intro q hq
    have hqk := fun f hf c hc => hqk hq (f := f) hf (c := c) hc
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨j, f, hf, h⟩ := iota_shape hB hq
        obtain ⟨ls, Ds, B₀, g, hh, e⟩ := recPart_host hB hf
        obtain ⟨r, hr, h1⟩ := h ls Ds B₀ g hh
        refine .inl ⟨recPart H E B j f, List.mem_iff_getElem?.2 ⟨j, by simp [blockParts, hf]⟩, r, e ▸ h1, ?_, fun v => ?_⟩
        · obtain ⟨q, i, c, c₀, h1, h2, h3, rfl⟩ := (rules_mem hB hf hh).1 hr
          have hc₀ := List.mem_of_getElem? h3
          rcases hh.own with ⟨h4, rfl, rfl⟩ | ⟨h4, h5⟩
          · exact .inl (hct h4 hc₀)
          · exact .inr ⟨B₀, h5, g, hh.mem, c₀, hc₀, rfl⟩
        · rw [e]; exact ruleOK hB hf hh hΩ hle hr
      · obtain ⟨f, hf, hp, c, hc, i, hi, rfl⟩ := proj_shape hB hq
        exact .inr ⟨_, hct hf hc, fields_some hB hf hp, hqk f hf c hc, .inl ⟨i, hi, rfl⟩⟩
    · obtain ⟨f, hf, hp, c, hc, rfl⟩ := eta_shape hB hq
      obtain ⟨a1, a2⟩ := eta_args hB hf hp hc
      have e : (TE.F₀ (TE.sg H M E) B).H.c (ctD H B f c).name = H (blockKey B) + 2 := congrArg (· + 2) (hB.lvl.con hf hc)
      exact .inr ⟨_, hct hf hc, fields_some hB hf hp, hqk f hf c hc, .inr ⟨rfl, by rw [e]; exact a1, by rw [e]; exact a2⟩⟩
end
end Inj
