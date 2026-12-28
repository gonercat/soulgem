module

public import Soulgem.Rules.TTele

/-! The types of a block and of its constructors. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits)

/-- Constants without equations. -/
def axs (cs : List Const) (E : Sig) : Sig := { E with consts := cs ++ E.consts }

theorem le_axs {cs : List Const} {E : Sig} : E.Le (axs cs E) := ⟨fun _ h => List.mem_append_right _ h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩

/-! ### The premises of a block, with typed equality -/

def ctx₀ (B : Block) : Ctx := (B.params ++ B.fams.mapIdx fun j f => (B.famType f).shift j 0).reverse

structure CtorJ (E : Sig) (B : Block) (j : Nat) (c : Ctor) : Prop where
  fields : ∀ (p : Nat) (a : Field), c.fields[p]? = some a → J E B.univs (B.ctorCtx c p) a.type a.type (.sort a.level)
  univ : ∀ a ∈ c.fields, (B.level.AlwaysProp ∨ a.level.LE B.level) ∧ Within a.level E.M
  recur : ∀ (p : Nat) (a : Field) (γ : Tele) (j' : Nat) (is : List Term), c.fields[p]? = some a → a.recur = some (γ, j', is) → j' < B.fams.length ∧
    ∃ T, J E B.univs (B.ctorCtx c p) a.type (B.occurrence p γ j' is) T
  target : J E B.univs (B.ctorCtx c c.fields.length) (B.occurrence c.fields.length [] j c.indices) (B.occurrence c.fields.length [] j c.indices) (.sort B.level)

/-- The family `f` is the type `g` of the declared block `B₀` at the levels `ls` and the parameters `Ds`. -/
structure NestedJ (E : Env) (S : Sig) (B : Block) (f : Family) (ls : List Level) (Ds : List Term) (B₀ : Block) (g : Family) : Prop where
  outer : f.outer = some (ls, Ds)
  decl : .induct B₀ ∈ E ∧ g ∈ B₀.own ∧ g.name = f.name ∧ Ds.length = B₀.params.length
  inst : B.Instance B₀ ls Ds f g
  fits : ∀ c ∈ g.ctors, Fits (S.H.c c.name) S.M ls
  typed : J (axs B.typeConsts S) B.univs B.params.reverse (f.at B f.name) (f.at B f.name) (B.famType f)

/-- The premises of `Block.OK` with typed equality in place of typing and conversion. -/
structure BlockJ (E : Env) (S : Sig) (t : Nat) (B : Block) : Prop where
  sub : ∀ c ∈ Env.consts E, c ∈ S.consts
  pos : 0 < t
  le : t ≤ S.M
  types : ∀ f ∈ B.own, t ≤ S.H.c f.name ∧ S.H.c f.name ≤ S.M
  key : ∀ c ∈ B.ctorConsts ++ B.recConsts, S.H.c c.name = S.M
  ekey : ∀ q ∈ B.iotaEqns ++ B.projEqns ++ B.etaEqns, S.H.q q S.M
  pkey : ∀ f ∈ B.own, f.hasProj → ∀ p : Projection, p.typeName = f.name → S.H.p p S.M
  level : B.level.Scoped B.univs
  bound : Within B.level t
  params : IsTel (S.at t) B.univs [] B.params
  indices : ∀ f ∈ B.fams, IsTel (S.at t) B.univs B.params.reverse f.indices
  ctors : ∀ (j : Nat) f, B.fams[j]? = some f → ∀ c ∈ f.ctors, CtorJ S B j c
  own : ∀ f ∈ B.own, f.outer = none
  nested : ∀ f ∈ B.nested, ∃ ls Ds B₀ g, NestedJ E S B f ls Ds B₀ g
  proj : ∀ f ∈ B.own, f.hasProj → B.CanProj f
  eta : ∀ f ∈ B.own, f.hasEta → B.OlderEta f

/-! ### Syntax -/

variable {B : Block}

/-- The families for the family variables. -/
def clo (B : Block) (v : Nat) : Term :=
  match B.fams[B.fams.length - 1 - v]? with
  | some f => if v < B.fams.length then f.at B f.name else .var (v - B.fams.length)
  | none => .var (v - B.fams.length)

theorem clo_ge {v : Nat} : clo B (v + B.fams.length) = .var v := by
  unfold clo; split
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  · rw [Nat.add_sub_cancel]

theorem clo_lt {j : Nat} {f : Family} (h : B.fams[j]? = some f) : clo B (B.fams.length - 1 - j) = f.at B f.name := by
  have := (List.getElem?_eq_some_iff.1 h).1
  unfold clo
  rw [show B.fams.length - 1 - (B.fams.length - 1 - j) = j by omega, h]
  exact ite_eq_left (by omega)

theorem close_eq {p : Nat} {A : Term} : B.close p A = A.subst (upn p (clo B)) := by
  unfold Block.close
  refine (congrArg (A.subst ·) (upn_ext (fun i hi => ite_eq_left hi) fun i => ?_)).symm
  rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  unfold clo
  cases h : B.fams[B.fams.length - 1 - i]? with
  | some f =>
    by_cases hi : i < B.fams.length
    · simp only [hi, ite_true, show i + p < p + B.fams.length by omega]
    · simp only [hi, ite_false, show ¬ i + p < p + B.fams.length by omega, Term.shift, Nat.not_lt_zero]
      congr 1; omega
  | none =>
    have h := List.getElem?_eq_none_iff.1 h
    simp only [Term.shift, Nat.not_lt_zero, ite_false]; congr 1; omega

theorem types_eq {c : Ctor} : B.types c = telS (clo B) (c.fields.map (·.type)) := by
  rw [← telS_mapIdx (f := B.close) fun i A _ => close_eq]
  exact List.ext_getElem (by simp [Block.types]) fun i h h' => by simp [Block.types]

theorem types_length {c : Ctor} : (B.types c).length = c.fields.length := by simp [Block.types]

theorem ctx₀_eq : ctx₀ B = (B.fams.mapIdx fun j f => (B.famType f).shift j 0).reverse ++ B.params.reverse := by simp [ctx₀]

theorem ctorCtx_eq {c : Ctor} {p : Nat} : B.ctorCtx c p = ((c.fields.map (·.type)).take p).reverse ++ ctx₀ B := by
  simp [Block.ctorCtx, ctx₀, List.map_take]

theorem CtorJ.tele {E : Sig} {j : Nat} {c : Ctor} (h : CtorJ E B j c) : IsTel E B.univs (ctx₀ B) (c.fields.map (·.type)) := by
  refine teleOK_of fun q A hA _ => ?_
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hA
  obtain ⟨a, ha, rfl⟩ := hA
  have := h.fields q a ha
  rw [ctorCtx_eq] at this
  exact ⟨_, this⟩

/-- `∀ γ, Fⱼ is` below `p` fields with the family for its variable. -/
theorem occ_close {p j : Nat} {γ : Tele} {is : List Term} {f : Family} (h : B.fams[j]? = some f) :
    (B.occurrence p γ j is).subst (upn p (clo B)) = pis γ (apps ((f.at B f.name).shift (p + γ.length) 0) is) := by
  have e1 {k : Nat} : cmp (upn k (wk B.fams.length)) (upn k (clo B)) = .var := by
    funext i
    by_cases hi : i < k
    · simp only [cmp, upn_lt hi, Term.subst]
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + k := ⟨i - k, by omega⟩
      simp only [cmp, upn_ge, wk, Term.shift, Nat.not_lt_zero, ite_false, Term.subst, clo_ge]
  have hs {i : Nat} {σ : Nat → Term} : upn (p + i) σ = upn i (upn p σ) := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg up ih
  have hγ : telS (upn p (clo B)) (Tele.shift γ B.fams.length p) = γ := by
    rw [show Tele.shift γ B.fams.length p = telS (upn p (wk B.fams.length)) γ from telS_mapIdx fun i A _ => by
      rw [shift_upn, hs], telS_telS, e1]
    have : ∀ (Δ : Tele), telS .var Δ = Δ := fun Δ => by
      induction Δ with
      | nil => rfl
      | cons A Δ ih => simp only [telS, subst_var, up_var, ih]
    exact this γ
  have hu : upn γ.length (upn p (clo B)) = upn (p + γ.length) (clo B) := hs.symm
  have hj := (List.getElem?_eq_some_iff.1 h).1
  unfold Block.occurrence
  rw [pis_subst, hγ, subst_apps, show (Tele.shift γ B.fams.length p).length = γ.length by simp [Tele.shift], hu]
  congr 2
  · show upn _ _ _ = _
    rw [show γ.length + p + (B.fams.length - 1 - j) = (B.fams.length - 1 - j) + (p + γ.length) by omega, upn_ge, clo_lt h]
  · rw [List.map_map]
    refine (List.map_congr_left fun a _ => ?_).trans (List.map_id _)
    rw [Function.comp, shift_upn, subst_cmp, e1, subst_var]; rfl

theorem instMany_eq {b : Term} {as : List Term} : b.instMany as = b.subst (pushes .var as) := subst_congr fun _ => pushes_get.symm

theorem own_at {f : Family} (h : f.outer = none) {c : Name} : f.at B c = apps (.const c (Level.params B.univs)) (lst .var B.params.length) := by
  simp only [Family.at, h]; rfl

/-! ### Typing -/

/-- A declared constant with a telescope type, at the variables of the telescope. -/
theorem _root_.Inj.J.cst_vars {E : Sig} (hE : SigOK E) {c : Name} {u : Nat} {P : Tele} {A : Term} (hc : ⟨c, u, pis P A⟩ ∈ E.consts) (hT : ConstTyped E ⟨c, u, pis P A⟩)
    (hh : E.H.c c ≤ E.M) (hP : IsTel E u [] P) : J E u P.reverse (apps (.const c (Level.params u)) (lst .var P.length)) (apps (.const c (Level.params u)) (lst .var P.length)) A := by
  have hΓ : CtxOK E u (P.reverse ++ []) := hP.ctx trivial
  have h1 := J.cst hE hc hT (ls := Level.params u) (by simp [Level.params]) scoped_params (params_fit hh) (Γ := P.reverse)
  rw [instL_params] at h1
  have h2 := apps_lst hE.closed (Θ := []) (B := A) (SubEq.id hE.closed hΓ) (by rw [(show (pis P A).subst _ = pis P A by simpa only [instL_params] using hE.closed.const _ hc (Level.params u) _)]; simpa using h1)
  simpa [subst_var] using h2

/-- (a) -/
theorem types_typed {E : Env} {S : Sig} {t : Nat} (hB : BlockJ E S t B) : ∀ c ∈ B.typeConsts, ConstTyped S c := fun c hc => by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
  have ht := (hB.types f hf).1
  obtain ⟨l, h⟩ := IsTel.pis ((hB.indices f (List.mem_append_left _ hf)).mono (Sig.at_mono ht)) (.sort hB.level hB.level .rfl (hB.bound.mono ht))
  exact IsTel.pis (hB.params.mono (Sig.at_mono ht)) (by simpa [Block.famType] using h)

theorem BlockJ.up {E : Env} {S : Sig} {t : Nat} (hB : BlockJ E S t B) : (S.at t).Le S := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, hB.le⟩
theorem BlockJ.up₁ {E : Env} {S : Sig} {t : Nat} (hB : BlockJ E S t B) {cs : List Const} : (S.at t).Le (axs cs S) := hB.up.trans le_axs

/-- The signature with the types of the block. -/
abbrev E₁ (S : Sig) (B : Block) : Sig := axs B.typeConsts S

section
variable {E : Env} {S : Sig} {t : Nat} (hB : BlockJ E S t B) (hG₁ : Good (E₁ S B))
include hB hG₁

theorem fam_ty {f : Family} (hf : f ∈ B.fams) : J (E₁ S B) B.univs B.params.reverse (f.at B f.name) (f.at B f.name) (B.famType f) := by
  rcases List.mem_append.1 hf with hf | hf
  · rw [own_at (hB.own f hf)]
    have hc : ⟨f.name, B.univs, pis B.params (B.famType f)⟩ ∈ B.typeConsts := List.mem_map.2 ⟨f, hf, rfl⟩
    exact J.cst_vars hG₁.ok (List.mem_append_left _ hc) (hG₁.typed _ (List.mem_append_left _ hc)) (hB.types f hf).2 (hB.params.mono hB.up₁)
  · obtain ⟨_, _, _, _, h⟩ := hB.nested f hf; exact h.typed

theorem params_ctx : CtxOK (E₁ S B) B.univs B.params.reverse := by
  have := (hB.params.mono (hB.up₁ (cs := B.typeConsts))).ctx (Γ := []) trivial; simpa using this

/-- The families for the family variables, a typed substitution. -/
theorem clo_sub : SubEq (E₁ S B) B.univs B.params.reverse (ctx₀ B) (clo B) (clo B) := by
  have hΓ := params_ctx hB hG₁
  have hE := hG₁.ok.closed
  have h1 : ∀ i A, (ctx₀ B)[i]? = some A → J (E₁ S B) B.univs B.params.reverse (clo B i) (clo B i) ((A.shift (i + 1) 0).subst (clo B)) := by
    intro i A hA
    rw [ctx₀_eq] at hA
    rw [shift0_subst]
    by_cases hi : i < B.fams.length
    · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_reverse (by simpa using hi)] at hA
      simp only [List.length_mapIdx, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA
      obtain ⟨f, hf, rfl⟩ := hA
      have h2 := clo_lt hf
      rw [show B.fams.length - 1 - (B.fams.length - 1 - i) = i by omega] at h2
      rw [h2, shift0_subst]
      have h3 := fam_ty hB hG₁ (List.mem_of_getElem? hf)
      rwa [show (B.famType f).subst (fun k => clo B (k + (B.fams.length - 1 - i) + (i + 1))) = B.famType f from
        (subst_congr fun k => by rw [show k + (B.fams.length - 1 - i) + (i + 1) = k + B.fams.length by omega, clo_ge]).trans subst_var]
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + B.fams.length := ⟨i - B.fams.length, by omega⟩
      rw [List.getElem?_append_right (by simp), List.length_reverse, List.length_mapIdx, Nat.add_sub_cancel] at hA
      have h2 := (SubEq.id hE hΓ).left m A hA
      rw [subst_var, shift_wk] at h2
      rw [clo_ge]
      rwa [show (fun k => clo B (k + (m + B.fams.length + 1))) = wk (m + 1) from funext fun k => by
        rw [show k + (m + B.fams.length + 1) = k + (m + 1) + B.fams.length by omega, clo_ge]; rfl]
  exact ⟨hΓ, h1, h1, h1⟩

/-- What the recursor needs to know of a recursive field: position `p`, type `∀ γ, Fⱼ is`. -/
structure RecF (E : Sig) (B : Block) (n : Nat) (c : Ctor) (p : Nat) (γ : Tele) (f : Family) (is : List Term) : Prop where
  lt : p < c.fields.length
  tele : IsTel E n (((B.types c).take p).reverse ++ B.params.reverse) γ
  args : Args E n (γ.reverse ++ (((B.types c).take p).reverse ++ B.params.reverse)) (wk (p + γ.length)) f.indices is is
  conv : ∀ A, (B.types c)[p]? = some A → ∃ l, J E n (((B.types c).take p).reverse ++ B.params.reverse) A
    (pis γ (apps ((f.at B f.name).shift (p + γ.length) 0) is)) (.sort l)

/-- What the recursor needs to know of a constructor of the family `f`. -/
structure CtorF (E : Sig) (B : Block) (n : Nat) (f : Family) (c : Ctor) : Prop where
  tele : IsTel E n B.params.reverse (B.types c)
  args : Args E n ((B.types c).reverse ++ B.params.reverse) (wk c.fields.length) f.indices c.indices c.indices
  lev : ∀ (p : Nat) (a : Field), c.fields[p]? = some a → ∃ A, (B.types c)[p]? = some A ∧ J E n (((B.types c).take p).reverse ++ B.params.reverse) A A (.sort a.level)
  recur : ∀ (p : Nat) (a : Field) (γ : Tele) (j' : Nat) (is : List Term), c.fields[p]? = some a → a.recur = some (γ, j', is) → ∃ f', B.fams[j']? = some f' ∧ RecF E B n c p γ f' is

theorem ctorF {j : Nat} {f : Family} (hf : B.fams[j]? = some f) {c : Ctor} (hc : c ∈ f.ctors) : CtorF (E₁ S B) B B.univs f c := by
  have hE := hG₁.ok.closed
  have hs := clo_sub hB hG₁
  have hC := hB.ctors j f hf c hc
  have hF := hC.tele.mono (le_axs (cs := B.typeConsts))
  have h1 := hs.upn hE hF
  rw [← types_eq] at h1
  have hfT {f : Family} (hf : f ∈ B.fams) {Ξ : Ctx} (h : CtxOK (E₁ S B) B.univs (Ξ ++ B.params.reverse)) :
      J (E₁ S B) B.univs (Ξ ++ B.params.reverse) ((f.at B f.name).shift Ξ.length 0) ((f.at B f.name).shift Ξ.length 0) ((pis f.indices (.sort B.level)).subst (wk Ξ.length)) := by
    have := (fam_ty hB hG₁ hf).subst hE (SubEq.wk hE h)
    rwa [← shift_wk] at this
  have cut {p : Nat} (hp : p < c.fields.length) : SubEq (E₁ S B) B.univs (((B.types c).take p).reverse ++ B.params.reverse) (B.ctorCtx c p) (upn p (clo B)) (upn p (clo B)) := by
    have hsp : IsTel (E₁ S B) B.univs (ctx₀ B) ((c.fields.map (·.type)).take p ++ (c.fields.map (·.type)).drop p) := by rw [List.take_append_drop]; exact hF
    have hsp := IsTel.append.1 hsp
    have h3 := hs.upn hE hsp.1
    have hl : ((c.fields.map (·.type)).take p).length = p := by simp; omega
    rw [hl] at h3
    have ht : telS (clo B) ((c.fields.map (·.type)).take p) = (B.types c).take p := by
      have := telS_append (Δ := (c.fields.map (·.type)).take p) (Δ' := (c.fields.map (·.type)).drop p) (σ := clo B)
      rw [List.take_append_drop, ← types_eq] at this
      rw [this, List.take_left' (by rw [telS_length, hl])]
    rw [ht] at h3
    rw [ctorCtx_eq]; exact h3.2
  have hlev : ∀ (p : Nat) (a : Field), c.fields[p]? = some a → ∃ A, (B.types c)[p]? = some A ∧ J (E₁ S B) B.univs (((B.types c).take p).reverse ++ B.params.reverse) A A (.sort a.level) := fun p a ha => by
    refine ⟨B.close p a.type, by simp [Block.types, ha], ?_⟩
    have := ((hC.fields p a ha).mono (le_axs (cs := B.typeConsts))).subst hE (cut (List.getElem?_eq_some_iff.1 ha).1)
    rwa [← close_eq] at this
  refine ⟨h1.1, ?_, hlev, fun p a γ j' is ha hr => ?_⟩
  · have h2 := (hC.target.mono (le_axs (cs := B.typeConsts))).subst hE (σ := upn c.fields.length (clo B)) (Γ := (B.types c).reverse ++ B.params.reverse) (by
      rw [ctorCtx_eq, List.take_of_length_le (by simp)]; simpa using h1.2)
    rw [occ_close hf] at h2
    have h3 := hfT (List.mem_of_getElem? hf) h1.2.1
    rw [List.length_reverse, types_length] at h3
    exact hG₁.args h1.2.1 h3 h2
  · obtain ⟨hj, T, h2⟩ := hC.recur p a γ j' is ha hr
    have hp := (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨f', hf'⟩ : ∃ f', B.fams[j']? = some f' := ⟨_, List.getElem?_eq_getElem hj⟩
    refine ⟨f', hf', ?_⟩
    have h3 := cut hp
    have h4 := (h2.mono (le_axs (cs := B.typeConsts))).subst hE h3
    rw [occ_close hf', ← close_eq] at h4
    have hA : (B.types c)[p]? = some (B.close p a.type) := by simp [Block.types, ha]
    have h5 : IsTel (E₁ S B) B.univs B.params.reverse ((B.types c).take p ++ (B.types c).drop p) := by rw [List.take_append_drop]; exact h1.1
    have h5 := (IsTel.append.1 h5).2
    obtain ⟨A₁, e6, h6⟩ := hlev p a ha
    cases e6.symm.trans hA
    have hw := (hC.univ a (List.mem_of_getElem? ha)).2
    obtain ⟨_, h7⟩ := hG₁.uq h3.1 h6 (h4.regular hE h3.1).2.1 ⟨_, .sort h6.levels.2.2 h6.levels.2.2 .rfl hw⟩
    have h8 := h4.conv (.symmS h7)
    have h9 := (h8.regular hE h3.1).2.2
    obtain ⟨h10, l', h11⟩ := pis_inv hE h3.1 h9 fun h => by subst h; exact ⟨_, h9⟩
    have hΓ := h10.ctx h3.1
    have hl2 : (γ.reverse ++ ((B.types c).take p).reverse).length = p + γ.length := by simp [types_length]; omega
    refine ⟨hp, h10, ?_, fun A h => ?_⟩
    · have h12 := hfT (List.mem_of_getElem? hf') (Ξ := γ.reverse ++ ((B.types c).take p).reverse) (by rw [List.append_assoc]; exact hΓ)
      rw [hl2, List.append_assoc] at h12
      exact hG₁.args hΓ h12 h11
    · rw [hA] at h; cases h; exact ⟨_, h8⟩

theorem ctorType_ty {f : Family} (hf : f ∈ B.fams) {c : Ctor} (h : CtorF (E₁ S B) B B.univs f c) : ∃ l, J (E₁ S B) B.univs B.params.reverse (B.ctorType f c) (B.ctorType f c) (.sort l) := by
  have hE := hG₁.ok.closed
  have hΓ := h.tele.ctx (params_ctx hB hG₁)
  refine IsTel.pis h.tele (l := B.level) ?_
  have h1 := (fam_ty hB hG₁ hf).subst hE (SubEq.wk hE hΓ)
  rw [← shift_wk, List.length_reverse, types_length] at h1
  exact apps_ty hE hΓ (B := .sort B.level) h1 h.args

/-- (b) -/
theorem ctors_typed : ∀ c ∈ B.ctorConsts, ConstTyped (E₁ S B) c := fun c hc => by
  obtain ⟨f, hf, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
  have hf' : f ∈ B.fams := List.mem_append_left _ hf
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hf'
  obtain ⟨l, h⟩ := ctorType_ty hB hG₁ hf' (ctorF hB hG₁ hj hc')
  obtain ⟨l, h⟩ := IsTel.pis (hB.params.mono hB.up₁) (by simpa using h)
  refine ⟨l, ?_⟩
  rw [show (E₁ S B).H.c c.name = S.M from hB.key _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨c, hc', rfl⟩⟩))]
  exact h
end

end TE
