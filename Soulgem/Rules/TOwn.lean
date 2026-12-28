module

public import Soulgem.Rules.TPrem

/-! The types and constructors that a block declares, as data of the model. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inj
open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits blockKey)

theorem IsTel.belowL {E : Sig} {n : Nat} (hE : ClosedEnv E) {Δ : Tele} : ∀ {Γ : Ctx}, IsTel E n Γ Δ → ∀ (i : Nat) (A : Term), Δ[i]? = some A → Below (Γ.length + i) A ∧ LScoped n A := by
  induction Δ with
  | nil => exact fun _ _ _ h => nomatch h
  | cons B Δ ih =>
    intro Γ ⟨⟨_, h⟩, h'⟩ i A hA
    cases i with
    | zero => cases hA; exact ⟨(h.free hE).1, h.levels.1⟩
    | succ i => have := ih h' i A hA; rwa [List.length_cons, Nat.add_right_comm] at this

end Inj

namespace TE
open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits blockKey)

/-- The entries of a telescope do not see beyond `k` variables, so other values do not matter. -/
theorem _root_.Inj.Args.closedW {E : Sig} {n : Nat} {Γ : Ctx} {Δ : Tele} : ∀ {k : Nat} {σ σ' : Nat → Term} {as as' : List Term}, (∀ (i : Nat) (A : Term), Δ[i]? = some A → Below (k + i) A) →
    (∀ i, i < k → σ i = σ' i) → Args E n Γ σ Δ as as' → Args E n Γ σ' Δ as as' := by
  induction Δ with
  | nil => intro _ _ _ as as' _ _ h; cases as <;> cases as' <;> first | trivial | exact h.elim
  | cons A Δ ih =>
    intro k σ σ' as as' hΔ hσ h
    cases as <;> cases as' <;> first | exact h.elim | skip
    refine ⟨(hΔ 0 A rfl).congr hσ ▸ h.1, ih (k := k + 1) (fun i A hA => ?_) (fun i hi => ?_) h.2⟩
    · have := hΔ (i + 1) A hA; rwa [← Nat.add_assoc, Nat.add_right_comm] at this
    · cases i with
      | zero => rfl
      | succ i => exact hσ i (Nat.lt_of_succ_lt_succ hi)

theorem _root_.Inj.Args.closed {E E' : Sig} (hE : ClosedEnv E') {n m : Nat} {Γ : Ctx} {Δ : Tele} {Γ₀ : Ctx} {σ σ' : Nat → Term} {as as' : List Term} (hΔ : IsTel E' m Γ₀ Δ)
    (hσ : ∀ i, i < Γ₀.length → σ i = σ' i) (h : Args E n Γ σ Δ as as') : Args E n Γ σ' Δ as as' :=
  h.closedW (fun i A hA => (hΔ.belowL hE i A hA).1) hσ

section
variable {B : Block} {E : Env} {S : Sig} {t : Nat} (hB : BlockJ E S t B) (hG₁ : Good (E₁ S B))
include hB hG₁

/-- A structure of the block over the types alone. -/
theorem struct₁ {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) {c : Ctor} (hc : c ∈ f.ctors) : Struct (E₁ S B) B f c := by
  have hf' : f ∈ B.fams := List.mem_append_left _ hf
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hf'
  have h := ctorF hB hG₁ hj hc
  have h1 := fam_ty hB hG₁ hf'
  have hi := (hB.proj f hf hp).2.1
  refine ⟨hG₁.ok, fun i A => ⟨S.M, Nat.le_refl _, hB.pkey f hf hp _ rfl⟩, hB.params.mono hB.up₁, hB.own f hf, ?_, h.tele,
    fun p a ha => (h.lev p a ha).imp fun _ h' => ⟨h'.1, ((hB.ctors j f hj c hc).univ a (List.mem_of_getElem? ha)).2, h'.2⟩⟩
  simpa [Block.famType, hi, pis] using h1

/-- The parameters and indices of a constructor's type. -/
theorem ct_args {f : Family} (hf : f ∈ B.own) {c : Ctor} (hc : c ∈ f.ctors) :
    Args (E₁ S B) B.univs ((B.types c).reverse ++ B.params.reverse) .var (B.params ++ f.indices) (vars B.params.length c.fields.length ++ c.indices) (vars B.params.length c.fields.length ++ c.indices) := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_append_left B.nested hf)
  have h := ctorF hB hG₁ hj hc
  have hE := hG₁.ok.closed
  have hP := hB.params.mono (hB.up₁ (cs := B.typeConsts))
  have hΓ := h.tele.ctx (params_ctx hB hG₁)
  have h1 := SubEq.wk hE hΓ
  rw [List.length_reverse, types_length] at h1
  have h2 := SubEq.args (Δ := B.params) (Θ := []) (by simpa using h1)
  have h3 := h2.closed hE (σ' := .var) hP nofun
  rw [vars_eq]
  refine h3.append ?_
  refine h.args.closed hE ((hB.indices f (List.mem_append_left _ hf)).mono hB.up₁) fun i hi => ?_
  rw [List.length_reverse] at hi
  have := lst_pushes (as := lst (wk c.fields.length) B.params.length) (σ := .var)
  rw [lst_length] at this
  have h4 := congrArg (·[B.params.length - 1 - i]?) this
  simp only [lst, List.getElem?_map] at h4
  rw [List.getElem?_reverse (by simp; omega)] at h4
  simp only [List.length_range, show B.params.length - 1 - (B.params.length - 1 - i) = i by omega, List.getElem?_range hi, Option.map_some, Option.some.injEq] at h4
  exact h4.symm

theorem ct_res {f : Family} (hf : f ∈ B.own) {c : Ctor} (hc : c ∈ f.ctors) :
    let r := apps (.const f.name (Level.params B.univs)) (vars B.params.length c.fields.length ++ c.indices)
    J (E₁ S B) B.univs ((B.types c).reverse ++ B.params.reverse) r r (.sort B.level) := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_append_left B.nested hf)
  have h := ctorF hB hG₁ hj hc
  have hΓ := h.tele.ctx (params_ctx hB hG₁)
  have hm : (⟨f.name, B.univs, pis B.params (B.famType f)⟩ : Const) ∈ (E₁ S B).consts := List.mem_append_left _ (List.mem_map_of_mem hf)
  have h1 := J.cst hG₁.ok hm (hG₁.typed _ hm) params_length scoped_params (params_fit (hB.types f hf).2) (Γ := (B.types c).reverse ++ B.params.reverse)
  rw [instL_params] at h1
  exact apps_ty hG₁.ok.closed hΓ (Δ := B.params ++ f.indices) (B := .sort B.level) (σ := .var) (by rw [LeanRules.Term.subst_var, pis_append]; exact h1) (ct_args hB hG₁ hf hc)
end
end TE

namespace Inj
open LeanRules LeanRules.Term
open Lean (Name)
open OwnTheory (Within Fits blockKey)

/-- A type of the block. Its projections have the height of the recursor. -/
def tyD (H : Name → Nat) (B : Block) (f : Family) : TyD := ⟨f.name, B.univs, B.params, f.indices, B.level, if f.hasProj then f.ctors.head?.map B.types else none, TE.pjH H f.name⟩
/-- A constructor of the block. -/
def ctD (H : Name → Nat) (B : Block) (f : Family) (c : Ctor) : CtD := ⟨c.name, tyD H B f, B.types c, c.indices⟩

variable {H : Name → Nat}

theorem tyD_const {B : Block} {f : Family} : (tyD H B f).const = ⟨f.name, B.univs, pis B.params (B.famType f)⟩ :=
  congrArg (Const.mk f.name B.univs) (pis_append)

theorem ctC_eq {B : Block} {f : Family} (h : f.outer = none) {c : Ctor} : Parts.ctC (ctD H B f c) = ⟨c.name, B.univs, pis B.params (B.ctorType f c)⟩ := by
  refine congrArg (Const.mk c.name B.univs) ?_
  show pis (B.params ++ B.types c) _ = _
  rw [pis_append]
  refine congrArg (pis B.params <| pis (B.types c) ·) ?_
  show apps (.const f.name (Level.params B.univs)) (vars B.params.length (B.types c).length ++ c.indices) = _
  rw [TE.types_length, apps_append, TE.own_at h, LeanRules.Term.shift_eq_subst, subst_apps, TE.lst_subst]
  rfl

theorem tyD_fields {B : Block} {f : Family} (h : f.ctors.length = 1) {Fs : Tele} (hF : (tyD H B f).fields = some Fs) : f.hasProj ∧ ∃ c, f.ctors = [c] ∧ Fs = B.types c := by
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 h
  unfold tyD at hF
  by_cases hp : f.hasProj
  · simp only [hp, ite_true, hc, List.head?_cons, Option.map_some, Option.some.injEq] at hF
    exact ⟨hp, c, hc, hF.symm⟩
  · simp [hp] at hF

theorem tyD_proj {B : Block} {f : Family} (h : (tyD H B f).fields.isSome) : f.hasProj :=
  Decidable.byContradiction fun hp => by simp [tyD, hp] at h

theorem sub_fam {B : Block} {f : Family} {c : Ctor} {i : Nat} {A : Term} : A.subst ((tyD H B f).sub i) = TE.fam f c i A := by
  unfold TE.fam; rw [TE.prs_lst]; exact LeanRules.Term.subst_congr fun v => rfl

theorem over_at {B : Block} {f : Family} (h : f.outer = none) : (tyD H B f).over (Level.params B.univs) = f.at B f.name := (TE.own_at h).symm

theorem projs_pjs {B : Block} {f : Family} (h : f.outer = none) (hp : f.hasProj) {c : Ctor} (hc : f.ctors = [c]) : (tyD H B f).projs = TE.pjs B f c := by
  have : (tyD H B f).fields = some (B.types c) := by simp [tyD, hp, hc]
  unfold TyD.projs TE.pjs
  rw [this]
  refine congrArg (List.mapIdx · _) (funext fun i => funext fun A => ?_)
  unfold TyD.projAt TE.pj
  rw [sub_fam (c := c)]
  exact congrArg (fun t => Projection.mk f.name i B.univs (lams (B.params ++ [t]) _)) (over_at h)

theorem projs_name {T : TyD} {p : Projection} (hp : p ∈ T.projs) : p.typeName = T.name := by
  unfold TyD.projs at hp
  split at hp
  · cases hp
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    simp only [List.getElem?_mapIdx, Option.map_eq_some_iff] at hi
    obtain ⟨_, _, rfl⟩ := hi; rfl

section
variable {B : Block} {E : Env} {t : Nat} (hL : TE.LevelD H (.induct B)) (hB : TE.BlockJ E (TE.bsg H E B) t B) (hG₁ : TE.Good (TE.E₁ (TE.bsg H E B) B)) {M : Nat}
include hL hB hG₁

omit hB hG₁ in
theorem ph_key {f : Family} (hf : f ∈ B.own) : TE.pjH H f.name = H (blockKey B) + 2 := congrArg (· + 2) (hL.rec hf)

omit hL hG₁ in
/-- The budget of a type of the block. -/
theorem up_fam {f : Family} (hf : f ∈ B.own) : ((TE.bsg H E B).at t).Le ((TE.E₁ (TE.sg H M E) B).at (H f.name + 2)) :=
  ⟨fun _ h => List.mem_append_right _ h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, (hB.types f hf).1⟩

theorem stage_le {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) {c : Ctor} (hc : f.ctors = [c]) (i : Nat) :
    ((TE.addPj (TE.E₁ (TE.bsg H E B) B) ((TE.pjs B f c).take i))).Le (((tyD H B f).stage ((TE.E₁ (TE.sg H M E) B)) i).at (H (blockKey B) + 2)) := by
  refine ⟨fun _ h => h, fun _ h => h, fun p hp' => ?_, fun _ h => h, rfl, Nat.le_refl _⟩
  show p ∈ _ ++ ((tyD H B f).projs.take i)
  rw [projs_pjs (hB.own f hf) hp hc]
  exact List.mem_append.2 (List.mem_append.1 hp').symm

theorem tyOK (hN : ((TE.E₁ (TE.bsg H E B) B).consts.map (·.name)).Nodup) {f : Family} (hf : f ∈ B.own) : TyOK ((TE.E₁ (TE.sg H M E) B)) (tyD H B f) where
  mem := tyD_const ▸ List.mem_append_left _ (List.mem_map_of_mem hf)
  tel := (IsTel.append.2 ⟨hB.params, by rw [List.append_nil]; exact hB.indices f (List.mem_append_left _ hf)⟩).mono (up_fam hB hf)
  lvl := hB.level
  wl := hB.bound.mono (hB.types f hf).1
  le := by show H f.name + 2 ≤ TE.pjH H f.name; rw [ph_key hL hf]; exact (hB.types f hf).2
  hp p hp k := by
    show k = H (.str p.typeName "rec") + 2 ↔ k = TE.pjH H f.name
    rw [projs_name hp]; rfl
  idx h := (hB.proj f hf (tyD_proj h)).2.1
  fields Fs h := by
    have hp : f.hasProj := tyD_proj (H := H) (B := B) (by rw [h]; rfl)
    obtain ⟨_, c, hc, rfl⟩ := tyD_fields (hB.proj f hf hp).1 h
    show IsTel ((TE.E₁ (TE.sg H M E) B).at (TE.pjH H f.name)) _ _ _
    rw [ph_key hL hf]
    exact (TE.struct₁ hB hG₁ hf hp (hc ▸ .head _)).tele
  field Fs i A h hA := by
    have hp : f.hasProj := tyD_proj (H := H) (B := B) (by rw [h]; rfl)
    obtain ⟨_, c, hc, rfl⟩ := tyD_fields (hB.proj f hf hp).1 h
    have hc' : c ∈ f.ctors := hc ▸ .head _
    have hS := TE.struct₁ hB hG₁ hf hp hc'
    have hi : i < c.fields.length := TE.types_length (B := B) ▸ (List.getElem?_eq_some_iff.1 hA).1
    have ha := List.getElem?_eq_getElem hi
    obtain ⟨A', h1, hw, h2⟩ := hS.lev i _ ha
    cases hA.symm.trans h1
    obtain ⟨hw', hb⟩ := TE.stage_c hS i (Nat.le_of_lt hi)
    obtain ⟨A', h1, _, h3⟩ := TE.fam_typed (hS.mono TE.le_addPj hw') ha hb
    cases hA.symm.trans h1
    have e : (tyD H B f).ph = H (blockKey B) + 2 := ph_key hL hf
    rw [e]
    refine ⟨_, h2, hw, ?_, fun v hv => Nat.le_zero.1 (hv ▸ TE.fld_level hB hG₁ hN hf hp hc' (List.getElem_mem hi) v)⟩
    rw [sub_fam (c := c)]
    have h4 := h3.mono (stage_le (M := M) hL hB hG₁ hf hp hc i)
    show J _ _ ((tyD H B f).over (Level.params B.univs) :: _) _ _ _
    rw [over_at (hB.own f hf)]
    exact h4

theorem ctOK {f : Family} (hf : f ∈ B.own) {c : Ctor} (hc : c ∈ f.ctors) : CtOK ((TE.E₁ (TE.sg H M E) B)) (ctD H B f c) := by
  have e : (TE.E₁ (TE.sg H M E) B).H.c (ctD H B f c).name = H (blockKey B) + 2 := congrArg (· + 2) (hL.con hf hc)
  constructor
  case tel =>
    rw [e]
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_append_left B.nested hf)
    exact (IsTel.append.2 ⟨hB.params.mono hB.up₁, by rw [List.append_nil]; exact (TE.ctorF hB hG₁ hj hc).tele⟩)
  case res =>
    rw [e]
    refine ⟨B.level, ?_⟩
    have := (TE.ct_res hB hG₁ hf hc)
    show J _ _ ((B.params ++ B.types c).reverse ++ []) (apps _ (vars _ (B.types c).length ++ _)) (apps _ (vars _ (B.types c).length ++ _)) _
    rw [TE.types_length, List.append_nil, List.reverse_append]; exact this
  case fields =>
    intro Fs h
    have hp : f.hasProj := tyD_proj (H := H) (B := B) (by have h : (tyD H B f).fields = _ := h; rw [h]; rfl)
    have hP := hB.proj f hf hp
    obtain ⟨_, c', hc', rfl⟩ := tyD_fields hP.1 h
    rw [hc'] at hc; cases List.mem_singleton.1 hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_append_left B.nested hf)
    have := (TE.ctorF hB hG₁ hj (hc' ▸ .head _ : c ∈ f.ctors)).args.length.1
    rw [hP.2.1] at this
    exact ⟨rfl, List.length_eq_zero_iff.1 this⟩
  case args =>
    rw [e]
    have := TE.ct_args hB hG₁ hf hc
    show Args _ _ (B.params ++ B.types c).reverse _ _ (vars _ (B.types c).length ++ _) (vars _ (B.types c).length ++ _)
    rw [TE.types_length, List.reverse_append]; exact this
  case le => rw [e]; exact (hB.types f hf).2
  case ph => rw [e]; exact fun _ => ph_key hL hf
end
end Inj
