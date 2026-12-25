/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Normalisation/Inductive/RecursorValidity.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.SetSemantics.Value
public import Metalean.Typing.Inductive.Transport

@[expose] public section

/-! The meaning of a block, and the typing rules for blocks in this meaning. -/

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet

variable {ζ : Sigs} {ι : IndSig}

section Rule

variable {E : Env ζ} {I : Inductive ζ ι} {ε : SemEnv.{u} ζ ι.nlevels} {ν : Param ι.nlevels → Nat}
  {J : TypingRel ζ ι.nlevels} {π : Slots.{u} ι.nparams} {V : Slots.{u} ι.nsorts}

theorem LevelOK.eval_le {u : Level ι.nlevels} (h : I.LevelOK u) (hz : I.level.eval ν ≠ 0) :
    u.eval ν ≤ I.level.eval ν := by
  rcases h with h | h
  · simp [h] at hz
  · exact h ν

variable (h : BlockWF J E I) (hJ : Sem J ε ν) (hπ : ε[ν] ⊨ π : I.params) (hV : (I.types.sem ε ν π).Fams V)
include h hJ hπ hV

theorem BlockWF.type_mem {s c δ} (hδ : (I.types.sem ε ν π).Fields V s c δ) (f : Fin (ι.nfields s c)) :
    (I.types.sem ε ν π).type V s c f (δ.pre f) ∈ S_ ((I.types.fieldLevel s c f).eval ν) :=
  (hJ (h.fields s c f) _ (Group.ctx_tele f.isLt.le hπ hV fun j _ => hδ j)).mem

theorem BlockWF.field_proof {s c δ} (hδ : (I.types.sem ε ν π).Fields V s c δ) {f : Fin (ι.nfields s c)}
    (hz : (I.types.fieldLevel s c f).eval ν = 0) : δ f = proof := by
  have ht := h.type_mem hJ hπ hV hδ f
  rw [hz] at ht
  exact mem_verum.mp (mem_powerset.mp ht (hδ f))

/-- Large elimination is allowed only where a value and its indices determine the fields. -/
theorem BlockWF.inj (hl : I.LargeElim) : (I.semBlk E ε ν π V).Inj := by
  intro g s c c' δ δ' hδ hδ' ht he
  by_cases hz : I.level.eval ν = 0
  · rcases hl.2 with hl | ⟨h₀, -, h₂, h₃⟩
    · have := hl ν
      simp [hz] at this
    cases g with
    | some g => exact absurd g.isLt (by omega)
    | none =>
      obtain rfl := h₂ s c c'
      simp only [SemBlk.Fields, Inductive.semBlk_val_none] at hδ hδ'
      congr 1
      funext f
      rcases h₃ s c f with hf | ⟨i, hi⟩
      · have hf : (I.types.fieldLevel s c f).eval ν = 0 := Nat.le_zero.mp (hz ▸ hf ν)
        rw [h.field_proof hJ hπ hV hδ hf, h.field_proof hJ hπ hV hδ' hf]
      · have := congrFun ht i
        simp only [SemBlk.tgt, Inductive.semBlk, Inductive.group, Group.sem] at this
        rw [hi] at this
        simpa [Expr.denote] using this
  · refine SemGroup.con_inj ?_ he
    cases g with
    | none => exact hz
    | some g =>
      change (((I.inst g).block E).level{(I.inst g).levels}).eval ν ≠ 0
      rwa [h.levels g]

/-- The projections of a constructor value are its fields. -/
theorem BlockWF.proj {s : Fin ι.nsorts} {c δ} (hδ : (I.types.sem ε ν π).Fields V s c δ) (f : Fin (ι.nfields s c))
    (hw : I.level = .zero → ∀ g ≤ f, (I.types.fieldLevel s c g).eval ν = 0) :
    fieldValue ((I.types.sem ε ν π).con s c δ) f.val = δ f ∧
      (I.types.sem ε ν π).type V s c f (fun j => fieldValue ((I.types.sem ε ν π).con s c δ) j.val) =
        (I.types.sem ε ν π).type V s c f (δ.pre f) := by
  by_cases hz : I.level.eval ν = 0
  · have hc : (I.types.sem ε ν π).con s c δ = proof := by
      rw [SemGroup.con, show (I.types.sem ε ν π).level = 0 from hz, propVal_zero]
    simp only [hc, fieldValue_proof]
    have hf (g) (hg : g ≤ f) : δ g = proof := by
      refine h.field_proof hJ hπ hV hδ ?_
      by_cases hi : I.level = .zero
      · exact hw hi g hg
      · exact Nat.le_zero.mp (hz ▸ (h.levelOK s c g).resolve_left hi ν)
    exact ⟨(hf f (Nat.le_refl _)).symm, congrArg _ (funext fun j => (hf _ (Fin.le_def.mpr j.isLt.le)).symm)⟩
  · have hc (j : Fin (ι.nfields s c)) : fieldValue ((I.types.sem ε ν π).con s c δ) j.val = δ j := by
      rw [SemGroup.con, propVal_of_ne_zero (show (I.types.sem ε ν π).level ≠ 0 from hz), fieldValue_entryValue]
    exact ⟨hc f, congrArg _ (funext fun j => hc (j.castLE f.isLt.le))⟩

end Rule

namespace SemGroup

variable {G : GSig} {T : SemGroup.{u} G}

open scoped Classical in
noncomputable def least (T : SemGroup.{u} G) : Slots.{u} G.nsorts :=
  if h : ∃ V, T.IsLfp V then h.choose else fun _ => ∅

theorem least_spec (h : ∃ V, T.IsLfp V) : T.IsLfp T.least := by
  rw [least, dite_eq_left h]
  exact h.choose_spec

theorem least_spec_of_mem {s} {xs : Slots.{u} (G.nindices s)} {x : ZFSet.{u}} (hx : x ∈ Aczel.apps (T.least s) xs) :
    T.IsLfp T.least := by
  by_cases h : ∃ V, T.IsLfp V
  · exact least_spec h
  · rw [least, dite_eq_right h] at hx
    have he {k : Nat} (xs : Slots.{u} k) : Aczel.apps ∅ xs = ∅ := by
      induction xs using Fin.snocInduction with
      | elim0 => rfl
      | snoc xs x ih => rw [Aczel.apps_snoc, ih, Aczel.app_empty]
    simp [he] at hx

end SemGroup

namespace Inductive

/-- The least types of a block; empty if there are none. -/
noncomputable def own (I : Inductive ζ ι) (ε : SemEnv.{u} ζ ι.nlevels) (ν : Param ι.nlevels → Nat)
    (π : Slots.{u} ι.nparams) : Slots.{u} ι.nsorts :=
  (I.types.sem ε ν π).least

open scoped Classical in
noncomputable def meaning (E : Env ζ) (I : Inductive ζ ι) (ε : SemEnv.{u} ζ 0) (ls : Fin ι.nlevels → Level 0) :
    ι.Interp.{u} where
  level := I.level{ls}.eval ![]
  block π s xs := Aczel.apps (I.own (ε.instL ls) (Level.eval ![] ∘ ls) π s) xs
  run π mins k xs x := if I.LargeElim then
    (I.semBlk E (ε.instL ls) (Level.eval ![] ∘ ls) π (I.own (ε.instL ls) (Level.eval ![] ∘ ls) π)).run mins k xs x
    else proof

/-- The declaration `η` has its meaning at the levels `ls`, and its block satisfies the rule there. -/
structure Sound (E : Env ζ) (ε : SemEnv.{u} ζ 0) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) :
    Prop where
  value : ε.get η ls = (E.get η).block.meaning E ε ls
  rule : ∃ J : TypingRel ζ ι.nlevels, Sem J (ε.instL ls) (Level.eval ![] ∘ ls) ∧ BlockWF J E (E.get η).block ∧
    ∀ g, ContainerOK E (ε.instL ls) (Level.eval ![] ∘ ls) ((E.get η).block.inst g).head
      ((E.get η).block.inst g).levels

namespace Sound

variable {E : Env ζ} {ε : SemEnv.{u} ζ 0} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}

theorem own_lfp (h : Sound E ε η ls) {π : Slots.{u} ι.nparams} (hπ : ε[![]] ⊨ π : (E.get η).block.params{ls}) :
    ((E.get η).block.types.sem (ε.instL ls) (Level.eval ![] ∘ ls) π).IsLfp
      ((E.get η).block.own (ε.instL ls) (Level.eval ![] ∘ ls) π) :=
  have ⟨_, hJ, hB, hC⟩ := h.rule
  SemGroup.least_spec (hB.exists_own hJ hC ((SemCtx.instL ls).mp hπ))

theorem container (h : Sound E ε η ls) : ContainerOK E ε ![] η ls where
  level := by rw [h.value]; rfl
  fieldLevel hz s c f := by
    have ⟨_, _, hB, _⟩ := h.rule
    rw [Level.eval_inst] at hz ⊢
    rw [Level.eval_inst]
    exact LevelOK.eval_le (hB.levelOK s c f) hz
  own π hπ := ⟨_, h.own_lfp hπ, fun s xs => by rw [h.value]; rfl⟩

/-- An element of a type is given by fields, at any parameters. -/
theorem invert (h : Sound E ε η ls) {I : Inductive ζ ι} (hb : (E.get η).block = I) {π : Slots.{u} ι.nparams} {s xs}
    {x : ZFSet.{u}} (hx : x ∈ (ε.get η ls).block π s xs) : ∃ V c δ,
      (I.types.sem (ε.instL ls) (Level.eval ![] ∘ ls) π).Fields V s c δ ∧
      (I.types.sem (ε.instL ls) (Level.eval ![] ∘ ls) π).target V s c δ = xs := by
  subst hb
  rw [h.value] at hx
  have ⟨c, δ, hδ, ht, _⟩ := (SemGroup.least_spec_of_mem hx).cases hx
  exact ⟨_, c, δ, hδ, ht⟩

variable {n : Nat} {a : IndArgs ζ 0 n ι} {γ : Slots.{u} n}

theorem former_lfp (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) :
    ((a.types E).sem ε ![] γ).IsLfp (a.vals E ε ![] γ) :=
  (h.container.former hp).1

theorem ind_eq (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) (s) (is : Subst ζ 0 (ι.nindices s) n) :
    ε[γ]⟦a.ind s is⟧ = Aczel.apps (a.vals E ε ![] γ s) (ε[γ]⟦is ·⟧) :=
  (h.container.former hp).2 s _

theorem vals_eq (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) : a.vals E ε ![] γ =
    (E.get a.head).block.own (ε.instL a.levels) (Level.eval ![] ∘ a.levels) (ε[γ]⟦a.params ·⟧) := by
  have h₁ := h.former_lfp hp
  rw [IndArgs.types_sem] at h₁
  funext s
  rw [← h₁.fams.lam_apps s, ← (h.own_lfp hp).fams.lam_apps s]
  congr 1
  funext xs
  refine ((h.container.former hp).2 s xs).symm.trans ?_
  rw [h.value]
  rfl

theorem blk_ok (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) : (a.blk E ε ![] γ).OK := by
  have ⟨_, hJ, hB, hC⟩ := h.rule
  exact hB.semBlk_ok hJ hC ((SemCtx.instL a.levels).mp hp) (IndArgs.types_sem (E := E) a γ ▸ h.former_lfp hp)

theorem run_eq (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) (hl : (a.block E).LargeElim)
    (mins : ι.Minors.{u}) (k xs x) : (ε.get a.head a.levels).run (ε[γ]⟦a.params ·⟧) mins k xs x =
      (a.blk E ε ![] γ).run mins k xs x := by
  rw [h.value, IndArgs.blk, h.vals_eq hp]
  exact ite_eq_left hl

theorem blk_inj (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) (hl : (a.block E).LargeElim) :
    (a.blk E ε ![] γ).Inj := by
  have ⟨_, hJ, hB, _⟩ := h.rule
  exact hB.inj hJ ((SemCtx.instL a.levels).mp hp) (IndArgs.types_sem (E := E) a γ ▸ h.former_lfp hp).fams hl

/-- A container instance at the arguments of the block. -/
theorem grp (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) : ∀ g : ι.Grp,
    ContainerOK E ε ![] (a.grp E g).head (a.grp E g).levels ∧ (a.grp E g).ParamsOK E ε ![] γ
  | none => ⟨h.container, hp⟩
  | some g => by
    have ⟨_, hJ, hB, hC⟩ := h.rule
    have hV := (IndArgs.types_sem (E := E) a γ ▸ h.former_lfp hp)
    have hq := (hB.insts g).ok hJ (BlockWF.env_ok ((SemCtx.instL a.levels).mp hp) hV (some g))
    refine ⟨(ContainerOK.instL a.levels).mpr (hC g), ?_⟩
    have e : (ε[γ]⟦(a.grp E (some g)).params ·⟧) = ((ε.instL a.levels)[Level.eval ![] ∘ a.levels;
        Inductive.env (ε[γ]⟦a.params ·⟧) (a.vals E ε ![] γ) (some g)]⟦((a.block E).inst g).params ·⟧) := by
      funext p
      simp only [IndArgs.grp, IndArgs.params_instL, Subst.comp, Expr.denote_subst]
      rw [IndArgs.denote_base]
      exact Expr.denote_instL ..
    rw [IndArgs.ParamsOK, e]
    exact (SemCtx.instL_inst a.levels _).mpr hq

theorem grp_ind (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) (k : ι.Cls)
    (is : Subst ζ 0 (ι.ar k) n) :
    ε[γ]⟦(a.grp E k.1).ind k.2 is⟧ = Aczel.apps ((a.blk E ε ![] γ).val k.1 k.2) (ε[γ]⟦is ·⟧) := by
  have ⟨h₁, h₂⟩ := h.grp hp k.1
  refine ((h₁.former h₂).2 k.2 _).trans ?_
  rw [← a.grp_vals γ k.1]

theorem grp_ctor (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) (g : ι.Grp) (s c)
    (fs : Subst ζ 0 ((ι.sigOf g).nfields s c) n) :
    ε[γ]⟦(a.grp E g).ctor s c fs⟧ = (a.blk E ε ![] γ).con g s c (ε[γ]⟦fs ·⟧) := by
  rw [SemBlk.con, ← a.grp_sem γ g, IndArgs.types_sem, SemGroup.con, IndArgs.ctor, Expr.denote,
    (h.grp hp g).1.level, Level.eval_inst]
  rfl

theorem grp_target (a : IndArgs ζ 0 n ι) (γ : Slots.{u} n) (g : ι.Grp) (s c)
    (fs : Subst ζ 0 ((ι.sigOf g).nfields s c) n) :
    (ε[γ]⟦(a.grp E g).target E s c fs ·⟧) = (a.blk E ε ![] γ).tgt g s c (ε[γ]⟦fs ·⟧) := by
  funext i
  rw [IndArgs.denote_target, a.grp_sem, a.grp_vals]
  rfl

theorem grp_fields {g : ι.Grp} {s c} {fs : Subst ζ 0 ((ι.sigOf g).nfields s c) n}
    (hf : ∀ f, ε[γ]⟦fs f⟧ ∈ ε[γ]⟦(a.grp E g).fieldType E s c fs f⟧) :
    (a.blk E ε ![] γ).Fields g s c (ε[γ]⟦fs ·⟧) := by
  intro f
  have := hf f
  rwa [IndArgs.denote_fieldType, a.grp_sem, a.grp_vals] at this

theorem idx_fits (a : IndArgs ζ 0 n ι) (γ : Slots.{u} n) {s} {is : Subst ζ 0 (ι.nindices s) n}
    (hi : ∀ i, ε[γ]⟦is i⟧ ∈ ε[γ]⟦(a.block E).indexType a.levels s a.params is i⟧) :
    (((a.types E).sem ε ![] γ).dom s).Fits (ε[γ]⟦is ·⟧) := by
  intro i
  have := hi i
  rw [Inductive.indexType, Expr.denote_subst, Fin.append_comp, Expr.denote_instL] at this
  rw [IndArgs.types_sem]
  exact this

theorem ind_mem (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) {s}
    {is : Subst ζ 0 (ι.nindices s) n}
    (hi : ∀ i, ε[γ]⟦is i⟧ ∈ ε[γ]⟦(a.block E).indexType a.levels s a.params is i⟧) :
    ε[γ]⟦a.ind s is⟧ ∈ S_ ((a.block E).level{a.levels}.eval ![]) := by
  rw [h.ind_eq hp]
  exact (h.former_lfp hp).fams.mem_sort (idx_fits a γ hi)

theorem ctor_mem (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) {s c}
    {fs : Subst ζ 0 (ι.nfields s c) n} (hf : ∀ f, ε[γ]⟦fs f⟧ ∈ ε[γ]⟦a.fieldType E s c fs f⟧) :
    ε[γ]⟦a.ctor s c fs⟧ ∈ ε[γ]⟦a.ind s (a.target E s c fs)⟧ := by
  have hB := h.blk_ok hp
  have h₁ := h.grp_ctor hp none s c fs
  have h₂ := h.grp_ind hp ⟨none, s⟩ (a.target E s c fs)
  have h₃ := grp_target (E := E) (ε := ε) a γ none s c fs
  rw [show ε[γ]⟦a.ctor s c fs⟧ = _ from h₁, show ε[γ]⟦a.ind s (a.target E s c fs)⟧ = _ from h₂,
    show (ε[γ]⟦a.target E s c fs ·⟧) = _ from h₃]
  exact (hB.lfp none).intro (grp_fields (g := none) hf)

/-- The values of a type are the constructor values. -/
theorem cases (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) {s} {is : Subst ζ 0 (ι.nindices s) n}
    {x : ZFSet.{u}} (hx : x ∈ ε[γ]⟦a.ind s is⟧) : ∃ c δ, ((a.types E).sem ε ![] γ).Fields (a.vals E ε ![] γ) s c δ ∧
      ((a.types E).sem ε ![] γ).target (a.vals E ε ![] γ) s c δ = (ε[γ]⟦is ·⟧) ∧
      x = ((a.types E).sem ε ![] γ).con s c δ := by
  rw [h.ind_eq hp] at hx
  exact (h.former_lfp hp).cases hx

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {f : Fin (ι.nfields s c)} {δ : Slots.{u} (ι.nfields s c)}

theorem proj_con (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ)
    (hw : (a.block E).ProjAllowed s c f a.levels)
    (hδ : ((a.types E).sem ε ![] γ).Fields (a.vals E ε ![] γ) s c δ) {maj : Expr ζ 0 n}
    (hm : ε[γ]⟦maj⟧ = ((a.types E).sem ε ![] γ).con s c δ) : ε[γ]⟦.proj f.val maj⟧ = δ f ∧
      ε[γ]⟦a.projType E s c maj f⟧ = ((a.types E).sem ε ![] γ).type (a.vals E ε ![] γ) s c f (δ.pre f) := by
  have ⟨_, hJ, hB, _⟩ := h.rule
  have hl := (h.former_lfp hp).fams
  rw [IndArgs.projType, IndArgs.denote_fieldType]
  simp only [Expr.denote, hm]
  rw [IndArgs.types_sem] at hδ hl ⊢
  have ev {l : Level ι.nlevels} (h : l{a.levels} = .zero) : l.eval (Level.eval ![] ∘ a.levels) = 0 := by
    rw [← Level.eval_inst, h, Level.eval_zero]
  exact hB.proj hJ ((SemCtx.instL a.levels).mp hp) hl hδ f fun hz g hg => ev (hw hz g hg)

theorem proj_mem (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) (hs : Projectible ι s c)
    (hw : (a.block E).ProjAllowed s c f a.levels) {maj : Expr ζ 0 n} {is}
    (hm : ε[γ]⟦maj⟧ ∈ ε[γ]⟦a.ind s is⟧) : ε[γ]⟦.proj f.val maj⟧ ∈ ε[γ]⟦a.projType E s c maj f⟧ := by
  have ⟨d, δ, hδ, _, e⟩ := h.cases hp hm
  obtain rfl := hs.ctor_unique d
  have ⟨h₁, h₂⟩ := h.proj_con hp hw hδ e
  rw [h₁, h₂]
  exact hδ f

theorem fields_ok {fs : Subst ζ 0 (ι.nfields s c) n} (hf : ∀ f, ε[γ]⟦fs f⟧ ∈ ε[γ]⟦a.fieldType E s c fs f⟧) :
    ((a.types E).sem ε ![] γ).Fields (a.vals E ε ![] γ) s c (ε[γ]⟦fs ·⟧) := fun f => by
  have := hf f
  rwa [IndArgs.denote_fieldType] at this

theorem ctor_eq (h : Sound E ε a.head a.levels) (fs : Subst ζ 0 (ι.nfields s c) n) :
    ε[γ]⟦a.ctor s c fs⟧ = ((a.types E).sem ε ![] γ).con s c (ε[γ]⟦fs ·⟧) := by
  rw [IndArgs.types_sem, SemGroup.con, IndArgs.ctor, Expr.denote, h.container.level, Level.eval_inst]
  rfl

theorem proj_ctor (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ)
    (hw : (a.block E).ProjAllowed s c f a.levels) {fs : Subst ζ 0 (ι.nfields s c) n}
    (hf : ∀ f, ε[γ]⟦fs f⟧ ∈ ε[γ]⟦a.fieldType E s c fs f⟧) :
    ε[γ]⟦.proj f.val (a.ctor s c fs)⟧ = ε[γ]⟦fs f⟧ :=
  (h.proj_con hp hw (fields_ok hf) (h.ctor_eq fs)).1

theorem rebuild (h : Sound E ε a.head a.levels) (hp : a.ParamsOK E ε ![] γ) (hs : Projectible ι s c)
    {maj : Expr ζ 0 n} {is} (hm : ε[γ]⟦maj⟧ ∈ ε[γ]⟦a.ind s is⟧) : ε[γ]⟦a.rebuild s c maj⟧ = ε[γ]⟦maj⟧ := by
  have ⟨d, δ, hδ, _, e⟩ := h.cases hp hm
  obtain rfl := hs.ctor_unique d
  rw [IndArgs.rebuild, h.ctor_eq, e]
  simp only [Expr.denote, e, SemGroup.con]
  by_cases hz : ((a.types E).sem ε ![] γ).level = 0
  · rw [hz, propVal_zero, propVal_zero]
  · simp only [propVal_of_ne_zero hz, fieldValue_entryValue]

section Recursor

variable {F : Eliminator ζ 0 n ι} (h : Sound E ε F.args.head F.args.levels) (hp : F.args.ParamsOK E ε ![] γ)

include h hp

/-- A minor premise has the type that its value needs. -/
theorem minor_mem {g s c} (hm : ε[γ]⟦F.minor g s c⟧ ∈ ε[γ]⟦F.minorType E g s c⟧)
    (δ) (hδ : (F.args.blk E ε ![] γ).Fields g s c δ) (ys : List ZFSet.{u})
    (hy : List.Forall₂ (· ∈ ·) ys ((F.args.blk E ε ![] γ).recs (SForm.hypTy (F.mot ε ![] γ)) g s c δ)) :
    ys.foldl Aczel.app (Aczel.apps ε[γ]⟦F.minor g s c⟧ δ) ∈
      F.mot ε ![] γ ⟨g, s⟩ ((F.args.blk E ε ![] γ).tgt g s c δ) ((F.args.blk E ε ![] γ).con g s c δ) := by
  have hbound : (ε[Fin.append γ δ]⟦Expr.boundVars n ((ι.sigOf g).nfields s c) 0 ·⟧) = δ := Expr.denote_boundVars γ δ
  have hargs : (ε[Fin.append γ δ]⟦(F.args.subst (Subst.wkN _)).params ·⟧) = (ε[γ]⟦F.args.params ·⟧) := by
    funext p
    simp only [Subst.comp, Expr.denote_subst, Subst.denote_wkN]
  have hvals : (F.args.subst (Subst.wkN _)).vals E ε ![] (Fin.append γ δ) = F.args.vals E ε ![] γ := by
    funext s
    simp only [IndArgs.vals, ← IndArgs.former_subst, Expr.denote_subst, Subst.denote_wkN]
  have hblk : (F.args.subst (Subst.wkN _)).blk E ε ![] (Fin.append γ δ) = F.args.blk E ε ![] γ := by
    simp only [IndArgs.blk, hargs, hvals]
  have hmot : (F.subst (Subst.wkN _)).mot ε ![] (Fin.append γ δ) = F.mot ε ![] γ := by
    funext k xs x
    simp only [Eliminator.mot, Expr.denote_subst, Subst.denote_wkN]
  have hq : (F.args.subst (Subst.wkN _)).ParamsOK E ε ![] (Fin.append γ δ) := by
    rw [IndArgs.ParamsOK, hargs]
    exact hp
  rw [Eliminator.minorType, Ctx.denote_pi, IndArgs.doms_fieldTele, F.args.grp_sem, F.args.grp_vals] at hm
  have h₁ := Domains.apps_mem (xs := δ) hm hδ
  rw [Expr.denote_arrows, Eliminator.denote_ihTypes, hbound, hblk, hmot] at h₁
  have h₂ := foldl_app_mem hy h₁
  suffices e : _ = F.mot ε ![] γ ⟨g, s⟩ ((F.args.blk E ε ![] γ).tgt g s c δ) ((F.args.blk E ε ![] γ).con g s c δ) from
    e ▸ h₂
  simp only [Eliminator.iotaType, Inductive.motiveResult, Expr.denote, Expr.denote_apps]
  rw [grp_target (F.args.subst (Subst.wkN _)), Sound.grp_ctor (a := F.args.subst (Subst.wkN _)) h hq, hbound, hblk]
  simp only [Expr.denote_subst, Subst.denote_wkN]
  rfl

theorem recr_mem (hr : (F.args.block E).RecAllowed F.level)
    (hM : ∀ k, ε[γ]⟦F.motive k⟧ ∈ ε[γ]⟦F.motiveType E k⟧)
    (hm : ∀ g s c, ε[γ]⟦F.minor g s c⟧ ∈ ε[γ]⟦F.minorType E g s c⟧) {k : ι.Cls} {is : Subst ζ 0 (ι.ar k) n}
    {maj : Expr ζ 0 n} (hx : ε[γ]⟦maj⟧ ∈ ε[γ]⟦(F.args.grp E k.1).ind k.2 is⟧) :
    ε[γ]⟦F.apply k is maj⟧ ∈ ε[γ]⟦motiveResult (F.motive k) is maj⟧ := by
  rw [h.grp_ind hp] at hx
  have hB := h.blk_ok hp
  have hmin g s c δ hδ ys hy := h.minor_mem hp (hm g s c) δ hδ ys hy
  have e : ε[γ]⟦motiveResult (F.motive k) is maj⟧ = F.mot ε ![] γ k (ε[γ]⟦is ·⟧) ε[γ]⟦maj⟧ := by
    simp only [Expr.denote, Expr.denote_apps]
    rfl
  rw [e]
  simp only [Eliminator.apply, Expr.denote]
  by_cases hl : (F.args.block E).LargeElim
  · rw [h.run_eq hp hl]
    exact hB.run_mem hmin (h.blk_inj hp hl) k _ _ hx
  · have hz : F.level = .zero := hr.resolve_left hl
    have hrun : (ε.get F.args.head F.args.levels).run (ε[γ]⟦F.args.params ·⟧) (ε[γ]⟦F.minor · · ·⟧) k
        (ε[γ]⟦is ·⟧) ε[γ]⟦maj⟧ = proof := by
      rw [h.value]
      exact ite_eq_right hl
    rw [hrun]
    refine hB.proof_mem hmin (fun k xs x hx => ?_) k _ _ hx
    have hk := hM k
    have ⟨h₁, h₂⟩ := h.grp hp k.1
    rw [← F.args.grp_vals γ k.1] at hx
    have hf := (h₁.former h₂).1.fams.fits hx
    change _ ∈ ε[γ]⟦Ctx.pi
      (Expr.forallE (((F.args.grp E k.1).subst (Subst.wkN _)).ind k.2 (Expr.boundVars n _ 0)) (.sort F.level))
      (((F.args.grp E k.1).block E).indexTele _ k.2 _)⟧ at hk
    rw [Ctx.denote_pi, IndArgs.doms_indexTele] at hk
    have h₃ := Domains.apps_mem hk hf
    simp only [Expr.denote] at h₃
    have h₄ := Aczel.app_mem h₃ (x := x) (by
      have := (h₁.former h₂).2 k.2 xs
      rw [IndArgs.denote_ind_wkN, Expr.denote_boundVars, this]
      exact hx)
    rw [hz] at h₄
    exact h₄

theorem iota (hl : (F.args.block E).LargeElim) {g s c} {fs : Subst ζ 0 ((ι.sigOf g).nfields s c) n}
    (hf : ∀ f, ε[γ]⟦fs f⟧ ∈ ε[γ]⟦(F.args.grp E g).fieldType E s c fs f⟧) :
    ε[γ]⟦F.iotaLhs E g s c fs⟧ = ε[γ]⟦F.iotaRhs E g s c fs⟧ := by
  have hB := h.blk_ok hp
  rw [Eliminator.denote_iotaRhs, Eliminator.iotaLhs, Eliminator.apply, Expr.denote, h.grp_ctor hp,
    grp_target F.args]
  simp only [h.run_eq hp hl]
  exact hB.run_eq (h.blk_inj hp hl) (grp_fields hf)

end Recursor

end Sound

end Inductive

section Congr

variable {ε : SemEnv.{u} ζ 0} {n : Nat} {γ : Slots.{u} n}

theorem IndArgs.denote_ind_congr {a₁ a₂ : IndArgs ζ 0 n ι} {s} {is₁ is₂ : Subst ζ 0 (ι.nindices s) n}
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) (hp : ∀ p, ε[γ]⟦a₁.params p⟧ = ε[γ]⟦a₂.params p⟧)
    (hi : ∀ i, ε[γ]⟦is₁ i⟧ = ε[γ]⟦is₂ i⟧) : ε[γ]⟦a₁.ind s is₁⟧ = ε[γ]⟦a₂.ind s is₂⟧ := by
  simp only [ind, Expr.denote, hη, hl, hp, hi]

theorem IndArgs.denote_ctor_congr {a₁ a₂ : IndArgs ζ 0 n ι} {s c} {fs₁ fs₂ : Subst ζ 0 (ι.nfields s c) n}
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) (hf : ∀ i, ε[γ]⟦fs₁ i⟧ = ε[γ]⟦fs₂ i⟧) :
    ε[γ]⟦a₁.ctor s c fs₁⟧ = ε[γ]⟦a₂.ctor s c fs₂⟧ := by
  simp only [ctor, Expr.denote, hη, hl, hf]

theorem Eliminator.denote_apply_congr {F₁ F₂ : Eliminator ζ 0 n ι} {k} {is₁ is₂ : Subst ζ 0 (ι.ar k) n}
    {x₁ x₂ : Expr ζ 0 n} (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels)
    (hp : ∀ p, ε[γ]⟦F₁.args.params p⟧ = ε[γ]⟦F₂.args.params p⟧)
    (hm : ∀ g s c, ε[γ]⟦F₁.minor g s c⟧ = ε[γ]⟦F₂.minor g s c⟧) (hi : ∀ i, ε[γ]⟦is₁ i⟧ = ε[γ]⟦is₂ i⟧)
    (hx : ε[γ]⟦x₁⟧ = ε[γ]⟦x₂⟧) : ε[γ]⟦F₁.apply k is₁ x₁⟧ = ε[γ]⟦F₂.apply k is₂ x₂⟧ := by
  simp only [apply, Expr.denote, hη, hl, hp, hm, hi, hx]

end Congr

section Map

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (p : E₁.Prefix E₂)

omit [Universes.{u}] in
theorem SemEnv.Agrees.instL {ℓ ℓ' : Nat} {pre : Sigs.Prefix ζ₁ ζ₂} {ε₁ : SemEnv.{u} ζ₁ ℓ'} {ε₂ : SemEnv.{u} ζ₂ ℓ'}
    (h : SemEnv.Agrees pre ε₁ ε₂) (ls : Param ℓ → Level ℓ') : SemEnv.Agrees pre (ε₁.instL ls) (ε₂.instL ls) :=
  fun η _ => h η _

theorem Form.den_map {ℓ n : Nat} {K : Type} {α : K → Nat} {pre : Sigs.Prefix ζ₁ ζ₂} {ε₁ : SemEnv.{u} ζ₁ ℓ}
    {ε₂ : SemEnv.{u} ζ₂ ℓ} {ν : Param ℓ → Nat} (hm : SemEnv.Agrees pre ε₁ ε₂) (φ : Form ζ₁ ℓ α n) (γ : Slots.{u} n) :
    (φ.map pre).den ε₂ ν γ = φ.den ε₁ ν γ := by
  induction φ with
  | const => rfl
  | pi A φ ih => exact den_pi_congr (Expr.denote_map pre hm ..) fun z _ => ih _
  | recur k is => exact congrArg _ (funext fun i => Expr.denote_map pre hm ..)

omit [Universes.{u}] in
theorem Form.isRec_map {ℓ n : Nat} {K : Type} {α : K → Nat} (pre : Sigs.Prefix ζ₁ ζ₂) (φ : Form ζ₁ ℓ α n) :
    (φ.map pre).isRec = φ.isRec := by
  induction φ <;> simp [map, isRec, *]

omit [Universes.{u}] in
theorem Inductive.largeElim_map (pre : Sigs.Prefix ζ₁ ζ₂) (I : Inductive ζ₁ ι) :
    (I.map pre).LargeElim ↔ I.LargeElim := by
  refine ⟨fun h => ?_, fun h => h.map pre⟩
  refine h.imp_right (·.imp id fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, fun s c f => (h₄ s c f).imp id fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩)
  change (I.types.target s c i).map pre = _ at hi
  generalize I.types.target s c i = e at hi
  cases e <;> simp [Expr.map] at hi ⊢
  exact hi

theorem Inductive.semBlk_map {I : Inductive ζ₁ ι} {ε₁ : SemEnv.{u} ζ₁ ι.nlevels} {ε₂ : SemEnv.{u} ζ₂ ι.nlevels}
    {ν : Param ι.nlevels → Nat} (hm : SemEnv.Agrees p.sigs ε₁ ε₂) (π V) :
    (I.map p.sigs).semBlk E₂ ε₂ ν π V = I.semBlk E₁ ε₁ ν π V := by
  unfold semBlk
  congr 1
  · funext g
    rw [← I.group_map p g, Group.sem_map p.sigs hm]
  · funext g s
    rw [← I.former_map p, Expr.denote_map p.sigs hm]
  · funext g s c f δ
    exact Form.den_map hm ..
  · funext g s c f
    exact Form.isRec_map ..

theorem Inductive.meaning_map (I : Inductive ζ₁ ι) {ε₁ : SemEnv.{u} ζ₁ 0} {ε₂ : SemEnv.{u} ζ₂ 0}
    (hm : SemEnv.Agrees p.sigs ε₁ ε₂) (ls) : (I.map p.sigs).meaning E₂ ε₂ ls = I.meaning E₁ ε₁ ls := by
  have ho (π) : (I.map p.sigs).own (ε₂.instL ls) (Level.eval ![] ∘ ls) π =
      I.own (ε₁.instL ls) (Level.eval ![] ∘ ls) π :=
    congrArg SemGroup.least (Group.sem_map p.sigs (hm.instL ls) ..)
  simp only [meaning, ho, semBlk_map p (hm.instL ls)]
  congr 1
  funext π mins k xs x
  by_cases hl : I.LargeElim
  · rw [ite_eq_left hl, ite_eq_left ((largeElim_map p.sigs I).mpr hl)]
  · rw [ite_eq_right hl, ite_eq_right (mt (largeElim_map p.sigs I).mp hl)]

end Map

end Metalean
