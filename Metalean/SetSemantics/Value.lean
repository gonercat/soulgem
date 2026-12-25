/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/SetSemantics/Field.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Data.List
public import Metalean.SetSemantics.Class
public import Metalean.Syntax.Inductive.Naturality

@[expose] public section

/-! The values of the field types, targets, induction hypotheses and minor premises of a block. -/

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet

variable {ζ : Sigs} {ℓ ℓ' n : Nat} {ι : IndSig} {E : Env ζ}

theorem SemEnv.instL_instL (ε : SemEnv.{u} ζ ℓ') {k : Nat} (us : Param k → Level ℓ) (ls : Param ℓ → Level ℓ') :
    (ε.instL ls).instL us = ε.instL us{ls} := by
  simp only [SemEnv.instL]
  congr 1
  funext sig η vs
  exact congrArg (ε.get η) (funext fun i => Level.inst_inst us ls (vs i))

omit [Universes.{u}] in
theorem Level.eval_comp_inst (ν : Param ℓ' → Nat) {k : Nat} (us : Param k → Level ℓ) (ls : Param ℓ → Level ℓ') :
    Level.eval ν ∘ us{ls} = Level.eval (Level.eval ν ∘ ls) ∘ us :=
  funext fun p => Level.eval_inst ls ν (us p)

theorem SemCtx.instL {ε : SemEnv.{u} ζ ℓ'} {ν : Param ℓ' → Nat} (ls : Param ℓ → Level ℓ') {Γ : Ctx ζ ℓ 0 n}
    {γ : Slots.{u} n} : ε[ν] ⊨ γ : Γ{ls} ↔ (ε.instL ls)[Level.eval ν ∘ ls] ⊨ γ : Γ := by
  unfold SemCtx Domains.Fits
  refine forall_congr' fun i => ?_
  dsimp only
  rw [← Ctx.entry_instL, Expr.denote_instL]

/-- A judgement at the levels `ls` holds in the interpretation read at these levels. -/
theorem Sem.instL {ε : SemEnv.{u} ζ ℓ'} {ν : Param ℓ' → Nat} (ls : Param ℓ → Level ℓ') {J : TypingRel ζ ℓ'}
    (h : Sem J ε ν) : Sem (fun Γ a b t => J Γ{ls} a{ls} b{ls} t{ls}) (ε.instL ls) (Level.eval ν ∘ ls) := by
  intro n Γ a b t hJ θ hθ
  have := h hJ θ ((SemCtx.instL ls).mpr hθ)
  exact ⟨by simpa using this.eq, by simpa using this.mem⟩

theorem SemCtx.instL_inst {ε : SemEnv.{u} ζ ℓ'} {ν : Param ℓ' → Nat} (ls : Param ℓ → Level ℓ') {k : Nat}
    (us : Param k → Level ℓ) {Γ : Ctx ζ k 0 n} {γ : Slots.{u} n} :
    ε[ν] ⊨ γ : Γ{us{ls}} ↔ (ε.instL ls)[Level.eval ν ∘ ls] ⊨ γ : Γ{us} := by
  rw [SemCtx.instL, SemCtx.instL, ← SemEnv.instL_instL, Level.eval_comp_inst]

theorem ContainerOK.instL {ε : SemEnv.{u} ζ ℓ'} {ν : Param ℓ' → Nat} (ls : Param ℓ → Level ℓ')
    {η : Head ζ (.inductive ι)} {us : Fin ι.nlevels → Level ℓ} :
    ContainerOK E ε ν η us{ls} ↔ ContainerOK E (ε.instL ls) (Level.eval ν ∘ ls) η us := by
  have hl (l : Level ι.nlevels) : l{us{ls}}.eval ν = l{us}.eval (Level.eval ν ∘ ls) := by
    rw [Level.eval_inst, Level.eval_inst, Level.eval_comp_inst]
  constructor
  · intro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁.trans (hl _), by simpa only [hl] using h₂, fun π hπ => ?_⟩
    rw [SemEnv.instL_instL, ← Level.eval_comp_inst]
    exact h₃ π ((SemCtx.instL_inst ls us).mpr hπ)
  · intro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁.trans (hl _).symm, by simpa only [hl] using h₂, fun π hπ => ?_⟩
    rw [← SemEnv.instL_instL, Level.eval_comp_inst]
    exact h₃ π ((SemCtx.instL_inst ls us).mp hπ)

variable {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat}

namespace IndArgs

variable (b : IndArgs ζ ℓ n ι) (γ : Slots.{u} n)

/-- The values of the type formers. -/
noncomputable abbrev vals (E : Env ζ) (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) (b : IndArgs ζ ℓ n ι)
    (γ : Slots.{u} n) : Slots.{u} ι.nsorts :=
  fun s => ε[ν; γ]⟦b.former E s⟧

theorem denote_base : (ε[ν; γ]⟦b.base E ·⟧) = Fin.append (ε[ν; γ]⟦b.params ·⟧) (b.vals E ε ν γ) := by
  rw [base, Fin.append_comp]

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (fs : Subst ζ ℓ (ι.nfields s c) n)

theorem denote_fieldType (f : Fin (ι.nfields s c)) : ε[ν; γ]⟦b.fieldType E s c fs f⟧ =
    ((b.types E).sem ε ν γ).type (b.vals E ε ν γ) s c f (Slots.pre (ε[ν; γ]⟦fs ·⟧) f) := by
  rw [types_sem, fieldType, Expr.denote_subst, Fin.append_comp, denote_base, Expr.denote_instL]
  rfl

theorem denote_target (i : Fin (ι.nindices s)) : ε[ν; γ]⟦b.target E s c fs i⟧ =
    ((b.types E).sem ε ν γ).target (b.vals E ε ν γ) s c (ε[ν; γ]⟦fs ·⟧) i := by
  rw [types_sem, target, Expr.denote_subst, Fin.append_comp, denote_base, Expr.denote_instL]
  rfl

theorem doms_fieldTele : Ctx.doms ε ν (b.fieldTele E s c) γ =
    fun f δ => ((b.types E).sem ε ν γ).type (b.vals E ε ν γ) s c f δ := by
  funext f δ
  rw [Ctx.doms, fieldTele, Ctx.proj_ofEntries, types_sem, Expr.denote_subst, Expr.denote_substLiftN]
  simp only [Fin.append_left, Fin.append_right]
  rw [denote_base, Expr.denote_instL]
  rfl

theorem doms_indexTele (s : Fin ι.nsorts) : Ctx.doms ε ν ((b.block E).indexTele b.levels s b.params) γ =
    ((b.types E).sem ε ν γ).dom s := by
  rw [Inductive.indexTele, Ctx.doms_substN]
  simp only [Group.sem, Group.inst, Ctx.doms_substN]

end IndArgs

namespace Form

variable {K : Type} {α : K → Nat}

omit [Universes.{u}] in
@[simp] theorem isRec_subst {m : Nat} (φ : Form ζ ℓ α n) (σ : Subst ζ ℓ n m) : (φ.subst σ).isRec = φ.isRec := by
  induction φ generalizing m <;> simp [subst, isRec, *]

omit [Universes.{u}] in
@[simp] theorem isRec_instL (φ : Form ζ ℓ α n) (us : Param ℓ → Level ℓ') : φ{us}.isRec = φ.isRec := by
  change (φ.instL us).isRec = _
  induction φ <;> simp [instL, isRec, *]

theorem den_instL {ε : SemEnv.{u} ζ ℓ'} {ν : Param ℓ' → Nat} (φ : Form ζ ℓ α n) (us : Param ℓ → Level ℓ')
    (γ : Slots.{u} n) : φ{us}.den ε ν γ = φ.den (ε.instL us) (Level.eval ν ∘ us) γ := by
  change (φ.instL us).den ε ν γ = _
  induction φ with
  | const => rfl
  | pi A φ ih =>
    simp only [instL, den]
    exact den_pi_congr (by simp) fun z _ => ih _
  | recur k is =>
    simp only [instL, den]
    exact congrArg _ (funext fun i => Expr.denote_instL ..)

theorem denote_ihType (φ : Form ζ ℓ α n) (C : K → Expr ζ ℓ n) (x : Expr ζ ℓ n) (γ : Slots.{u} n) :
    (φ.ihType C x).map (Expr.denote ε ν γ) = if φ.isRec then
      some ((φ.den ε ν γ).hypTy (fun k xs y => Aczel.app (Aczel.apps ε[ν; γ]⟦C k⟧ xs) y) ε[ν; γ]⟦x⟧) else none := by
  induction φ with
  | const => rfl
  | pi A φ ih =>
    have h z := ih (fun k => (C k).wk) (.app x.wk (.var (Fin.last _))) (γ.snoc z)
    simp only [Expr.denote, Expr.denote_wk, Slots.snoc, Fin.snoc_last] at h
    simp only [ihType, isRec]
    cases hr : φ.ihType (fun k => (C k).wk) (.app x.wk (.var (Fin.last _))) with
    | none =>
      have := h ∅
      simp only [hr, Option.map_none] at this
      split at this
      · cases this
      · simp [*]
    | some e =>
      simp only [hr, Option.map_some] at h ⊢
      have hφ : φ.isRec := by
        have := h ∅
        split at this
        · assumption
        · cases this
      simp only [hφ, ite_true, Option.some.injEq] at h ⊢
      simp only [Expr.denote, den, SForm.hypTy]
      exact Aczel.pi_congr fun z hz => by rw [ite_eq_left hz]; exact h z
  | recur k is => simp [ihType, isRec, den, SForm.hypTy, Expr.denote]

theorem denote_ihTerm {n : Nat} (φ : Form ζ ℓ α n) (r : Recs ζ ℓ α n)
    (R : (k : K) → Slots.{u} (α k) → ZFSet.{u} → ZFSet.{u}) (x : Expr ζ ℓ n) (γ : Slots.{u} n)
    (hr : ∀ {m : Nat} (σ : Subst ζ ℓ n m) (γ' : Slots.{u} m), (ε[ν; γ']⟦σ ·⟧) = γ → ∀ k is x,
      ε[ν; γ']⟦r σ k is x⟧ = R k (ε[ν; γ']⟦is ·⟧) ε[ν; γ']⟦x⟧) :
    (φ.ihTerm r x).map (Expr.denote ε ν γ) = if φ.isRec then
      some ((φ.den ε ν γ).hyp R ε[ν; γ]⟦x⟧) else none := by
  induction φ with
  | const => rfl
  | pi A φ ih =>
    have h z := ih (fun σ => r (Subst.wk.comp σ)) (.app x.wk (.var (Fin.last _))) (γ.snoc z)
      fun σ γ' hσ => hr _ γ' (by
        funext v
        simp only [Subst.comp, Expr.denote_subst, hσ]
        exact congrFun (Subst.denote_wk γ z) v)
    simp only [Expr.denote, Expr.denote_wk, Slots.snoc, Fin.snoc_last] at h
    simp only [ihTerm, isRec]
    cases hr : φ.ihTerm (fun σ => r (Subst.wk.comp σ)) (.app x.wk (.var (Fin.last _))) with
    | none =>
      have := h ∅
      simp only [hr, Option.map_none] at this
      split at this
      · cases this
      · simp [*]
    | some e =>
      simp only [hr, Option.map_some] at h ⊢
      have hφ : φ.isRec := by
        have := h ∅
        split at this
        · assumption
        · cases this
      simp only [hφ, ite_true, Option.some.injEq] at h ⊢
      simp only [Expr.denote, den, SForm.hyp]
      exact Aczel.lam_congr fun z hz => by rw [ite_eq_left hz]; exact h z
  | recur k is =>
    simp only [ihTerm, isRec, den, SForm.hyp, Option.map_some, ite_true]
    rw [hr _ _ (funext fun v => by simp [Subst.id, Expr.denote])]

end Form

theorem Expr.denote_arrows (As : List (Expr ζ ℓ n)) (B : Expr ζ ℓ n) (γ : Slots.{u} n) :
    ε[ν; γ]⟦Expr.arrows As B⟧ = (As.map (Expr.denote ε ν γ)).foldr (fun A B => Aczel.pi A fun _ => B) ε[ν; γ]⟦B⟧ := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    change Aczel.pi _ (fun x => ε[ν; Fin.snoc γ x]⟦(Expr.arrows As B).wk⟧) = _
    simp only [Expr.denote_wk, ih]
    rfl

theorem Expr.denote_appList (f : Expr ζ ℓ n) (as : List (Expr ζ ℓ n)) (γ : Slots.{u} n) :
    ε[ν; γ]⟦f.appList as⟧ = (as.map (Expr.denote ε ν γ)).foldl Aczel.app ε[ν; γ]⟦f⟧ := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (f.app a)

omit [Universes.{u}] in
theorem foldl_app_mem {ys As : List ZFSet.{u}} (h : List.Forall₂ (· ∈ ·) ys As) {f B : ZFSet.{u}}
    (hf : f ∈ As.foldr (fun A B => Aczel.pi A fun _ => B) B) : ys.foldl Aczel.app f ∈ B := by
  induction h generalizing f with
  | nil => exact hf
  | cons hy _ ih => exact ih (Aczel.app_mem hf hy)

namespace IndArgs

variable (E ε ν) in
/-- The meaning of the block at the arguments `a`. -/
noncomputable def blk (a : IndArgs ζ ℓ n ι) (γ : Slots.{u} n) : SemBlk.{u} ι :=
  (a.block E).semBlk E (ε.instL a.levels) (Level.eval ν ∘ a.levels) (ε[ν; γ]⟦a.params ·⟧) (a.vals E ε ν γ)

variable (a : IndArgs ζ ℓ n ι) (γ : Slots.{u} n)

theorem grp_sem : ∀ g : ι.Grp, ((a.grp E g).types E).sem ε ν γ = (a.blk E ε ν γ).grp g
  | none => types_sem a γ
  | some g => by
    rw [types_sem]
    simp only [blk, Inductive.semBlk, Inductive.group, Group.sem_inst, SemEnv.instL_instL, Inductive.env, grp,
      levels_instL, params_instL, ← Level.eval_comp_inst]
    congr 1
    funext p
    simp only [Subst.comp, Expr.denote_subst]
    rw [denote_base]
    exact Expr.denote_instL ..

theorem grp_vals : ∀ g : ι.Grp, (a.grp E g).vals E ε ν γ = (a.blk E ε ν γ).val g
  | none => (Inductive.semBlk_val_none ..).symm
  | some g => by
    funext s
    simp only [vals, grp, ← former_subst, ← former_instL, Expr.denote_subst]
    rw [denote_base, Expr.denote_instL]
    rfl

end IndArgs

namespace Eliminator

variable (F : Eliminator ζ ℓ n ι) (γ : Slots.{u} n) {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts}
  {c : Fin ((ι.sigOf g).nctors s)} (fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n)

theorem denote_form (f) : (F.form E g s c fs f).den ε ν γ =
    (F.args.blk E ε ν γ).form g s c f (Slots.pre (ε[ν; γ]⟦fs ·⟧) f) := by
  rw [form, Form.den_subst, Form.den_instL, Fin.append_comp]
  rfl

theorem isRec_form (f) : (F.form E g s c fs f).isRec = (F.args.blk E ε ν γ).isRec g s c f := by
  simp [form, IndArgs.blk, Inductive.semBlk]

/-- The value of the motives. -/
noncomputable def mot (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) (F : Eliminator ζ ℓ n ι) (γ : Slots.{u} n) :
    ι.ClsFun.{u} :=
  fun k xs x => Aczel.app (Aczel.apps ε[ν; γ]⟦F.motive k⟧ xs) x

theorem denote_ihTypes : (F.ihTypes E g s c fs).map (Expr.denote ε ν γ) =
    (F.args.blk E ε ν γ).recs (SForm.hypTy (F.mot ε ν γ)) g s c (ε[ν; γ]⟦fs ·⟧) := by
  rw [ihTypes, List.map_filterMap, SemBlk.recs]
  congr 1
  funext f
  rw [Form.denote_ihType, isRec_form F γ fs f, denote_form]
  rfl

theorem denote_ihTerms : (F.ihTerms E g s c fs).map (Expr.denote ε ν γ) =
    (F.args.blk E ε ν γ).recs (SForm.hyp fun k xs x => (ε.get F.args.head F.args.levels).run
      (ε[ν; γ]⟦F.args.params ·⟧) (ε[ν; γ]⟦F.minor · · ·⟧) k xs x) g s c (ε[ν; γ]⟦fs ·⟧) := by
  rw [ihTerms, List.map_filterMap, SemBlk.recs]
  congr 1
  funext f
  rw [Form.denote_ihTerm (R := fun k xs x => (ε.get F.args.head F.args.levels).run
      (ε[ν; γ]⟦F.args.params ·⟧) (ε[ν; γ]⟦F.minor · · ·⟧) k xs x), isRec_form F γ fs f, denote_form]
  intro m σ γ' hσ k is x
  simp only [apply, Expr.denote, Subst.comp, Expr.denote_subst, hσ]

theorem denote_iotaRhs : ε[ν; γ]⟦F.iotaRhs E g s c fs⟧ =
    (F.args.blk E ε ν γ).branch (ε[ν; γ]⟦F.minor · · ·⟧)
      (fun k xs x => (ε.get F.args.head F.args.levels).run (ε[ν; γ]⟦F.args.params ·⟧) (ε[ν; γ]⟦F.minor · · ·⟧)
        k xs x) g s c (ε[ν; γ]⟦fs ·⟧) := by
  rw [iotaRhs, Expr.denote_appList, denote_ihTerms, Expr.denote_apps]
  rfl

end Eliminator

end Metalean
