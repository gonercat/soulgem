/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Syntax/Inductive/Iota/Naturality.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Inductive/Recursor.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Inductive/Recursor/Naturality.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Structure/Naturality.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Structure/Projection.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Substitution.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Syntax.Structure

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ℓ ℓ' n m k : Nat} {ι : IndSig}

namespace Inductive

variable (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ) (ps : Subst ζ ℓ ι.nparams n) (σ : Subst ζ ℓ n m)

@[simp] theorem paramType_subst (f : Fin ι.nparams) :
    (I.paramType ls ps f).subst σ = I.paramType ls (fun i => (ps i).subst σ) f := by
  simp [paramType]

@[simp] theorem indexType_subst (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) n) (f : Fin (ι.nindices s)) :
    (I.indexType ls s ps is f).subst σ = I.indexType ls s (fun i => (ps i).subst σ) (fun i => (is i).subst σ) f := by
  simp [indexType]

@[simp] theorem indexTele_subst (s : Fin ι.nsorts) :
    Ctx.substN σ (ι.nindices s) (I.indexTele ls s ps) = I.indexTele ls s (fun i => (ps i).subst σ) :=
  Ctx.substN_substN (m := ι.nparams) ps σ _

@[simp] theorem motiveResult_subst (motive : Expr ζ ℓ n) (is : Subst ζ ℓ k n) (maj : Expr ζ ℓ n) :
    (motiveResult motive is maj).subst σ = motiveResult (motive.subst σ) (fun i => (is i).subst σ) (maj.subst σ) := by
  simp [motiveResult]

@[simp] theorem motiveResult_map (pre : Sigs.Prefix ζ₁ ζ₂) (motive : Expr ζ₁ ℓ n) (is : Subst ζ₁ ℓ k n)
    (maj : Expr ζ₁ ℓ n) :
    (motiveResult motive is maj).map pre = motiveResult (motive.map pre) (is.map pre) (maj.map pre) := by
  simp [motiveResult]

@[simp] theorem motiveResult_instL (us : Param ℓ → Level ℓ') (motive : Expr ζ ℓ n) (is : Subst ζ ℓ k n)
    (maj : Expr ζ ℓ n) : (motiveResult motive is maj){us} = motiveResult motive{us} is{us} maj{us} := by
  simp [motiveResult]

end Inductive

namespace Expr

@[simp] theorem arrows_subst (σ : Subst ζ ℓ n m) (As : List (Expr ζ ℓ n)) (B : Expr ζ ℓ n) :
    (arrows As B).subst σ = arrows (As.map (Expr.subst σ)) (B.subst σ) := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    change Expr.forallE (A.subst σ) ((arrows As B).wk.subst σ.lift) = .forallE _ (arrows _ _).wk
    rw [wk_subst_lift, ih]

@[simp] theorem arrows_map (pre : Sigs.Prefix ζ₁ ζ₂) (As : List (Expr ζ₁ ℓ n)) (B : Expr ζ₁ ℓ n) :
    (arrows As B).map pre = arrows (As.map (Expr.map pre)) (B.map pre) := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    change Expr.forallE (A.map pre) ((arrows As B).wk.map pre) = .forallE _ (arrows _ _).wk
    rw [map_wk, ih]

@[simp] theorem arrows_instL (us : Param ℓ → Level ℓ') (As : List (Expr ζ ℓ n)) (B : Expr ζ ℓ n) :
    (arrows As B){us} = arrows (As.map fun A => A{us}) B{us} := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    change Expr.forallE A{us} (arrows As B).wk{us} = .forallE _ (arrows _ _).wk
    rw [instL_wk, ih]

@[simp] theorem appList_subst (σ : Subst ζ ℓ n m) (f : Expr ζ ℓ n) (as : List (Expr ζ ℓ n)) :
    (f.appList as).subst σ = (f.subst σ).appList (as.map (Expr.subst σ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (f.app a)

@[simp] theorem appList_map (pre : Sigs.Prefix ζ₁ ζ₂) (f : Expr ζ₁ ℓ n) (as : List (Expr ζ₁ ℓ n)) :
    (f.appList as).map pre = (f.map pre).appList (as.map (Expr.map pre)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (f.app a)

@[simp] theorem appList_instL (us : Param ℓ → Level ℓ') (f : Expr ζ ℓ n) (as : List (Expr ζ ℓ n)) :
    (f.appList as){us} = f{us}.appList (as.map fun a => a{us}) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (f.app a)

end Expr

namespace Form

variable {K : Type} {α : K → Nat}

theorem ihType_subst (C : K → Expr ζ ℓ n) (φ : Form ζ ℓ α n) (x : Expr ζ ℓ n) (σ : Subst ζ ℓ n m) :
    (φ.ihType C x).map (Expr.subst σ) = (φ.subst σ).ihType (fun k => (C k).subst σ) (x.subst σ) := by
  induction φ generalizing m with
  | const => rfl
  | pi A φ ih =>
    have h := ih (fun k => (C k).wk) (.app x.wk (.var (Fin.last _))) σ.lift
    simp only [Expr.wk_subst_lift, Expr.subst, Subst.lift_last] at h
    simp only [ihType, subst, ← h, Option.map_map]
    rfl
  | recur k is =>
    simp [ihType, subst, Expr.subst]

theorem ihType_map (pre : Sigs.Prefix ζ₁ ζ₂) (C : K → Expr ζ₁ ℓ n) (φ : Form ζ₁ ℓ α n) (x : Expr ζ₁ ℓ n) :
    (φ.ihType C x).map (Expr.map pre) = (φ.map pre).ihType (fun k => (C k).map pre) (x.map pre) := by
  induction φ with
  | const => rfl
  | pi A φ ih =>
    have h := ih (fun k => (C k).wk) (.app x.wk (.var (Fin.last _)))
    simp only [Expr.map_wk, Expr.map] at h
    simp only [ihType, map, ← h, Option.map_map]
    rfl
  | recur k is => simp [ihType, map]

theorem ihType_instL (us : Param ℓ → Level ℓ') (C : K → Expr ζ ℓ n) (φ : Form ζ ℓ α n) (x : Expr ζ ℓ n) :
    (φ.ihType C x).map (fun e => e{us}) = φ{us}.ihType (fun k => (C k){us}) x{us} := by
  induction φ with
  | const => rfl
  | pi A φ ih =>
    have h := ih (fun k => (C k).wk) (.app x.wk (.var (Fin.last _)))
    simp only [Expr.instL_wk, Expr.instL_app, Expr.inst_var] at h
    change _ = (φ{us}.ihType (fun k => (C k){us}.wk) (.app x{us}.wk (.var (Fin.last _)))).map
      (Expr.forallE A{us})
    simp only [ihType, ← h, Option.map_map]
    rfl
  | recur k is => exact congrArg some (by simp)

theorem ihTerm_subst (r : Recs ζ ℓ α n)
    (hr : ∀ {p q} (ρ : Subst ζ ℓ n p) (τ : Subst ζ ℓ p q) k is x,
      (r ρ k is x).subst τ = r (ρ.comp τ) k (is.comp τ) (x.subst τ))
    (φ : Form ζ ℓ α n) (x : Expr ζ ℓ n) (σ : Subst ζ ℓ n m) :
    (φ.ihTerm r x).map (Expr.subst σ) = (φ.subst σ).ihTerm (fun ρ => r (σ.comp ρ)) (x.subst σ) := by
  induction φ generalizing m with
  | const => rfl
  | pi A φ ih =>
    have h := ih (fun ρ => r (Subst.wk.comp ρ)) (fun ρ τ k is x => by rw [hr, Subst.comp_assoc])
      (.app x.wk (.var (Fin.last _))) σ.lift
    simp only [Expr.wk_subst_lift, Expr.subst, Subst.lift_last, ← Subst.comp_assoc, Subst.wk_comp_lift] at h
    simp only [ihTerm, subst, ← Subst.comp_assoc, ← h, Option.map_map]
    rfl
  | recur k is => simp [ihTerm, subst, hr]

theorem ihTerm_map (pre : Sigs.Prefix ζ₁ ζ₂) (r₁ : Recs ζ₁ ℓ α n) (r₂ : Recs ζ₂ ℓ α n)
    (hr : ∀ {p} (ρ : Subst ζ₁ ℓ n p) k is x,
      (r₁ ρ k is x).map pre = r₂ (ρ.map pre) k (is.map pre) (x.map pre))
    (φ : Form ζ₁ ℓ α n) (x : Expr ζ₁ ℓ n) :
    (φ.ihTerm r₁ x).map (Expr.map pre) = (φ.map pre).ihTerm r₂ (x.map pre) := by
  induction φ with
  | const => rfl
  | pi A φ ih =>
    have h := ih (fun ρ => r₁ (Subst.wk.comp ρ)) (fun ρ => r₂ (Subst.wk.comp ρ)) (fun ρ k is x => hr _ k is x)
      (.app x.wk (.var (Fin.last _)))
    simp only [Expr.map_wk, Expr.map] at h
    simp only [ihTerm, map, ← h, Option.map_map]
    rfl
  | recur k is => exact congrArg some (hr _ k is x)

theorem ihTerm_instL (us : Param ℓ → Level ℓ') (r₁ : Recs ζ ℓ α n) (r₂ : Recs ζ ℓ' α n)
    (hr : ∀ {p} (ρ : Subst ζ ℓ n p) k is x, (r₁ ρ k is x){us} = r₂ ρ{us} k is{us} x{us})
    (φ : Form ζ ℓ α n) (x : Expr ζ ℓ n) :
    (φ.ihTerm r₁ x).map (fun e => e{us}) = φ{us}.ihTerm r₂ x{us} := by
  induction φ with
  | const => rfl
  | pi A φ ih =>
    have h := ih (fun ρ => r₁ (Subst.wk.comp ρ)) (fun ρ => r₂ (Subst.wk.comp ρ)) (fun ρ k is x => hr _ k is x)
      (.app x.wk (.var (Fin.last _)))
    simp only [Expr.instL_wk, Expr.instL_app, Expr.inst_var] at h
    change _ = (φ{us}.ihTerm (fun ρ => r₂ (Subst.wk.comp ρ)) (.app x{us}.wk (.var (Fin.last _)))).map
      (Expr.lam A{us})
    simp only [ihTerm, ← h, Option.map_map]
    rfl
  | recur k is => exact congrArg some (hr _ k is x)

end Form

namespace Projectible

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : Projectible ι s c)

@[simp] theorem indices_subst (σ : Subst ζ ℓ n m) :
    Subst.comp (h.indices : Subst ζ ℓ (ι.nindices s) n) σ = h.indices :=
  funext fun i => (h.no_indices i).elim

@[simp] theorem indices_map (pre : Sigs.Prefix ζ₁ ζ₂) :
    Subst.map pre (h.indices : Subst ζ₁ ℓ (ι.nindices s) n) = h.indices :=
  funext fun i => (h.no_indices i).elim

@[simp] theorem indices_instL (us : Param ℓ → Level ℓ') :
    (h.indices : Subst ζ ℓ (ι.nindices s) n){us} = h.indices :=
  funext fun i => (h.no_indices i).elim

end Projectible

namespace IndArgs

variable (a : IndArgs ζ ℓ n ι) (σ : Subst ζ ℓ n m) (us : Param ℓ → Level ℓ')
variable (a₁ : IndArgs ζ₁ ℓ n ι) (pre : E₁.Prefix E₂)

@[simp] theorem block_map : (a₁.map pre.sigs).block E₂ = (a₁.block E₁).map pre.sigs := by
  simp [block, Env.get_map pre]

@[simp] theorem former_subst (s : Fin ι.nsorts) : (a.former E s).subst σ = (a.subst σ).former E s := by
  simp [former]

@[simp] theorem former_map (s : Fin ι.nsorts) :
    (a₁.former E₁ s).map pre.sigs = (a₁.map pre.sigs).former E₂ s := by
  simp [former]
  rfl

@[simp] theorem former_instL (s : Fin ι.nsorts) : (a.former E s){us} = a{us}.former E s := by
  simp [former]
  rfl

@[simp] theorem base_subst : (a.base E).comp σ = (a.subst σ).base E := by
  rw [base, Subst.append_comp]
  exact congrArg (Fin.append _) (funext (a.former_subst σ))

@[simp] theorem base_map : (a₁.base E₁).map pre.sigs = (a₁.map pre.sigs).base E₂ := by
  rw [base, Subst.map_append]
  exact congrArg (Fin.append _) (funext (a₁.former_map pre))

@[simp] theorem base_instL : (a.base E){us} = a{us}.base E := by
  simp [base]
  exact congrArg (Fin.append _) (funext (a.former_instL us))

@[simp] theorem grp_subst (g : ι.Grp) : (a.grp E g).subst σ = (a.subst σ).grp E g := by
  cases g with
  | none => rfl
  | some g => simp only [grp, subst_subst, base_subst]

@[simp] theorem grp_map (g : ι.Grp) : (a₁.grp E₁ g).map pre.sigs = (a₁.map pre.sigs).grp E₂ g := by
  cases g with
  | none => rfl
  | some g =>
    simp only [grp, map_subst, map_instL, base_map, block_map]
    rfl

@[simp] theorem grp_instL (g : ι.Grp) : (a.grp E g){us} = a{us}.grp E g := by
  cases g with
  | none => rfl
  | some g =>
    simp only [grp, instL_subst, instL_instL, base_instL]
    rfl

variable (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (fs : Subst ζ ℓ (ι.nfields s c) n)
  (fs₁ : Subst ζ₁ ℓ (ι.nfields s c) n)

@[simp] theorem fieldTele_subst :
    Ctx.substN σ _ (a.fieldTele E s c) = (a.subst σ).fieldTele E s c := by
  simp only [fieldTele, Ctx.ofEntries_substN, Expr.subst_subst, ← base_subst]
  simp

@[simp] theorem fieldTele_map :
    (a₁.fieldTele E₁ s c).map pre.sigs = (a₁.map pre.sigs).fieldTele E₂ s c := by
  simp [fieldTele]
  rfl

@[simp] theorem fieldTele_instL : (a.fieldTele E s c){us} = a{us}.fieldTele E s c := by
  simp [fieldTele]
  rfl

@[simp] theorem fieldType_subst (f : Fin (ι.nfields s c)) :
    (a.fieldType E s c fs f).subst σ = (a.subst σ).fieldType E s c (fs.comp σ) f := by
  simp only [fieldType, Expr.subst_subst, Subst.append_comp, base_subst]

@[simp] theorem fieldType_map (f : Fin (ι.nfields s c)) :
    (a₁.fieldType E₁ s c fs₁ f).map pre.sigs = (a₁.map pre.sigs).fieldType E₂ s c (fs₁.map pre.sigs) f := by
  simp only [fieldType, Expr.map_subst, Subst.map_append, base_map, block_map, Expr.map_instL]
  rfl

@[simp] theorem fieldType_instL (f : Fin (ι.nfields s c)) :
    (a.fieldType E s c fs f){us} = a{us}.fieldType E s c fs{us} f := by
  simp [fieldType]
  rfl

@[simp] theorem target_subst : Subst.comp (a.target E s c fs) σ = (a.subst σ).target E s c (fs.comp σ) := by
  funext i
  simp only [target, Subst.comp, Expr.subst_subst]
  rw [← base_subst, ← Subst.append_comp]

@[simp] theorem target_map :
    Subst.map pre.sigs (a₁.target E₁ s c fs₁) = (a₁.map pre.sigs).target E₂ s c (fs₁.map pre.sigs) := by
  funext i
  simp only [target, Subst.map, Expr.map_subst, block_map, Expr.map_instL]
  rw [← base_map, ← Subst.map_append]
  rfl

@[simp] theorem target_instL : (a.target E s c fs){us} = a{us}.target E s c fs{us} := by
  funext i
  simp [target]
  rfl

@[simp] theorem projType_subst (maj : Expr ζ ℓ n) (f : Fin (ι.nfields s c)) :
    (a.projType E s c maj f).subst σ = (a.subst σ).projType E s c (maj.subst σ) f :=
  a.fieldType_subst σ s c _ f

@[simp] theorem projType_map (maj : Expr ζ₁ ℓ n) (f : Fin (ι.nfields s c)) :
    (a₁.projType E₁ s c maj f).map pre.sigs = (a₁.map pre.sigs).projType E₂ s c (maj.map pre.sigs) f :=
  a₁.fieldType_map pre s c _ f

@[simp] theorem projType_instL (maj : Expr ζ ℓ n) (f : Fin (ι.nfields s c)) :
    (a.projType E s c maj f){us} = a{us}.projType E s c maj{us} f :=
  a.fieldType_instL us s c _ f

abbrev majorPi (E : Env ζ) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (l : Level ℓ) : Expr ζ ℓ n :=
  (((a.block E).indexTele a.levels s a.params).snoc
    ((a.subst (Subst.wkN _)).ind s (Expr.boundVars n _ 0))).pi (.sort l)

theorem majorPi_subst (l : Level ℓ) : (a.majorPi E s l).subst σ = (a.subst σ).majorPi E s l := by
  refine (Ctx.pi_subst (k := ι.nindices s) σ _ _).trans ?_
  rw [Inductive.indexTele_subst]
  exact congrArg (fun x => Ctx.pi (Expr.forallE x (.sort l)) _) (by simp)

theorem majorPi_map (l : Level ℓ) : (a₁.majorPi E₁ s l).map pre.sigs = (a₁.map pre.sigs).majorPi E₂ s l := by
  refine (Ctx.map_pi (n := n + ι.nindices s) pre.sigs _ _).trans ?_
  simp only [majorPi, Inductive.indexTele_map, block_map]
  exact congrArg (fun x => Ctx.pi (Expr.forallE x (.sort l)) _) (by simp; rfl)

theorem majorPi_instL (l : Level ℓ) : (a.majorPi E s l){us} = a{us}.majorPi E s l{us} := by
  refine (Ctx.pi_instL us _ _).trans ?_
  rw [Ctx.inst_snoc, Inductive.indexTele_instL]
  exact congrArg (fun x => Ctx.pi (Expr.forallE x (.sort l{us})) _) (by simp; rfl)

end IndArgs

namespace Eliminator

variable (F : Eliminator ζ ℓ n ι) (σ : Subst ζ ℓ n m) (us : Param ℓ → Level ℓ')
variable (F₁ : Eliminator ζ₁ ℓ n ι) (pre : E₁.Prefix E₂)

@[simp] theorem args_instL : F{us}.args = F.args{us} := rfl
@[simp] theorem level_instL : F{us}.level = F.level{us} := rfl
@[simp] theorem motive_instL (k : ι.Cls) : F{us}.motive k = (F.motive k){us} := rfl
@[simp] theorem minor_instL (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) :
    F{us}.minor g s c = (F.minor g s c){us} := rfl

theorem map_subst (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ n m) :
    (F₁.subst σ).map pre = (F₁.map pre).subst (σ.map pre) := by
  simp [subst, map]

theorem instL_subst : (F.subst σ){us} = F{us}.subst σ{us} := by
  change (F.subst σ).instL us = (F.instL us).subst σ{us}
  simp [subst, instL]

@[simp] theorem apply_subst (k : ι.Cls) (is : Subst ζ ℓ (ι.ar k) n) (x : Expr ζ ℓ n) :
    (F.apply k is x).subst σ = (F.subst σ).apply k (is.comp σ) (x.subst σ) := rfl

@[simp] theorem apply_map (pre : Sigs.Prefix ζ₁ ζ₂) (k : ι.Cls) (is : Subst ζ₁ ℓ (ι.ar k) n) (x : Expr ζ₁ ℓ n) :
    (F₁.apply k is x).map pre = (F₁.map pre).apply k (is.map pre) (x.map pre) := rfl

@[simp] theorem apply_instL (k : ι.Cls) (is : Subst ζ ℓ (ι.ar k) n) (x : Expr ζ ℓ n) :
    (F.apply k is x){us} = F{us}.apply k is{us} x{us} := rfl

@[simp] theorem motiveType_subst (k : ι.Cls) : (F.motiveType E k).subst σ = (F.subst σ).motiveType E k :=
  ((F.args.grp E k.1).majorPi_subst σ k.2 _).trans (by rw [IndArgs.grp_subst]; rfl)

@[simp] theorem motiveType_map (k : ι.Cls) :
    (F₁.motiveType E₁ k).map pre.sigs = (F₁.map pre.sigs).motiveType E₂ k :=
  ((F₁.args.grp E₁ k.1).majorPi_map pre k.2 _).trans (by rw [IndArgs.grp_map]; rfl)

@[simp] theorem motiveType_instL (k : ι.Cls) : (F.motiveType E k){us} = F{us}.motiveType E k :=
  ((F.args.grp E k.1).majorPi_instL us k.2 _).trans (by rw [IndArgs.grp_instL]; rfl)

variable (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
  (fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n) (fs₁ : Subst ζ₁ ℓ ((ι.sigOf g).nfields s c) n)

theorem form_subst (f : Fin ((ι.sigOf g).nfields s c)) :
    (F.form E g s c fs f).subst σ = (F.subst σ).form E g s c (fs.comp σ) f := by
  simp only [form, Form.subst_subst, Subst.append_comp]

theorem form_map (f : Fin ((ι.sigOf g).nfields s c)) :
    (F₁.form E₁ g s c fs₁ f).map pre.sigs = (F₁.map pre.sigs).form E₂ g s c (fs₁.map pre.sigs) f := by
  simp only [form, Form.map_subst, Subst.map_append, Form.map_instL, map_args, IndArgs.block_map]
  rfl

theorem form_instL (f : Fin ((ι.sigOf g).nfields s c)) :
    (F.form E g s c fs f){us} = F{us}.form E g s c fs{us} f := by
  simp [form]
  rfl

theorem ihTypes_subst :
    (F.ihTypes E g s c fs).map (Expr.subst σ) = (F.subst σ).ihTypes E g s c (fs.comp σ) := by
  simp only [ihTypes, List.map_filterMap, Form.ihType_subst, form_subst]

theorem ihTypes_map :
    (F₁.ihTypes E₁ g s c fs₁).map (Expr.map pre.sigs) =
      (F₁.map pre.sigs).ihTypes E₂ g s c (fs₁.map pre.sigs) := by
  simp only [ihTypes, List.map_filterMap, Form.ihType_map, form_map]
  rfl

theorem ihTypes_instL :
    (F.ihTypes E g s c fs).map (fun e => e{us}) = F{us}.ihTypes E g s c fs{us} := by
  simp only [ihTypes, List.map_filterMap, Form.ihType_instL, form_instL]
  rfl

theorem ihTerms_subst :
    (F.ihTerms E g s c fs).map (Expr.subst σ) = (F.subst σ).ihTerms E g s c (fs.comp σ) := by
  simp only [ihTerms, List.map_filterMap]
  congr 1
  funext f
  rw [Form.ihTerm_subst _ (fun ρ τ k is x => by simp), form_subst]
  simp only [subst_subst]

theorem ihTerms_map :
    (F₁.ihTerms E₁ g s c fs₁).map (Expr.map pre.sigs) =
      (F₁.map pre.sigs).ihTerms E₂ g s c (fs₁.map pre.sigs) := by
  simp only [ihTerms, List.map_filterMap]
  congr 1
  funext f
  rw [Form.ihTerm_map pre.sigs _ (fun ρ => ((F₁.map pre.sigs).subst ρ).apply)
    (fun ρ k is x => by simp [map_subst]), form_map]

theorem ihTerms_instL :
    (F.ihTerms E g s c fs).map (fun e => e{us}) = F{us}.ihTerms E g s c fs{us} := by
  simp only [ihTerms, List.map_filterMap]
  congr 1
  funext f
  rw [Form.ihTerm_instL us _ (fun ρ => (F{us}.subst ρ).apply) (fun ρ k is x => by simp [instL_subst]),
    form_instL]
  rfl

@[simp] theorem iotaType_subst :
    (F.iotaType E g s c fs).subst σ = (F.subst σ).iotaType E g s c (fs.comp σ) := by
  simp only [iotaType, Inductive.motiveResult_subst, IndArgs.ctor_subst]
  rw [← IndArgs.grp_subst, ← IndArgs.target_subst]

@[simp] theorem iotaType_map :
    (F₁.iotaType E₁ g s c fs₁).map pre.sigs = (F₁.map pre.sigs).iotaType E₂ g s c (fs₁.map pre.sigs) := by
  simp only [iotaType, Inductive.motiveResult_map, IndArgs.target_map, IndArgs.ctor_map, IndArgs.grp_map,
    map_args, map_motive]

@[simp] theorem iotaType_instL : (F.iotaType E g s c fs){us} = F{us}.iotaType E g s c fs{us} := by
  simp only [iotaType, Inductive.motiveResult_instL, IndArgs.target_instL, IndArgs.ctor_instL,
    IndArgs.grp_instL, args_instL, motive_instL]

@[simp] theorem iotaLhs_subst :
    (F.iotaLhs E g s c fs).subst σ = (F.subst σ).iotaLhs E g s c (fs.comp σ) := by
  simp only [iotaLhs, apply_subst, IndArgs.target_subst, IndArgs.ctor_subst, IndArgs.grp_subst]

@[simp] theorem iotaLhs_map :
    (F₁.iotaLhs E₁ g s c fs₁).map pre.sigs = (F₁.map pre.sigs).iotaLhs E₂ g s c (fs₁.map pre.sigs) := by
  simp only [iotaLhs, apply_map, IndArgs.target_map, IndArgs.ctor_map, IndArgs.grp_map, map_args]

@[simp] theorem iotaLhs_instL : (F.iotaLhs E g s c fs){us} = F{us}.iotaLhs E g s c fs{us} := by
  simp only [iotaLhs, apply_instL, IndArgs.target_instL, IndArgs.ctor_instL, IndArgs.grp_instL, args_instL]

@[simp] theorem iotaRhs_subst :
    (F.iotaRhs E g s c fs).subst σ = (F.subst σ).iotaRhs E g s c (fs.comp σ) := by
  simp only [iotaRhs, Expr.appList_subst, Expr.subst_apps, ihTerms_subst]

@[simp] theorem iotaRhs_map :
    (F₁.iotaRhs E₁ g s c fs₁).map pre.sigs = (F₁.map pre.sigs).iotaRhs E₂ g s c (fs₁.map pre.sigs) := by
  simp only [iotaRhs, Expr.appList_map, Expr.map_apps, ihTerms_map]
  rfl

@[simp] theorem iotaRhs_instL : (F.iotaRhs E g s c fs){us} = F{us}.iotaRhs E g s c fs{us} := by
  simp only [iotaRhs, Expr.appList_instL, Expr.instL_apps, ihTerms_instL]
  rfl

@[simp] theorem minorType_subst : (F.minorType E g s c).subst σ = (F.subst σ).minorType E g s c := by
  simp only [minorType, Ctx.pi_subst, Expr.arrows_subst, ihTypes_subst, iotaType_subst, subst_subst,
    IndArgs.fieldTele_subst, IndArgs.grp_subst, Subst.wkN_comp_liftN, Subst.liftN_boundVars]

@[simp] theorem minorType_map :
    (F₁.minorType E₁ g s c).map pre.sigs = (F₁.map pre.sigs).minorType E₂ g s c := by
  simp only [minorType, Ctx.map_pi, Expr.arrows_map, ihTypes_map, iotaType_map, map_subst, Subst.wkN_map,
    IndArgs.fieldTele_map, IndArgs.grp_map, map_args]
  rfl

@[simp] theorem minorType_instL : (F.minorType E g s c){us} = F{us}.minorType E g s c := by
  simp only [minorType, Ctx.pi_instL, Expr.arrows_instL, ihTypes_instL, iotaType_instL, instL_subst,
    Subst.wkN_instL, IndArgs.fieldTele_instL, IndArgs.grp_instL, args_instL]
  rfl

end Eliminator

end Metalean
