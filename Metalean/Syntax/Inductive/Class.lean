/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Syntax.Env

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ℓ ℓ' n m k : Nat} {ι : IndSig}

abbrev Recs (ζ : Sigs) (ℓ : Nat) {K : Type} (α : K → Nat) (n : Nat) :=
  {m : Nat} → Subst ζ ℓ n m → (k : K) → Subst ζ ℓ (α k) m → Expr ζ ℓ m → Expr ζ ℓ m

namespace Form

variable {K : Type} {α : K → Nat}

def ihType {n : Nat} (C : K → Expr ζ ℓ n) : Form ζ ℓ α n → Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .const, _ => none
  | .pi A φ, x => (φ.ihType (fun k => (C k).wk) (.app x.wk (.var (Fin.last _)))).map (.forallE A)
  | .recur k is, x => some (.app ((C k).apps is) x)

def ihTerm {n : Nat} (r : Recs ζ ℓ α n) : Form ζ ℓ α n → Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .const, _ => none
  | .pi A φ, x =>
    (φ.ihTerm (fun σ => r (Subst.wk.comp σ)) (.app x.wk (.var (Fin.last _)))).map (.lam A)
  | .recur k is, x => some (r Subst.id k is x)

end Form

def Expr.arrows (As : List (Expr ζ ℓ n)) (B : Expr ζ ℓ n) : Expr ζ ℓ n :=
  As.foldr (fun A B => .forallE A B.wk) B

namespace IndArgs

variable (E : Env ζ) (a : IndArgs ζ ℓ n ι)

abbrev block : Inductive ζ ι := (E.get a.head).block

def former (s : Fin ι.nsorts) : Expr ζ ℓ n :=
  ((a.block E).indexTele a.levels s a.params).lam
    ((a.subst (Subst.wkN _)).ind s (Expr.boundVars n _ 0))

def base : Subst ζ ℓ (ι.nparams + ι.nsorts) n := Fin.append a.params (a.former E)

def grp : (g : ι.Grp) → IndArgs ζ ℓ n (ι.sigOf g)
  | none => a
  | some g => ((a.block E).inst g){a.levels}.subst (a.base E)

variable (s : Fin ι.nsorts) (c : Fin (ι.nctors s))

def fieldTele : Ctx ζ ℓ n (n + ι.nfields s c) :=
  Ctx.ofEntries fun f => ((a.block E).types.type s c f){a.levels}.subst ((a.base E).liftN f.val)

variable (fs : Subst ζ ℓ (ι.nfields s c) n)

def fieldType (f : Fin (ι.nfields s c)) : Expr ζ ℓ n :=
  ((a.block E).types.type s c f){a.levels}.subst
    (Fin.append (a.base E) fun j => fs (j.castLE f.isLt.le))

def target (i : Fin (ι.nindices s)) : Expr ζ ℓ n :=
  ((a.block E).types.target s c i){a.levels}.subst (Fin.append (a.base E) fs)

end IndArgs

abbrev Inductive.motiveResult (motive : Expr ζ ℓ n) (is : Fin k → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  (motive.apps is).app maj

structure Eliminator (ζ : Sigs) (ℓ n : Nat) (ι : IndSig) where
  args : IndArgs ζ ℓ n ι
  level : Level ℓ
  motive : ι.Cls → Expr ζ ℓ n
  minor (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) : Expr ζ ℓ n

namespace Eliminator

def map (pre : Sigs.Prefix ζ₁ ζ₂) (F : Eliminator ζ₁ ℓ n ι) : Eliminator ζ₂ ℓ n ι where
  args := F.args.map pre
  level := F.level
  motive k := (F.motive k).map pre
  minor g s c := (F.minor g s c).map pre

def instL (ls : Param ℓ → Level ℓ') (F : Eliminator ζ ℓ n ι) : Eliminator ζ ℓ' n ι where
  args := F.args{ls}
  level := F.level{ls}
  motive k := (F.motive k){ls}
  minor g s c := (F.minor g s c){ls}

instance : InstLevel (Param ℓ → Level ℓ') (Eliminator ζ ℓ n ι) (Eliminator ζ ℓ' n ι) := ⟨instL⟩

abbrev subst (σ : Subst ζ ℓ n m) (F : Eliminator ζ ℓ n ι) : Eliminator ζ ℓ m ι where
  args := F.args.subst σ
  level := F.level
  motive k := (F.motive k).subst σ
  minor g s c := (F.minor g s c).subst σ

section

variable (σ : Subst ζ ℓ n m) (F : Eliminator ζ ℓ n ι) (pre : Sigs.Prefix ζ₁ ζ₂) (G : Eliminator ζ₁ ℓ n ι)

@[simp] theorem subst_args : (F.subst σ).args = F.args.subst σ := rfl
@[simp] theorem subst_level : (F.subst σ).level = F.level := rfl
@[simp] theorem subst_motive : (F.subst σ).motive = fun k => (F.motive k).subst σ := rfl
@[simp] theorem subst_minor : (F.subst σ).minor = fun g s c => (F.minor g s c).subst σ := rfl
@[simp] theorem map_args : (G.map pre).args = G.args.map pre := rfl
@[simp] theorem map_level : (G.map pre).level = G.level := rfl
@[simp] theorem map_motive : (G.map pre).motive = fun k => (G.motive k).map pre := rfl
@[simp] theorem map_minor : (G.map pre).minor = fun g s c => (G.minor g s c).map pre := rfl

end

@[simp] theorem subst_id (F : Eliminator ζ ℓ n ι) : F.subst Subst.id = F := by
  simp [subst]

@[simp] theorem subst_subst (σ : Subst ζ ℓ n m) (τ : Subst ζ ℓ m k) (F : Eliminator ζ ℓ n ι) :
    (F.subst σ).subst τ = F.subst (σ.comp τ) := by
  simp [subst]

def apply (F : Eliminator ζ ℓ n ι) (k : ι.Cls) (is : Subst ζ ℓ (ι.ar k) n) (x : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  .recr F.args.head k F.args.levels F.args.params F.level F.motive F.minor is x

variable (E : Env ζ) (F : Eliminator ζ ℓ n ι)

def motiveType (k : ι.Cls) : Expr ζ ℓ n :=
  let a := F.args.grp E k.1
  (((a.block E).indexTele a.levels k.2 a.params).snoc
    ((a.subst (Subst.wkN _)).ind k.2 (Expr.boundVars n _ 0))).pi (.sort F.level)

variable (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
  (fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n)

def form (f : Fin ((ι.sigOf g).nfields s c)) : Form ζ ℓ ι.ar n :=
  ((F.args.block E).forms g s c f){F.args.levels}.subst
    (Fin.append F.args.params fun j => fs (j.castLE f.isLt.le))

def ihTypes : List (Expr ζ ℓ n) :=
  (List.finRange _).filterMap fun f => (F.form E g s c fs f).ihType F.motive (fs f)

def ihTerms : List (Expr ζ ℓ n) :=
  (List.finRange _).filterMap fun f =>
    (F.form E g s c fs f).ihTerm (fun σ => (F.subst σ).apply) (fs f)

def iotaType : Expr ζ ℓ n :=
  Inductive.motiveResult (F.motive ⟨g, s⟩) ((F.args.grp E g).target E s c fs)
    ((F.args.grp E g).ctor s c fs)

def iotaLhs : Expr ζ ℓ n :=
  F.apply ⟨g, s⟩ ((F.args.grp E g).target E s c fs) ((F.args.grp E g).ctor s c fs)

def iotaRhs : Expr ζ ℓ n :=
  ((F.minor g s c).apps fs).appList (F.ihTerms E g s c fs)

def minorType : Expr ζ ℓ n :=
  let G := F.subst (Subst.wkN ((ι.sigOf g).nfields s c))
  let fs := Expr.boundVars n ((ι.sigOf g).nfields s c) 0
  ((F.args.grp E g).fieldTele E s c).pi (.arrows (G.ihTypes E g s c fs) (G.iotaType E g s c fs))

end Eliminator

end Metalean
