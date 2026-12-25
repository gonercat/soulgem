/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Level.Quot.Basic
public import Metalean.Syntax.Ren
public import Metalean.Syntax.Sig

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m p a b k : Nat} {ι : IndSig}

/-- Terms over declarations of the shapes `ζ`, with `ℓ` level parameters and `n` variables. Types, constructors and recursors of blocks and
quotients carry all their arguments; one that is applied to fewer is read as a function. -/
inductive Expr (ζ : Sigs) (ℓ : Nat) : (n : Nat) → Type
  | var {n : Nat} (x : Var n) : Expr ζ ℓ n
  | sort {n : Nat} (l : Level ℓ) : Expr ζ ℓ n
  | const {n : Nat} {kind : ConstKind} {nlevels : Nat}
      (η : Head ζ (.const kind nlevels))
      (ls : Fin nlevels → Level ℓ) : Expr ζ ℓ n
  | ind {n : Nat} {ι : IndSig}
      (η : Head ζ (.inductive ι))
      (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level ℓ)
      (ps : Fin ι.nparams → Expr ζ ℓ n)
      (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Expr ζ ℓ n
  | ctor {n : Nat} {ι : IndSig}
      (η : Head ζ (.inductive ι))
      (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Level ℓ)
      (ps : Fin ι.nparams → Expr ζ ℓ n)
      (fds : Fin (ι.nfields s c) → Expr ζ ℓ n) : Expr ζ ℓ n
  | proj {n : Nat} (idx : Nat) (maj : Expr ζ ℓ n) : Expr ζ ℓ n
  | recr {n : Nat} {ι : IndSig}
      (η : Head ζ (.inductive ι))
      (k : ι.Cls)
      (ls : Fin ι.nlevels → Level ℓ)
      (ps : Fin ι.nparams → Expr ζ ℓ n)
      (u : Level ℓ)
      (ms : ι.Cls → Expr ζ ℓ n)
      (mins : (g : ι.Grp) → (s : Fin (ι.sigOf g).nsorts) → Fin ((ι.sigOf g).nctors s) → Expr ζ ℓ n)
      (is : Fin (ι.ar k) → Expr ζ ℓ n)
      (maj : Expr ζ ℓ n) : Expr ζ ℓ n
  | quot {n : Nat} (η : Head ζ .init_quot) (l : Level ℓ)
      (α r : Expr ζ ℓ n) : Expr ζ ℓ n
  | quotMk {n : Nat} (η : Head ζ .init_quot) (l : Level ℓ)
      (α r a : Expr ζ ℓ n) : Expr ζ ℓ n
  | quotLift {n : Nat} (η : Head ζ .init_quot) (l₁ l₂ : Level ℓ)
      (α r β f h a : Expr ζ ℓ n) : Expr ζ ℓ n
  | quotInd {n : Nat} (η : Head ζ .init_quot) (l : Level ℓ)
      (α r β f a : Expr ζ ℓ n) : Expr ζ ℓ n
  | app {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Expr ζ ℓ n
  | lam {n : Nat} (e : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) : Expr ζ ℓ n
  | forallE {n : Nat} (e : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) : Expr ζ ℓ n
  | letE {n : Nat} (e₁ e₂ : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) : Expr ζ ℓ n

@[match_pattern] def Expr.appList (η : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) : Expr ζ ℓ n :=
  args.foldl .app η

@[simp] theorem Expr.appList_nil (η : Expr ζ ℓ n) : η.appList [] = η := rfl

@[simp] theorem Expr.appList_cons (η a : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) :
    η.appList (a :: args) = (η.app a).appList args := rfl

abbrev Expr.prop : Expr ζ ℓ n := .sort .zero

/-- `∀ P : Prop, P` -/
def Expr.falseTy : Expr ζ ℓ 0 := .forallE .prop (.var (Fin.last 0))

-- TODO
-- abbrev Expr.type (l : Level ℓ) : Expr ζ ℓ n := .type (.succ l)

instance : Inhabited (Expr ζ ℓ n) := ⟨.prop⟩

@[simp] def Expr.map (pre : Sigs.Prefix ζ₁ ζ₂) {n : Nat} : Expr ζ₁ ℓ n → Expr ζ₂ ℓ n
  | .var v => .var v
  | .sort u => .sort u
  | .const η ls => .const (η.map pre) ls
  | .ind η s us ps is =>
    .ind (η.map pre) s us (fun i => (ps i).map pre) fun i => (is i).map pre
  | .ctor η s c us ps fds =>
    .ctor (η.map pre) s c us (fun i => (ps i).map pre) fun i => (fds i).map pre
  | .proj idx maj => .proj idx (maj.map pre)
  | .recr η k us ps u ms mins is maj =>
    .recr (η.map pre) k us (fun i => (ps i).map pre) u (fun k => (ms k).map pre)
      (fun g s c => (mins g s c).map pre) (fun i => (is i).map pre) (maj.map pre)
  | .quot η l α r => .quot (η.map pre) l (α.map pre) (r.map pre)
  | .quotMk η l α r a => .quotMk (η.map pre) l (α.map pre) (r.map pre) (a.map pre)
  | .quotLift η l₁ l₂ α r β f h a =>
    .quotLift (η.map pre) l₁ l₂ (α.map pre) (r.map pre) (β.map pre)
      (f.map pre) (h.map pre) (a.map pre)
  | .quotInd η l α r β f a =>
    .quotInd (η.map pre) l (α.map pre) (r.map pre) (β.map pre) (f.map pre) (a.map pre)
  | .app e₁ e₂ => .app (e₁.map pre) (e₂.map pre)
  | .lam dom body => .lam (dom.map pre) (body.map pre)
  | .forallE dom cod => .forallE (dom.map pre) (cod.map pre)
  | .letE type value body => .letE (type.map pre) (value.map pre) (body.map pre)

@[simp] theorem Expr.map_refl (e : Expr ζ ℓ n) : e.map .refl = e := by
  induction e <;> simp [*]

@[simp] theorem Expr.map_map {ζ₃ : Sigs} (pre₁ : Sigs.Prefix ζ₁ ζ₂)
    (pre₂ : Sigs.Prefix ζ₂ ζ₃) (e : Expr ζ₁ ℓ n) :
    (e.map pre₁).map pre₂ = e.map (pre₁.trans pre₂) := by
  induction e <;> simp [*]

@[simp] def Expr.rename {m n : Nat} (ρ : Ren m n) : Expr ζ ℓ m → Expr ζ ℓ n
  | .var v => .var (ρ v)
  | .sort u => .sort u
  | .const η ls => .const η ls
  | .ind η s us ps is =>
    .ind η s us (fun i => (ps i).rename ρ) fun i => (is i).rename ρ
  | .ctor η s c us ps fds =>
    .ctor η s c us (fun i => (ps i).rename ρ) fun i => (fds i).rename ρ
  | .proj idx maj => .proj idx (maj.rename ρ)
  | .recr η k us ps u ms mins is maj =>
    .recr η k us (fun i => (ps i).rename ρ) u (fun k => (ms k).rename ρ)
      (fun g s c => (mins g s c).rename ρ) (fun i => (is i).rename ρ) (maj.rename ρ)
  | .quot η l α r => .quot η l (α.rename ρ) (r.rename ρ)
  | .quotMk η l α r a => .quotMk η l (α.rename ρ) (r.rename ρ) (a.rename ρ)
  | .quotLift η l₁ l₂ α r β f h a =>
    .quotLift η l₁ l₂ (α.rename ρ) (r.rename ρ) (β.rename ρ)
      (f.rename ρ) (h.rename ρ) (a.rename ρ)
  | .quotInd η l α r β f a =>
    .quotInd η l (α.rename ρ) (r.rename ρ) (β.rename ρ) (f.rename ρ) (a.rename ρ)
  | .app e₁ e₂ => .app (e₁.rename ρ) (e₂.rename ρ)
  | .lam dom body => .lam (dom.rename ρ) (body.rename ρ.lift)
  | .forallE dom cod => .forallE (dom.rename ρ) (cod.rename ρ.lift)
  | .letE type value body => .letE (type.rename ρ) (value.rename ρ) (body.rename ρ.lift)

@[simp] def Expr.instL (ls : Param ℓ → Level ℓ') {n : Nat} : Expr ζ ℓ n → Expr ζ ℓ' n
  | .var v => .var v
  | .sort u => .sort u{ls}
  | .const η us => .const η us{ls}
  | .ind η s us ps is =>
    .ind η s us{ls} (fun i => (ps i).instL ls) fun i => (is i).instL ls
  | .ctor η s c us ps fds =>
    .ctor η s c us{ls} (fun i => (ps i).instL ls) fun i => (fds i).instL ls
  | .proj idx maj => .proj idx (maj.instL ls)
  | .recr η k us ps u ms mins is maj =>
    .recr η k us{ls} (fun i => (ps i).instL ls) u{ls} (fun k => (ms k).instL ls)
      (fun g s c => (mins g s c).instL ls) (fun i => (is i).instL ls) (maj.instL ls)
  | .quot η l α r => .quot η l{ls} (α.instL ls) (r.instL ls)
  | .quotMk η l α r a => .quotMk η l{ls} (α.instL ls) (r.instL ls) (a.instL ls)
  | .quotLift η l₁ l₂ α r β f h a =>
    .quotLift η l₁{ls} l₂{ls} (α.instL ls) (r.instL ls) (β.instL ls)
      (f.instL ls) (h.instL ls) (a.instL ls)
  | .quotInd η l α r β f a =>
    .quotInd η l{ls} (α.instL ls) (r.instL ls) (β.instL ls) (f.instL ls) (a.instL ls)
  | .app e₁ e₂ => .app (e₁.instL ls) (e₂.instL ls)
  | .lam dom body => .lam (dom.instL ls) (body.instL ls)
  | .forallE dom cod => .forallE (dom.instL ls) (cod.instL ls)
  | .letE type value body => .letE (type.instL ls) (value.instL ls) (body.instL ls)

namespace Expr

@[simp] theorem rename_id (e : Expr ζ ℓ n) : e.rename Ren.id = e := by
  induction e <;> simp [Ren.id, *]

@[simp] theorem rename_rename (ρ₂ : Ren n k) (ρ₁ : Ren m n) (e : Expr ζ ℓ m) :
    (e.rename ρ₁).rename ρ₂ = e.rename (ρ₂.comp ρ₁) := by
  induction e generalizing n k <;>
    simp [Ren.comp, *]

def wkFrom (cut : Nat) (e : Expr ζ ℓ n) : Expr ζ ℓ (n + 1) :=
  e.rename (Ren.wkFrom cut)

def wk (e : Expr ζ ℓ n) : Expr ζ ℓ (n + 1) := e.wkFrom n

def wkN (e : Expr ζ ℓ n) : (k : Nat) → Expr ζ ℓ (n + k)
  | 0 => e
  | k + 1 => (e.wkN k).wk

theorem wkN_eq_rename (e : Expr ζ ℓ n) (k : Nat) :
    e.wkN k = e.rename (Ren.wkN k) := by
  induction k with
  | zero =>
      change e = e.rename Ren.id
      rw [rename_id]
  | succ k ih =>
      rw [wkN, ih, wk, wkFrom, rename_rename]
      congr 1
      funext v
      ext
      simp [Ren.comp, Ren.wkN, Ren.wkFrom, show v.val < n + k by omega]

@[simp] theorem var_wkN (i : Fin n) (count : Nat) :
    (Expr.var i : Expr ζ ℓ n).wkN count =
      Expr.var (i.castAdd count) := by
  rw [wkN_eq_rename]
  rfl

def wkClosed (e : Expr ζ ℓ 0) : {n : Nat} → Expr ζ ℓ n
  | 0 => e
  | _ + 1 => e.wkClosed.wk

@[simp] theorem wkClosed_sort (l : Level ℓ) :
    (.sort l : Expr ζ ℓ 0).wkClosed (n := n) = .sort l := by
  induction n <;> simp_all! [wk, wkFrom]

@[simp] theorem wkClosed_const {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
    (us : Fin nlevels → Level ℓ) :
    (.const η us : Expr ζ ℓ 0).wkClosed (n := n) = .const η us := by
  induction n <;> simp_all! [wk, wkFrom]

@[simp] theorem wkClosed_app (f a : Expr ζ ℓ 0) :
    (f.app a).wkClosed (n := n) = f.wkClosed.app a.wkClosed := by
  induction n <;> simp_all! [wk, wkFrom]

@[simp] theorem map_rename (pre : Sigs.Prefix ζ₁ ζ₂) (ρ : Ren m n)
    (e : Expr ζ₁ ℓ m) :
    (e.rename ρ).map pre = (e.map pre).rename ρ := by
  induction e generalizing n <;> simp [*]

@[simp] theorem map_wkFrom (pre : Sigs.Prefix ζ₁ ζ₂) (cut : Nat)
    (e : Expr ζ₁ ℓ n) :
    (e.wkFrom cut).map pre = (e.map pre).wkFrom cut :=
  map_rename pre (Ren.wkFrom cut) e

@[simp] theorem map_wk (pre : Sigs.Prefix ζ₁ ζ₂) (e : Expr ζ₁ ℓ n) :
    e.wk.map pre = (e.map pre).wk :=
  map_wkFrom pre n e

@[simp] theorem map_wkN (pre : Sigs.Prefix ζ₁ ζ₂) (e : Expr ζ₁ ℓ n)
    (k : Nat) : (e.wkN k).map pre = (e.map pre).wkN k := by
  induction k <;> simp_all!

@[simp] theorem map_wkClosed (pre : Sigs.Prefix ζ₁ ζ₂) (e : Expr ζ₁ ℓ 0) :
    {n : Nat} → e.wkClosed (n := n).map pre =
      (e.map pre).wkClosed (n := n)
  | 0 => rfl
  | n + 1 => by rw [wkClosed, map_wk, map_wkClosed pre e, wkClosed]

instance : InstLevel (Param ℓ → Level ℓ') (Expr ζ ℓ n) (Expr ζ ℓ' n) where
  inst ls e := e.instL ls

@[simp] theorem inst_var (ls : Param ℓ → Level ℓ') (v : Var n) :
    (var v : Expr ζ ℓ n){ls} = .var v := rfl

@[simp] theorem inst_sort (ls : Param ℓ → Level ℓ') (l : Level ℓ) :
    (sort l : Expr ζ ℓ n){ls} = .sort l{ls} := rfl

@[simp] theorem inst_const {kind : ConstKind} {nlevels : Nat}
    (ls : Param ℓ → Level ℓ')
    (η : Head ζ (.const kind nlevels)) (us : Fin nlevels → Level ℓ) :
    (const η us : Expr ζ ℓ n){ls} = .const η us{ls} := rfl

@[simp] theorem inst_ind (ls : Param ℓ → Level ℓ')
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (us : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n) :
    (ind η s us ps is){ls} = .ind η s us{ls} ps{ls} is{ls} := rfl

@[simp] theorem inst_ctor (ls : Param ℓ → Level ℓ')
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (us : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fds : Fin (ι.nfields s c) → Expr ζ ℓ n) :
    (ctor η s c us ps fds){ls} = .ctor η s c us{ls} ps{ls} fds{ls} := rfl

@[simp] theorem inst_recr (ls : Param ℓ → Level ℓ')
    (η : Head ζ (.inductive ι)) (k : ι.Cls) (us : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (u : Level ℓ) (ms : ι.Cls → Expr ζ ℓ n)
    (mins : (g : ι.Grp) → (s : Fin (ι.sigOf g).nsorts) → Fin ((ι.sigOf g).nctors s) → Expr ζ ℓ n)
    (is : Fin (ι.ar k) → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    (recr η k us ps u ms mins is maj){ls} =
      .recr η k us{ls} ps{ls} u{ls} (fun k => (ms k){ls}) (fun g s c => (mins g s c){ls})
        is{ls} maj{ls} := rfl

@[simp] theorem inst_quot (ls : Param ℓ → Level ℓ')
    (η : Head ζ .init_quot) (l : Level ℓ) (α r : Expr ζ ℓ n) :
    (quot η l α r){ls} = .quot η l{ls} α{ls} r{ls} := rfl

@[simp] theorem inst_quotMk (ls : Param ℓ → Level ℓ')
    (η : Head ζ .init_quot) (l : Level ℓ) (α r a : Expr ζ ℓ n) :
    (quotMk η l α r a){ls} = .quotMk η l{ls} α{ls} r{ls} a{ls} := rfl

@[simp] theorem inst_quotLift (ls : Param ℓ → Level ℓ')
    (η : Head ζ .init_quot) (l₁ l₂ : Level ℓ)
    (α r β f h a : Expr ζ ℓ n) :
    (quotLift η l₁ l₂ α r β f h a){ls} =
      .quotLift η l₁{ls} l₂{ls} α{ls} r{ls} β{ls} f{ls} h{ls} a{ls} := rfl

@[simp] theorem inst_quotInd (ls : Param ℓ → Level ℓ')
    (η : Head ζ .init_quot) (l : Level ℓ)
    (α r β f a : Expr ζ ℓ n) :
    (quotInd η l α r β f a){ls} =
      .quotInd η l{ls} α{ls} r{ls} β{ls} f{ls} a{ls} := rfl

@[simp] theorem instL_app (ls : Param ℓ → Level ℓ') (e₁ e₂ : Expr ζ ℓ n) :
    (e₁.app e₂){ls} = .app e₁{ls} e₂{ls} := rfl

@[simp] theorem inst_lam (ls : Param ℓ → Level ℓ')
    (e : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    (e.lam e'){ls} = .lam e{ls} e'{ls} := rfl

@[simp] theorem inst_forallE (ls : Param ℓ → Level ℓ')
    (e : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    (e.forallE e'){ls} = .forallE e{ls} e'{ls} := rfl

@[simp] theorem inst_letE (ls : Param ℓ → Level ℓ')
    (e₁ e₂ : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) :
    (e₁.letE e₂ e'){ls} = .letE e₁{ls} e₂{ls} e'{ls} := rfl

@[simp] theorem map_instL (pre : Sigs.Prefix ζ₁ ζ₂)
    (ls : Param ℓ → Level ℓ') (e : Expr ζ₁ ℓ n) :
    e{ls}.map pre = (e.map pre){ls} := by
  change (e.instL ls).map pre = (e.map pre).instL ls
  induction e <;> simp [*]

def boundVars (ambient count suffix : Nat) :
    Fin count → Expr ζ ℓ (ambient + count + suffix) :=
  fun i => .var ((Fin.natAdd ambient i).castAdd suffix)

@[simp] theorem map_boundVars_apply (pre : Sigs.Prefix ζ₁ ζ₂)
    (ambient count suffix : Nat) (i : Fin count) :
    (boundVars (ambient := ambient) (count := count) (suffix := suffix) i :
      Expr ζ₁ ℓ _).map pre =
      boundVars ambient count suffix i := rfl

def applyBound (η : Expr ζ ℓ n) : (k : Nat) → Expr ζ ℓ (n + k)
  | 0 => η
  | k + 1 => .app (η.applyBound k).wk (.var (Fin.last (n + k)))

@[simp] theorem map_applyBound (pre : Sigs.Prefix ζ₁ ζ₂)
    (η : Expr ζ₁ ℓ n) (k : Nat) :
    (η.applyBound k).map pre = (η.map pre).applyBound k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [applyBound, map, map_wk, ih, applyBound]
      rfl

@[simp] theorem instL_rename (ls : Param ℓ → Level ℓ') (ρ : Ren m n)
    (e : Expr ζ ℓ m) :
    (e.rename ρ){ls} = e{ls}.rename ρ := by
  change (e.rename ρ).instL ls = (e.instL ls).rename ρ
  induction e generalizing n <;> simp [*]

@[simp] theorem instL_wkFrom (ls : Param ℓ → Level ℓ') (cut : Nat)
    (e : Expr ζ ℓ n) :
    (e.wkFrom cut){ls} = e{ls}.wkFrom cut :=
  instL_rename ls (Ren.wkFrom cut) e

@[simp] theorem instL_wk (ls : Param ℓ → Level ℓ') (e : Expr ζ ℓ n) :
    e.wk{ls} = e{ls}.wk :=
  instL_wkFrom ls n e

@[simp] theorem instL_wkClosed (ls : Param ℓ → Level ℓ') (e : Expr ζ ℓ 0) :
    {n : Nat} → e.wkClosed (n := n){ls} = e{ls}.wkClosed (n := n)
  | 0 => rfl
  | n + 1 => by
      rw [wkClosed, instL_wk, instL_wkClosed ls e, wkClosed]

@[simp] theorem instL_instL (ls₁ : Param ℓ → Level ℓ') (ls₂ : Param ℓ' → Level k)
    (e : Expr ζ ℓ n) :
    e{ls₁}{ls₂} = e{ls₁{ls₂}} := by
  rw [InstLevel.inst_tuple ls₂ ls₁]
  change (e.instL ls₁).instL ls₂ = e.instL (fun p => (ls₁ p){ls₂})
  induction e <;>
    simp [funext_iff, *]

@[simp] theorem wkN_instL (ls : Param ℓ → Level ℓ') (e : Expr ζ ℓ n) (k : Nat) :
    (e.wkN k){ls} = e{ls}.wkN k := by
  induction k <;> simp_all!

@[simp] theorem instL_var_tuple (ls : Param ℓ → Level ℓ') (f : Fin m → Fin n) :
    (fun i => (Expr.var (f i) : Expr ζ ℓ n)){ls} =
      fun i => Expr.var (f i) := by
  funext i
  simp

@[simp] theorem instL_applyBound (ls : Param ℓ → Level ℓ')
    (η : Expr ζ ℓ n) (k : Nat) :
    (η.applyBound k){ls} = η{ls}.applyBound k := by
  induction k <;> simp_all!

@[simp] theorem instL_param (e : Expr ζ ℓ n) :
    e{(Level.param : Param ℓ → Level ℓ)} = e := by
  change e.instL Level.param = e
  induction e <;> simp [funext_iff, *]

@[simp] theorem wkN_sort (u : Level ℓ) (k scope : Nat) :
    (Expr.sort u : Expr ζ ℓ scope).wkN k = .sort u := by
  simp [wkN_eq_rename]

end Expr

abbrev Subst (ζ : Sigs) (ℓ m n : Nat) : Type := Var m → Expr ζ ℓ n

namespace Subst

def id : Subst ζ ℓ n n := .var

def wk : Subst ζ ℓ n (n + 1) := fun v => .var v.castSucc

def wkN (k : Nat) : Subst ζ ℓ n (n + k) := fun v => .var (v.castAdd k)

def lift (σ : Subst ζ ℓ m n) : Subst ζ ℓ (m + 1) (n + 1) := fun v =>
  if h : v.val < m then (σ ⟨v.val, h⟩).wk else .var (Fin.last n)

@[simp] theorem lift_castSucc (σ : Subst ζ ℓ m n) (v : Var m) :
    σ.lift v.castSucc = (σ v).wk := by
  simp [lift]

@[simp] theorem lift_last (σ : Subst ζ ℓ m n) :
    σ.lift (Fin.last m) = .var (Fin.last n) := by
  simp [lift]

def extend (σ : Subst ζ ℓ m n) (value : Expr ζ ℓ n) : Subst ζ ℓ (m + 1) n :=
  Fin.snoc σ value

@[simp] theorem extend_castSucc (σ : Subst ζ ℓ m n) (value : Expr ζ ℓ n)
    (v : Var m) :
    σ.extend value v.castSucc = σ v := by
  simp [extend]

@[simp] theorem extend_last (σ : Subst ζ ℓ m n) (value : Expr ζ ℓ n) :
    σ.extend value (Fin.last m) = value := by
  simp [extend]

def liftN (σ : Subst ζ ℓ m n) : (k : Nat) → Subst ζ ℓ (m + k) (n + k)
  | 0 => σ
  | k + 1 => (σ.liftN k).lift

@[simp] theorem liftN_last (σ : Subst ζ ℓ m n) (k : Nat) :
    σ.liftN (k + 1) (Fin.last (m + k)) = .var (Fin.last (n + k)) := by
  rw [liftN, lift_last]

abbrev map (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ m n) :
    Subst ζ₂ ℓ m n := fun v => (σ v).map pre

@[simp] theorem map_append {a b : Nat} (pre : Sigs.Prefix ζ₁ ζ₂)
    (σ₁ : Subst ζ₁ ℓ a n) (σ₂ : Subst ζ₁ ℓ b n) :
    map pre (Fin.append σ₁ σ₂) = Fin.append (σ₁.map pre) (σ₂.map pre) :=
  Fin.append_comp σ₁ σ₂ (Expr.map pre)

@[simp] theorem map_apply {m n : Nat} (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ m n)
    (v : Var m) : σ.map pre v = (σ v).map pre := rfl

def rename (ρ : Ren n k) (σ : Subst ζ ℓ m n) : Subst ζ ℓ m k :=
  fun v => (σ v).rename ρ

def precomp (σ : Subst ζ ℓ n k) (ρ : Ren m n) : Subst ζ ℓ m k :=
  fun v => σ (ρ v)

@[simp] theorem rename_lift (ρ : Ren n k) (σ : Subst ζ ℓ m n) :
    rename ρ.lift σ.lift = (rename ρ σ).lift := by
  funext v
  by_cases h : v.val < m
  · simp [rename, lift, h, Expr.wk, Expr.wkFrom]
  · obtain rfl : v = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    simp [rename, lift]

@[simp] theorem lift_vars (ρ : Ren m n) :
    Subst.lift (fun v => Expr.var (ρ v) : Subst ζ ℓ m n) =
      fun v => Expr.var (ρ.lift v) := by
  funext v
  by_cases h : v.val < m
  · have hr := (ρ ⟨v.val, h⟩).isLt
    simp [Subst.lift, Ren.lift, Ren.wkFrom, h, hr,
      Expr.wk, Expr.wkFrom]
  · obtain rfl : v = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    simp [Subst.lift, Ren.lift]

@[simp] theorem liftN_vars (ρ : Ren m n) (count : Nat) :
    Subst.liftN (fun v => Expr.var (ρ v) : Subst ζ ℓ m n) count =
      fun v => Expr.var (ρ.liftN count v) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Subst.liftN, Ren.liftN, ih, Subst.lift_vars]
      rfl

@[simp] theorem precomp_lift (σ : Subst ζ ℓ n k) (ρ : Ren m n) :
    precomp σ.lift ρ.lift = (precomp σ ρ).lift := by
  funext v
  by_cases h : v.val < m
  · have hr := (ρ ⟨v.val, h⟩).isLt
    simp [precomp, lift, Ren.lift, h, hr]
  · obtain rfl : v = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    simp [precomp, lift, Ren.lift]

@[simp] theorem map_lift (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ m n) :
    σ.lift.map pre = (σ.map pre).lift := by
  funext v
  simp [map, lift]
  split
  · rw [Expr.map_wk]
  · rfl

@[simp] theorem map_liftN (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ m n)
    (k : Nat) : (σ.liftN k).map pre = (σ.map pre).liftN k := by
  induction k <;> simp_all!

@[simp] theorem map_id (pre : Sigs.Prefix ζ₁ ζ₂) :
    (id : Subst ζ₁ ℓ n n).map pre = id := by
  funext v
  rfl

@[simp] theorem map_extend (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ m n)
    (e : Expr ζ₁ ℓ n) :
    (σ.extend e).map pre =
      (σ.map pre).extend (e.map pre) :=
  Fin.comp_snoc (Expr.map pre) σ e

@[simp] theorem lift_id :
    Subst.id (ζ := ζ) (ℓ := ℓ) (n := n).lift = Subst.id := by
  funext v
  by_cases h : v.val < n
  · simp [Subst.lift, Subst.id, h, Expr.wk, Expr.wkFrom,
      Ren.wkFrom]
  · have hv : v = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
    rw [hv]
    simp [Subst.lift, Subst.id]

@[simp] theorem liftN_id (k : Nat) :
    Subst.id (ζ := ζ) (ℓ := ℓ) (n := n).liftN k = Subst.id := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Subst.liftN, ih, Subst.lift_id]

@[simp] theorem rename_liftN (ρ : Ren n k) (σ : Subst ζ ℓ m n) (count : Nat) :
    Subst.rename (ρ.liftN count) (σ.liftN count) = (σ.rename ρ).liftN count := by
  induction count <;> simp_all! [Ren.liftN, Subst.liftN]

@[simp] theorem precomp_liftN (σ : Subst ζ ℓ n k) (ρ : Ren m n) (count : Nat) :
    (σ.liftN count).precomp (ρ.liftN count) = (σ.precomp ρ).liftN count := by
  induction count <;> simp_all! [Ren.liftN, Subst.liftN]

@[simp] theorem instL_id (ls : Param ℓ → Level ℓ') :
    (id : Subst ζ ℓ n n){ls} = id := rfl

@[simp] theorem instL_append {a b : Nat} (ls : Param ℓ → Level ℓ')
    (σ₁ : Subst ζ ℓ a n) (σ₂ : Subst ζ ℓ b n) :
    (Fin.append σ₁ σ₂){ls} = Fin.append σ₁{ls} σ₂{ls} :=
  Fin.append_comp σ₁ σ₂ (·{ls})

@[simp] theorem instL_lift (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ m n) :
    σ.lift{ls} = Subst.lift σ{ls} := by
  funext v
  simp [lift, Expr.wk, Expr.wkFrom]
  split
  · exact Expr.instL_rename ls _ _
  · rfl

@[simp] theorem instL_liftN (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ m n) (k : Nat) :
    (σ.liftN k){ls} = Subst.liftN σ{ls} k := by
  induction k <;> simp_all!

@[simp] theorem instL_extend (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ m n)
    (e : Expr ζ ℓ n) :
    (σ.extend e){ls} = Subst.extend σ{ls} e{ls} :=
  Fin.comp_snoc (·{ls}) σ e

end Subst

@[simp] def Expr.subst {n m : Nat} (σ : Subst ζ ℓ m n) : Expr ζ ℓ m → Expr ζ ℓ n
  | .var v => σ v
  | .sort u => .sort u
  | .const η ls => .const η ls
  | .ind η s us ps is =>
    .ind η s us (fun i => (ps i).subst σ) fun i => (is i).subst σ
  | .ctor η s c us ps fds =>
    .ctor η s c us (fun i => (ps i).subst σ) fun i => (fds i).subst σ
  | .proj idx maj => .proj idx (maj.subst σ)
  | .recr η k us ps u ms mins is maj =>
    .recr η k us (fun i => (ps i).subst σ) u (fun k => (ms k).subst σ)
      (fun g s c => (mins g s c).subst σ) (fun i => (is i).subst σ) (maj.subst σ)
  | .quot η l α r => .quot η l (α.subst σ) (r.subst σ)
  | .quotMk η l α r a =>
    .quotMk η l (α.subst σ) (r.subst σ) (a.subst σ)
  | .quotLift η l₁ l₂ α r β f h a =>
    .quotLift η l₁ l₂ (α.subst σ) (r.subst σ) (β.subst σ)
      (f.subst σ) (h.subst σ) (a.subst σ)
  | .quotInd η l α r β f a =>
    .quotInd η l (α.subst σ) (r.subst σ) (β.subst σ)
      (f.subst σ) (a.subst σ)
  | .app e₁ e₂ => .app (e₁.subst σ) (e₂.subst σ)
  | .lam dom body => .lam (dom.subst σ) (body.subst σ.lift)
  | .forallE dom cod => .forallE (dom.subst σ) (cod.subst σ.lift)
  | .letE type value body =>
      .letE (type.subst σ) (value.subst σ) (body.subst σ.lift)

@[simp] theorem Expr.subst_id (e : Expr ζ ℓ n) : e.subst Subst.id = e := by
  induction e with
  | var => rfl
  | _ => simp [*]

@[simp] theorem Expr.subst_vars (ρ : Ren m n) (e : Expr ζ ℓ m) :
    e.subst (fun v => .var (ρ v)) = e.rename ρ := by
  induction e generalizing n <;> simp [*]

@[simp] theorem Expr.subst_rename (ρ : Ren n k) (σ : Subst ζ ℓ m n)
    (e : Expr ζ ℓ m) :
    (e.subst σ).rename ρ = e.subst (σ.rename ρ) := by
  induction e generalizing n k <;>
    simp [Subst.rename, *]

@[simp] theorem Expr.rename_subst (σ : Subst ζ ℓ n k) (ρ : Ren m n)
    (e : Expr ζ ℓ m) :
    (e.rename ρ).subst σ = e.subst (σ.precomp ρ) := by
  induction e generalizing n k <;>
    simp [Subst.precomp, *]

@[simp] theorem Expr.map_subst (pre : Sigs.Prefix ζ₁ ζ₂)
    (σ : Subst ζ₁ ℓ m n) (e : Expr ζ₁ ℓ m) :
    (e.subst σ).map pre =
      (e.map pre).subst (σ.map pre) := by
  induction e generalizing n <;>
    simp [Subst.map, *]

def Expr.inst (e' : Expr ζ ℓ (n + 1)) (value : Expr ζ ℓ n) : Expr ζ ℓ n :=
  e'.subst (Subst.id.extend value)

@[simp] theorem Expr.map_inst (pre : Sigs.Prefix ζ₁ ζ₂)
    (e' : Expr ζ₁ ℓ (n + 1)) (value : Expr ζ₁ ℓ n) :
    (e'.inst value).map pre =
      (e'.map pre).inst (value.map pre) := by
  simp [Expr.inst]

@[simp] theorem Expr.instL_subst (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ m n)
    (e : Expr ζ ℓ m) :
    (e.subst σ){ls} = e{ls}.subst σ{ls} := by
  change (e.subst σ).instL ls = (e.instL ls).subst σ{ls}
  induction e generalizing n with
  | var => rfl
  | _ => simp [*]

@[simp] theorem Expr.instL_inst (ls : Param ℓ → Level ℓ') (e' : Expr ζ ℓ (n + 1))
    (e : Expr ζ ℓ n) :
    (e'.inst e){ls} = e'{ls}.inst e{ls} := by
  simp [inst]

@[simp, reducible] def Subst.comp (σ₁ : Subst ζ ℓ m n) (σ₂ : Subst ζ ℓ n p) : Subst ζ ℓ m p :=
  fun v => (σ₁ v).subst σ₂

@[simp] theorem Subst.map_comp (pre : Sigs.Prefix ζ₁ ζ₂)
    (σ₁ : Subst ζ₁ ℓ m n) (σ₂ : Subst ζ₁ ℓ n p) :
    (σ₁.comp σ₂).map pre = (σ₁.map pre).comp (σ₂.map pre) :=
  funext fun i => Expr.map_subst pre σ₂ (σ₁ i)

@[simp] theorem Subst.instL_comp (ls : Param ℓ → Level ℓ')
    (σ₁ : Subst ζ ℓ m n) (σ₂ : Subst ζ ℓ n p) :
    (σ₁.comp σ₂){ls} = Subst.comp σ₁{ls} σ₂{ls} :=
  funext fun i => Expr.instL_subst ls σ₂ (σ₁ i)

@[simp] theorem Subst.id_comp (σ : Subst ζ ℓ m n) :
    Subst.id.comp σ = σ := rfl

@[simp] theorem Subst.comp_id (σ : Subst ζ ℓ m n) :
    σ.comp Subst.id = σ :=
  funext fun v => Expr.subst_id (σ v)

@[simp] theorem Expr.wk_subst_lift (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ m) :
    e.wk.subst σ.lift = (e.subst σ).wk := by
  rw [Expr.wk, Expr.wkFrom, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.subst_rename]
  congr 1
  funext v
  simp [Subst.precomp, Subst.rename, Ren.wkFrom, Expr.wk, Expr.wkFrom]

@[simp] theorem Subst.lift_comp (σ₁ : Subst ζ ℓ m n) (σ₂ : Subst ζ ℓ n p) :
    σ₁.lift.comp σ₂.lift = (σ₁.comp σ₂).lift := by
  funext v
  by_cases h : v.val < m
  · simp [Subst.lift, h]
  · have hv : v = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    subst v
    simp [Subst.lift]

@[simp] theorem Subst.liftN_comp (σ₁ : Subst ζ ℓ m n) (σ₂ : Subst ζ ℓ n p) (k : Nat) :
    (σ₁.liftN k).comp (σ₂.liftN k) = (σ₁.comp σ₂).liftN k := by
  induction k <;> simp_all!

@[simp] theorem Expr.subst_subst (σ₁ : Subst ζ ℓ m n) (σ₂ : Subst ζ ℓ n p)
    (e : Expr ζ ℓ m) :
    (e.subst σ₁).subst σ₂ = e.subst (σ₁.comp σ₂) := by
  induction e generalizing n p <;> simp [*]

theorem Subst.comp_assoc (σ₁ : Subst ζ ℓ k m) (σ₂ : Subst ζ ℓ m n) (σ₃ : Subst ζ ℓ n p) :
    (σ₁.comp σ₂).comp σ₃ = σ₁.comp (σ₂.comp σ₃) :=
  funext fun i => Expr.subst_subst σ₂ σ₃ (σ₁ i)

end Metalean
