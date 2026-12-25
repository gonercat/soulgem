/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Level.Quot.Order
public import Metalean.Syntax.Substitution.Basic

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs} {ℓ ℓ' ℓ'' n m k : Nat} {ι : IndSig}

@[simp] theorem Subst.wk_map (pre : Sigs.Prefix ζ₁ ζ₂) :
    (Subst.wk : Subst ζ₁ ℓ n (n + 1)).map pre = Subst.wk := rfl

@[simp] theorem Subst.wk_instL (ls : Param ℓ → Level ℓ') :
    (Subst.wk : Subst ζ ℓ n (n + 1)){ls} = Subst.wk := rfl

@[simp] theorem Subst.wkN_map (pre : Sigs.Prefix ζ₁ ζ₂) (k : Nat) :
    (Subst.wkN (ℓ := ℓ) (n := n) k).map pre = Subst.wkN k := rfl

@[simp] theorem Subst.wkN_instL (ls : Param ℓ → Level ℓ') (k : Nat) :
    (Subst.wkN (ζ := ζ) (ℓ := ℓ) (n := n) k){ls} = Subst.wkN k := rfl

@[simp] theorem Subst.map_refl (σ : Subst ζ ℓ n m) : σ.map .refl = σ :=
  funext fun v => (σ v).map_refl

@[simp] theorem Subst.map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃) (σ : Subst ζ₁ ℓ n m) :
    (σ.map pre₁).map pre₂ = σ.map (pre₁.trans pre₂) :=
  funext fun v => (σ v).map_map pre₁ pre₂

/-- How a field recurses: it is a function to a type of class `k` at indices `is`, or it is not recursive. -/
inductive Form (ζ : Sigs) (ℓ : Nat) {K : Type} (α : K → Nat) : Nat → Type
  | const {n : Nat} : Form ζ ℓ α n
  | pi {n : Nat} (A : Expr ζ ℓ n) (φ : Form ζ ℓ α (n + 1)) : Form ζ ℓ α n
  | recur {n : Nat} (k : K) (is : Subst ζ ℓ (α k) n) : Form ζ ℓ α n

namespace Form

variable {K : Type} {α : K → Nat}

def map (pre : Sigs.Prefix ζ₁ ζ₂) {n : Nat} : Form ζ₁ ℓ α n → Form ζ₂ ℓ α n
  | .const => .const
  | .pi A φ => .pi (A.map pre) (φ.map pre)
  | .recur k is => .recur k (is.map pre)

def instL (ls : Param ℓ → Level ℓ') {n : Nat} : Form ζ ℓ α n → Form ζ ℓ' α n
  | .const => .const
  | .pi A φ => .pi A{ls} (φ.instL ls)
  | .recur k is => .recur k is{ls}

instance : InstLevel (Param ℓ → Level ℓ') (Form ζ ℓ α n) (Form ζ ℓ' α n) := ⟨fun ls φ => φ.instL ls⟩

def subst {n m : Nat} (σ : Subst ζ ℓ n m) : Form ζ ℓ α n → Form ζ ℓ α m
  | .const => .const
  | .pi A φ => .pi (A.subst σ) (φ.subst σ.lift)
  | .recur k is => .recur k (is.comp σ)

@[simp] theorem map_refl (φ : Form ζ ℓ α n) : φ.map .refl = φ := by
  induction φ <;> simp [map, *]

@[simp] theorem map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃) (φ : Form ζ₁ ℓ α n) :
    (φ.map pre₁).map pre₂ = φ.map (pre₁.trans pre₂) := by
  induction φ <;> simp [map, *]

@[simp] theorem map_instL (pre : Sigs.Prefix ζ₁ ζ₂) (ls : Param ℓ → Level ℓ') (φ : Form ζ₁ ℓ α n) :
    φ{ls}.map pre = (φ.map pre){ls} := by
  change (φ.instL ls).map pre = (φ.map pre).instL ls
  induction φ <;> simp [instL, map, funext_iff, *]

@[simp] theorem instL_instL (ls₁ : Param ℓ → Level ℓ') (ls₂ : Param ℓ' → Level ℓ'')
    (φ : Form ζ ℓ α n) : φ{ls₁}{ls₂} = φ{ls₁{ls₂}} := by
  change (φ.instL ls₁).instL ls₂ = φ.instL ls₁{ls₂}
  induction φ <;> simp [instL, funext_iff, *]

@[simp] theorem subst_id (φ : Form ζ ℓ α n) : φ.subst Subst.id = φ := by
  induction φ <;> simp [subst, *]

@[simp] theorem subst_subst {p : Nat} (σ : Subst ζ ℓ n m) (τ : Subst ζ ℓ m p) (φ : Form ζ ℓ α n) :
    (φ.subst σ).subst τ = φ.subst (σ.comp τ) := by
  induction φ generalizing m p <;> simp [subst, Subst.comp_assoc, *]

@[simp] theorem map_subst (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ n m) (φ : Form ζ₁ ℓ α n) :
    (φ.subst σ).map pre = (φ.map pre).subst (σ.map pre) := by
  induction φ generalizing m <;> simp [subst, map, *]

@[simp] theorem instL_subst (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ n m) (φ : Form ζ ℓ α n) :
    (φ.subst σ){ls} = φ{ls}.subst σ{ls} := by
  change (φ.subst σ).instL ls = (φ.instL ls).subst σ{ls}
  induction φ generalizing m <;> simp [subst, instL, *]

end Form

/-- Mutual types over a context. In their constructors the variables `n, …, n + nsorts - 1` are the types. -/
structure Group (ζ : Sigs) (ℓ n : Nat) (G : GSig) where
  indices (s : Fin G.nsorts) : Ctx ζ ℓ n (n + G.nindices s)
  level : Level ℓ
  fieldLevel (s : Fin G.nsorts) (c : Fin (G.nctors s)) : Fin (G.nfields s c) → Level ℓ
  type (s : Fin G.nsorts) (c : Fin (G.nctors s)) (f : Fin (G.nfields s c)) :
    Expr ζ ℓ (n + G.nsorts + f.val)
  target (s : Fin G.nsorts) (c : Fin (G.nctors s)) : Subst ζ ℓ (G.nindices s) (n + G.nsorts + G.nfields s c)

structure IndArgs (ζ : Sigs) (ℓ n : Nat) (ι : IndSig) where
  head : Head ζ (.inductive ι)
  levels : Fin ι.nlevels → Level ℓ
  params : Subst ζ ℓ ι.nparams n

/-- `inst`: the container instances through which the block is nested. `forms`: how the fields recurse, those of the instances included. -/
structure Inductive (ζ : Sigs) (ι : IndSig) where
  params : Ctx ζ ι.nlevels 0 ι.nparams
  types : Group ζ ι.nlevels ι.nparams ι.types
  inst (g : Fin ι.ninsts) : IndArgs ζ ι.nlevels (ι.nparams + ι.nsorts) (ι.insts g)
  forms (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) :
    (f : Fin ((ι.sigOf g).nfields s c)) → Form ζ ι.nlevels ι.ar (ι.nparams + f.val)

namespace Group

variable {G : GSig}

def map (pre : Sigs.Prefix ζ₁ ζ₂) (S : Group ζ₁ ℓ n G) : Group ζ₂ ℓ n G where
  indices s := (S.indices s).map pre
  level := S.level
  fieldLevel := S.fieldLevel
  type s c f := (S.type s c f).map pre
  target s c := (S.target s c).map pre

@[simp] theorem map_refl (S : Group ζ ℓ n G) : S.map .refl = S := by
  simp [map]

@[simp] theorem map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃) (S : Group ζ₁ ℓ n G) :
    (S.map pre₁).map pre₂ = S.map (pre₁.trans pre₂) := by
  simp [map]

def fams (S : Group ζ ℓ n G) : Ctx ζ ℓ n (n + G.nsorts) :=
  Ctx.ofTypes fun s => (S.indices s).pi (.sort S.level)

def tele (S : Group ζ ℓ n G) (s : Fin G.nsorts) (c : Fin (G.nctors s)) (count : Nat)
    (h : count ≤ G.nfields s c) : Ctx ζ ℓ (n + G.nsorts) (n + G.nsorts + count) :=
  Ctx.ofEntries fun f : Fin count => S.type s c (f.castLE h)

def inst (S : Group ζ ℓ m G) (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ' m n) : Group ζ ℓ' n G where
  indices s := (S.indices s){ls}.substN σ _
  level := S.level{ls}
  fieldLevel s c := (S.fieldLevel s c){ls}
  type s c f := (S.type s c f){ls}.subst ((σ.liftN G.nsorts).liftN f.val)
  target s c := Subst.comp (S.target s c){ls} ((σ.liftN G.nsorts).liftN _)

end Group

namespace IndArgs

abbrev subst (σ : Subst ζ ℓ n m) (a : IndArgs ζ ℓ n ι) : IndArgs ζ ℓ m ι where
  head := a.head
  levels := a.levels
  params := a.params.comp σ

def map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι) : IndArgs ζ₂ ℓ n ι where
  head := a.head.map pre
  levels := a.levels
  params := a.params.map pre

section

variable (σ : Subst ζ ℓ n m) (a : IndArgs ζ ℓ n ι) (pre : Sigs.Prefix ζ₁ ζ₂) (b : IndArgs ζ₁ ℓ n ι)

@[simp] theorem subst_head : (a.subst σ).head = a.head := rfl
@[simp] theorem subst_levels : (a.subst σ).levels = a.levels := rfl
@[simp] theorem subst_params : (a.subst σ).params = a.params.comp σ := rfl
@[simp] theorem map_head : (b.map pre).head = b.head.map pre := rfl
@[simp] theorem map_levels : (b.map pre).levels = b.levels := rfl
@[simp] theorem map_params : (b.map pre).params = b.params.map pre := rfl

end

def instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) : IndArgs ζ ℓ' n ι where
  head := a.head
  levels := a.levels{ls}
  params := a.params{ls}

instance : InstLevel (Param ℓ → Level ℓ') (IndArgs ζ ℓ n ι) (IndArgs ζ ℓ' n ι) := ⟨instL⟩

@[simp] theorem map_refl (a : IndArgs ζ ℓ n ι) : a.map .refl = a := by
  simp [map]

@[simp] theorem map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃) (a : IndArgs ζ₁ ℓ n ι) :
    (a.map pre₁).map pre₂ = a.map (pre₁.trans pre₂) := by
  simp [map]

@[simp] theorem map_subst (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ n m) (a : IndArgs ζ₁ ℓ n ι) :
    (a.subst σ).map pre = (a.map pre).subst (σ.map pre) := by
  simp [subst, map]

@[simp] theorem head_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) : a{ls}.head = a.head := rfl

@[simp] theorem levels_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) :
    a{ls}.levels = a.levels{ls} := rfl

@[simp] theorem params_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) :
    a{ls}.params = a.params{ls} := rfl

@[simp] theorem map_instL (pre : Sigs.Prefix ζ₁ ζ₂) (ls : Param ℓ → Level ℓ') (a : IndArgs ζ₁ ℓ n ι) :
    a{ls}.map pre = (a.map pre){ls} := by
  change (a.instL ls).map pre = (a.map pre).instL ls
  simp [instL, map, funext_iff]

@[simp] theorem instL_instL (ls₁ : Param ℓ → Level ℓ') (ls₂ : Param ℓ' → Level ℓ'') (a : IndArgs ζ ℓ n ι) :
    a{ls₁}{ls₂} = a{ls₁{ls₂}} := by
  change (a.instL ls₁).instL ls₂ = a.instL ls₁{ls₂}
  simp [instL, InstLevel.inst_tuple]

@[simp] theorem instL_subst (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ n m) (a : IndArgs ζ ℓ n ι) :
    (a.subst σ){ls} = a{ls}.subst σ{ls} := by
  change (a.subst σ).instL ls = (a.instL ls).subst σ{ls}
  simp [subst, instL]

@[simp] theorem subst_id (a : IndArgs ζ ℓ n ι) : a.subst Subst.id = a := by
  simp [subst]

@[simp] theorem subst_subst (σ : Subst ζ ℓ n m) (τ : Subst ζ ℓ m k) (a : IndArgs ζ ℓ n ι) :
    (a.subst σ).subst τ = a.subst (σ.comp τ) := by
  simp [subst, Subst.comp_assoc]

def ind (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) n) : Expr ζ ℓ n :=
  .ind a.head s a.levels a.params is

def ctor (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Subst ζ ℓ (ι.nfields s c) n) : Expr ζ ℓ n :=
  .ctor a.head s c a.levels a.params fs

@[simp] theorem ind_subst (σ : Subst ζ ℓ n m) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) : (a.ind s is).subst σ = (a.subst σ).ind s (is.comp σ) := rfl

@[simp] theorem ind_map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ₁ ℓ (ι.nindices s) n) : (a.ind s is).map pre = (a.map pre).ind s (is.map pre) := rfl

@[simp] theorem ind_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) : (a.ind s is){ls} = a{ls}.ind s is{ls} := rfl

@[simp] theorem ctor_subst (σ : Subst ζ ℓ n m) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fs : Subst ζ ℓ (ι.nfields s c) n) :
    (a.ctor s c fs).subst σ = (a.subst σ).ctor s c (fs.comp σ) := rfl

@[simp] theorem ctor_map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fs : Subst ζ₁ ℓ (ι.nfields s c) n) :
    (a.ctor s c fs).map pre = (a.map pre).ctor s c (fs.map pre) := rfl

@[simp] theorem ctor_instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (fs : Subst ζ ℓ (ι.nfields s c) n) :
    (a.ctor s c fs){ls} = a{ls}.ctor s c fs{ls} := rfl

end IndArgs

namespace Inductive

def map (pre : Sigs.Prefix ζ₁ ζ₂) (I : Inductive ζ₁ ι) : Inductive ζ₂ ι where
  params := I.params.map pre
  types := I.types.map pre
  inst g := (I.inst g).map pre
  forms g s c f := (I.forms g s c f).map pre

@[simp] theorem map_refl (I : Inductive ζ ι) : I.map .refl = I := by
  simp [map]

@[simp] theorem map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃) (I : Inductive ζ₁ ι) :
    (I.map pre₁).map pre₂ = I.map (pre₁.trans pre₂) := by
  simp [map]

abbrev level (I : Inductive ζ ι) : Level ι.nlevels := I.types.level

abbrev indices (I : Inductive ζ ι) (s : Fin ι.nsorts) : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.nindices s) :=
  I.types.indices s

def argTele (I : Inductive ζ ι) (s : Fin ι.nsorts) : Ctx ζ ι.nlevels 0 (ι.nparams + ι.nindices s) :=
  I.params ++ I.indices s

variable (I : Inductive ζ ι) (pre : Sigs.Prefix ζ ζ₂) (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts)
  (ps : Subst ζ ℓ ι.nparams n) (is : Subst ζ ℓ (ι.nindices s) n) (ls' : Param ℓ → Level ℓ')

def paramType (f : Fin ι.nparams) : Expr ζ ℓ n :=
  (I.params.entry (Nat.zero_le f.val) f.isLt){ls}.subst
    fun previous : Fin f.val => ps (previous.castLE (by omega))

def indexType (f : Fin (ι.nindices s)) : Expr ζ ℓ n :=
  ((I.indices s).proj f){ls}.subst
    (Fin.append ps fun previous => is (previous.castLE f.isLt.le))

def indexTele : Ctx ζ ℓ n (n + ι.nindices s) :=
  (I.indices s){ls}.substN ps (ι.nindices s)

@[simp] theorem paramType_map (f : Fin ι.nparams) :
    (I.paramType ls ps f).map pre = (I.map pre).paramType ls (fun i => (ps i).map pre) f := by
  simp [paramType]
  rfl

@[simp] theorem indexType_map (f : Fin (ι.nindices s)) :
    (I.indexType ls s ps is f).map pre =
      (I.map pre).indexType ls s (fun i => (ps i).map pre) (fun i => (is i).map pre) f := by
  simp [indexType, map, Group.map]

@[simp] theorem paramType_instL (f : Fin ι.nparams) :
    (I.paramType ls ps f){ls'} = I.paramType ls{ls'} ps{ls'} f := by
  simp [paramType]
  rfl

@[simp] theorem indexType_instL (f : Fin (ι.nindices s)) :
    (I.indexType ls s ps is f){ls'} = I.indexType ls{ls'} s ps{ls'} is{ls'} f := by
  simp [indexType]
  rfl

@[simp] theorem indexTele_map :
    (I.indexTele ls s ps).map pre = (I.map pre).indexTele ls s fun i => (ps i).map pre :=
  (Ctx.map_substN pre ps _ _).trans
    (congrArg (Ctx.substN _ _) ((I.indices s).map_instL pre ls))

@[simp] theorem indexTele_instL :
    (I.indexTele ls s ps){ls'} = I.indexTele ls{ls'} s ps{ls'} := by
  simp [indexTele]
  rfl

def LevelOK (l : Level ι.nlevels) : Prop := I.level = .zero ∨ l ≤ I.level

end Inductive

end Metalean
