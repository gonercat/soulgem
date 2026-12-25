/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Typing.Defs

@[expose] public section

/-! The rule for blocks of mutual and nested types. An occurrence of a container at arguments that mention the types of the block is judged
with these arguments put into the constructors of the container. -/

namespace Metalean

variable {ζ : Sigs} {ℓ n m : Nat}

abbrev TypingRel (ζ : Sigs) (ℓ : Nat) :=
  {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop

abbrev typing (E : Env ζ) : TypingRel ζ ℓ := fun Γ a b t => E[Γ] ⊢ a ≡ b : t

variable (J : TypingRel ζ ℓ)

structure ArgsEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) {ι : IndSig} (a a' : IndArgs ζ ℓ n ι) : Prop where
  head : a.head = a'.head
  levels : a.levels = a'.levels
  params : ∀ p, J Γ (a.params p) (a'.params p) ((a.block E).paramType a.levels a.params p)

variable {ι : IndSig}

inductive Role (ζ : Sigs) (ι : IndSig) (n : Nat) where
  | param (v : Var ι.nparams)
  | type (k : ι.Cls)
  | field (φ : Form ζ ι.nlevels ι.ar n)

namespace Role

def subst (σ : Subst ζ ι.nlevels n m) : Role ζ ι n → Role ζ ι m
  | .param v => .param v
  | .type k => .type k
  | .field φ => .field (φ.subst σ)

/-- Not a type of the block. Indices may mention recursive fields: their values stay when the types grow. -/
def Fixed : Role ζ ι n → Prop
  | .type _ => False
  | _ => True

/-- Not a type of the block and not a recursive field, whose type grows with the types of the block. -/
def Plain : Role ζ ι n → Prop
  | .param _ | .field .const => True
  | _ => False

end Role

abbrev Roles (ζ : Sigs) (ι : IndSig) (n : Nat) := Var n → Role ζ ι n

namespace Roles

def bind (R : Roles ζ ι n) (g : ι.Grp) : Roles ζ ι (n + (ι.sigOf g).nsorts) :=
  Fin.append (fun v => (R v).subst (Subst.wkN _)) fun s => .type ⟨g, s⟩

def fields (R : Roles ζ ι n) (count : Nat) (φ : (f : Fin count) → Form ζ ι.nlevels ι.ar (n + f.val)) :
    Roles ζ ι (n + count) :=
  Fin.append (fun v => (R v).subst (Subst.wkN _)) fun f =>
    .field ((φ f).subst fun v => .var (v.castLE (by omega)))

def snoc (R : Roles ζ ι n) : Roles ζ ι (n + 1) :=
  Fin.snoc (fun v => (R v).subst Subst.wk) (.field .const)

end Roles

namespace Inductive

variable (E : Env ζ) (I : Inductive ζ ι)

def ctx : Ctx ζ ι.nlevels 0 (ι.nparams + ι.nsorts) := I.params ++ I.types.fams

@[reducible] def amb (ι : IndSig) : ι.Grp → Nat
  | none => ι.nparams
  | some _ => ι.nparams + ι.nsorts

def ambCtx : (g : ι.Grp) → Ctx ζ ι.nlevels 0 (amb ι g)
  | none => I.params
  | some _ => I.ctx

def ambRoles : (g : ι.Grp) → Roles ζ ι (amb ι g)
  | none => .param
  | some _ => Roles.bind .param none

def group : (g : ι.Grp) → Group ζ ι.nlevels (amb ι g) (ι.sigOf g).types
  | none => I.types
  | some g => ((I.inst g).block E).types.inst (I.inst g).levels (I.inst g).params

def groupForm (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
    (f : Fin ((ι.sigOf g).nfields s c)) :
    Form ζ ι.nlevels ι.ar (amb ι g + (ι.sigOf g).nsorts + f.val) :=
  (I.forms g s c f).subst (Fin.append
    (fun v => .var (((v.castLE (by cases g <;> simp [amb])).castAdd _).castAdd _))
    fun j => .var (j.natAdd _))

def former : ι.Cls → Expr ζ ι.nlevels (ι.nparams + ι.nsorts)
  | ⟨none, s⟩ => .var (s.natAdd _)
  | ⟨some g, s⟩ => (I.inst g).former E s

def close (R : Roles ζ ι n) : Subst ζ ι.nlevels n (ι.nparams + ι.nsorts) := fun v =>
  match R v with
  | .param v => .var (v.castAdd _)
  | .type k => I.former E k
  | .field _ => .prop

def embed (ζ : Sigs) (ι : IndSig) (g : ι.Grp) (count : Nat) :
    Subst ζ ι.nlevels (ι.nparams + ι.nsorts) (amb ι g + (ι.sigOf g).nsorts + count) := fun v =>
  .var ((v.castLE (by cases g <;> simp [amb])).castAdd _)

def classIndexType (σ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) n) (k : ι.Cls)
    (is : Subst ζ ι.nlevels (ι.ar k) n) (i : Fin (ι.ar k)) : Expr ζ ι.nlevels n :=
  (((I.group E k.1).indices k.2).proj i).subst (Fin.append
    (fun v => σ (v.castLE (by cases k.1 <;> simp [amb]))) fun j => is (j.castLE i.isLt.le))

inductive FormEq (J : TypingRel ζ ι.nlevels) : {n : Nat} → Ctx ζ ι.nlevels 0 n →
    Subst ζ ι.nlevels (ι.nparams + ι.nsorts) n → Form ζ ι.nlevels ι.ar n → Form ζ ι.nlevels ι.ar n → Prop
  | const {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {σ} : FormEq J Γ σ .const .const
  | pi {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {σ A A' φ φ' u} :
    J Γ A A' (.sort u) → FormEq J (Γ.snoc A) (σ.comp Subst.wk) φ φ' → FormEq J Γ σ (.pi A φ) (.pi A' φ')
  | recur {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {σ k is is'} :
    (∀ i, J Γ (is i) (is' i) (I.classIndexType E σ k is i)) → FormEq J Γ σ (.recur k is) (.recur k is')

structure Restrict (Γ : Ctx ζ ι.nlevels 0 n) (R : Roles ζ ι n) (Γ₀ : Ctx ζ ι.nlevels 0 m)
    (R₀ : Roles ζ ι m) (ρ : Ren m n) : Prop where
  types : ∀ v, Γ.get (ρ v) = (Γ₀.get v).rename ρ
  roles : ∀ v, match R₀ v with
    | .param w => R (ρ v) = .param w
    | .type k => R (ρ v) = .type k
    | .field _ => False

variable (J : TypingRel ζ ι.nlevels)

mutual

/-- `t : Sort u` is positive in the types of the block and recurses as the form says. -/
inductive Pos : {n : Nat} → Ctx ζ ι.nlevels 0 n → Roles ζ ι n → Expr ζ ι.nlevels n → Level ι.nlevels →
    Form ζ ι.nlevels ι.ar n → Prop
  | const {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R t u} (e : Expr ζ ι.nlevels n) :
    J Γ t e (.sort u) → e.Only (fun v => (R v).Plain) → Pos Γ R t u .const
  | pi {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R t φ} (A : Expr ζ ι.nlevels n)
    (b : Expr ζ ι.nlevels (n + 1)) (v w) :
    J Γ t (.forallE A b) (.sort (.imax v w)) → J Γ A A (.sort v) → A.Only (fun v => (R v).Plain) →
    Pos (Γ.snoc A) R.snoc b w φ → Pos Γ R t (.imax v w) (.pi A φ)
  | type {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R t u} (x : Var n) (k : ι.Cls) (is) :
    J Γ t ((Expr.var x).apps is) (.sort u) → R x = .type k →
    (∀ i, (is i).Only fun v => (R v).Fixed) → Pos Γ R t u (.recur k is)
  | nest {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R t} {m : Nat} {Γ₀ : Ctx ζ ι.nlevels 0 m}
    {R₀ : Roles ζ ι m} (ρ : Ren m n) (g : Fin ι.ninsts) (a : IndArgs ζ ι.nlevels m (ι.insts g)) (s) (is) :
    J Γ t ((a.subst fun v => .var (ρ v)).ind s is) (.sort I.level) →
    ArgsEq J E Γ (a.subst fun v => .var (ρ v)) (a.subst fun v => .var (ρ v)) →
    (∀ i, (is i).Only fun v => (R v).Fixed) →
    Restrict Γ R Γ₀ R₀ ρ →
    (∀ v, J I.ctx (I.close E R₀ v) (I.close E R₀ v) ((Γ₀.get v).subst (I.close E R₀))) →
    ArgsEq J E I.ctx (a.subst (I.close E R₀)) (I.inst g) →
    GroupPos Γ₀ R₀ (some g) ((a.block E).types.inst a.levels a.params) (I.close E R₀) →
    Pos Γ R t I.level (.recur ⟨some g, s⟩ is)

/-- Every field of every constructor is positive and recurses as the block states, and the target indices do not mention the types. -/
inductive GroupPos : {n : Nat} → Ctx ζ ι.nlevels 0 n → Roles ζ ι n → (g : ι.Grp) →
    Group ζ ι.nlevels n (ι.sigOf g).types → Subst ζ ι.nlevels n (amb ι g) → Prop
  | mk {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R} {g : ι.Grp} {S : Group ζ ι.nlevels n (ι.sigOf g).types} {σ}
    (φ : ∀ s c (f : Fin ((ι.sigOf g).nfields s c)),
      Form ζ ι.nlevels ι.ar (n + (ι.sigOf g).nsorts + f.val)) :
    (∀ s c f, Pos (Γ ++ S.fams ++ S.tele s c f.val f.isLt.le)
      ((R.bind g).fields f.val fun j => φ s c (j.castLE f.isLt.le)) (S.type s c f) (S.fieldLevel s c f)
      (φ s c f)) →
    (∀ s c i, ∃ e t, J (Γ ++ S.fams ++ S.tele s c _ le_rfl) (S.target s c i) e t ∧
      e.Only fun v => ((R.bind g).fields _ (φ s c) v).Fixed) →
    (∀ s c f, I.FormEq E J (I.ambCtx g ++ (I.group E g).fams ++ (I.group E g).tele s c f.val f.isLt.le)
      (embed ζ ι g f.val)
      ((φ s c f).subst ((σ.liftN _).liftN _)) (I.groupForm g s c f)) →
    GroupPos Γ R g S σ

end

end Inductive

def TypedTele (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n m) : Prop :=
  Δ.Forall fun Δ' t => ∃ u, J (Γ ++ Δ') t t (.sort u)

structure BlockWF (J : TypingRel ζ ι.nlevels) (E : Env ζ) (I : Inductive ζ ι) : Prop where
  params : TypedTele J .nil I.params
  indices : ∀ s, TypedTele J I.params (I.indices s)
  fields : ∀ s c f, J (I.ctx ++ I.types.tele s c f.val f.isLt.le) (I.types.type s c f) (I.types.type s c f)
    (.sort (I.types.fieldLevel s c f))
  levelOK : ∀ s c f, I.LevelOK (I.types.fieldLevel s c f)
  targets : ∀ s c i, J (I.ctx ++ I.types.tele s c _ le_rfl) (I.types.target s c i) (I.types.target s c i)
    (((I.indices s).proj i).subst (Fin.append
      (fun v => .var ((v.castAdd _).castAdd _)) fun j => I.types.target s c (j.castLE i.isLt.le)))
  insts : ∀ g, ArgsEq J E I.ctx (I.inst g) (I.inst g)
  levels : ∀ g, ((I.inst g).block E).level{(I.inst g).levels} = I.level
  positive : ∀ g, I.GroupPos E J (I.ambCtx g) (Inductive.ambRoles g) g (I.group E g) Subst.id
  eta : ∀ s, ι.eta s → ι.nctors s = 1 ∧ ι.nindices s = 0 ∧
    ∀ c f, I.forms none s c f = .const ∧ I.types.fieldLevel s c f ≤ I.level

abbrev InductiveWF (E : Env ζ) (I : Inductive ζ ι) : Prop := BlockWF (typing E) E I

end Metalean
