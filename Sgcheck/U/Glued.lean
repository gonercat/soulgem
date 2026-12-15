import Sgcheck.U.Gen
import Sgcheck.U.PiInjChain

/-! # A glued observation model for environments with no declared defeqs (blueprint layers 1-4)

Every term is read, under a syntactic substitution `σ` into a fixed base context `K.Γ` and a semantic
environment `ρ`, as a set of finite observation tokens. Tokens are glued to syntax: a Π-type's head token
`pi A B` carries the domain and body themselves, and a function token `lam D t x y` carries the argument `t`
it was applied to, so the model can name syntactic classes before unique typing is known.

Soundness (`sound`) says defeq terms have the same observations under related substitutions, and that the
raw observations of a term are realizable at its type's observations (`RealAt`). Proof irrelevance holds
because nothing is realizable at a type whose own observations are realizable at `Prop` (`RealAt.prop_empty`).
At the identity substitution the head tokens give chain inversion (`injChain_of_noExtra`).

This file covers the fragment with no `extra` rule: every constant is opaque and observes nothing. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr

theorem lv_refl {l : VLevel} : l ≈ l := VLevel.equiv_def'.2 rfl
theorem lv_symm {a b : VLevel} (h : a ≈ b) : b ≈ a :=
  VLevel.equiv_def'.2 (VLevel.equiv_def'.1 h).symm
theorem lv_trans {a b c : VLevel} (h1 : a ≈ b) (h2 : b ≈ c) : a ≈ c :=
  VLevel.equiv_def'.2 ((VLevel.equiv_def'.1 h1).trans (VLevel.equiv_def'.1 h2))

theorem lvs_refl : ∀ ls : List VLevel, List.Forall₂ (· ≈ ·) ls ls
  | [] => .nil
  | _ :: ls => .cons lv_refl (lvs_refl ls)

theorem lvs_symm {a b : List VLevel} (h : List.Forall₂ (· ≈ ·) a b) : List.Forall₂ (· ≈ ·) b a := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (lv_symm e) ih

theorem lvs_trans {a b c : List VLevel} (h1 : List.Forall₂ (· ≈ ·) a b) (h2 : List.Forall₂ (· ≈ ·) b c) :
    List.Forall₂ (· ≈ ·) a c := by
  induction h1 generalizing c with
  | nil => cases h2; exact .nil
  | cons e _ ih => cases h2 with | cons e' h2 => exact .cons (lv_trans e e') (ih h2)

/-- The fixed final environment, universe count and base context the model is glued to. -/
structure Base where
  env : VEnv
  U : Nat
  Γ : List VExpr
  /-- The inductives with structure η: a value of one is observed only through its fields. -/
  etaT : Name → Prop

variable (K : Base)

/-- Types equal syntactically or joined by a conversion chain in `Γ`. -/
def TyEq (Γ : List VExpr) (A B : VExpr) : Prop := A = B ∨ TyChain K.env K.U Γ A B

/-- Arguments equal syntactically or convertible at `D` in the base context. -/
def TmEq (D t t' : VExpr) : Prop := t = t' ∨ K.env.IsDefEq K.U K.Γ t t' D

/-- Observation tokens. `cod D t C x y`: the Π-type, at an argument `t : D` observed as `x`, has codomain
`C` observed as `y`. `lam D t x y`: the function, applied to such an argument, is observed as `y`. -/
inductive Tok where
  | sort (l : VLevel)
  | pi (A B : VExpr)
  | dom (D : VExpr) (b : Tok)
  | cod (D t C : VExpr) (x : List Tok) (y : Tok)
  | lam (D t : VExpr) (x : List Tok) (y : Tok)
  /-- The head of an inductive type (or `Quot`) `I` in `Sort l`, applied to the arguments `as`, each a
  (type, term) pair. -/
  | ind (I : Name) (l : VLevel) (as : List (VExpr × VExpr))
  /-- The end of a constructor chain: constructor `c ls` of `I`. -/
  | cnil (I c : Name) (ls : List VLevel)
  /-- One field of a constructor value, of type `D`, term `t`, observed as `x`; `rest` holds the later
  fields. Parameters are not in the chain: they come from the type. -/
  | carg (D t : VExpr) (x : List Tok) (rest : Tok)
  /-- At the field prefix `pre` (a chain ending at a `cnil`), the next field has type `C`, observed as `y`. -/
  | fty (pre : Tok) (C : VExpr) (y : Tok)

/-- Type arguments agree: types by `TyEq`, terms by `TmEq`. -/
def ArgsEq (as as' : List (VExpr × VExpr)) : Prop :=
  List.Forall₂ (fun a a' => TyEq K K.Γ a.1 a'.1 ∧ TmEq K a.1 a.2 a'.2) as as'

/-- `CJ x D t X rs`: the `carg`s of `x` at the field `t : D`, their field observations joined in `X` and
their rests listed in `rs`. A constructor value is entailed by the join of several of its chains. -/
inductive CJ : List Tok → VExpr → VExpr → List Tok → List Tok → Prop where
  | nil {x : List Tok} {D t : VExpr} : CJ x D t [] []
  | cons {x : List Tok} {D D' t t' : VExpr} {x' X : List Tok} {r : Tok} {rs : List Tok} :
    .carg D' t' x' r ∈ x → TyEq K K.Γ D D' → TmEq K D t t' → CJ x D t X rs → CJ x D t (x' ++ X) (r :: rs)

mutual
/-- Entailment: `Ent x τ` says the list of tokens `x` entails `τ`. Every kind but `lam` and `carg` is
entailed by one member of `x`; a `lam` is entailed by the join of the outputs of several `lam`s of `x` at one
argument (`LamJ`).
A `carg` is entailed by a join of chains (`CJ`). Inputs and field prefixes are contravariant (`cod`, `lam`,
`fty`); fields are covariant (`carg`). -/
inductive Ent : List Tok → Tok → Prop where
  | sort {x : List Tok} {l l' : VLevel} : .sort l' ∈ x → l ≈ l' → Ent x (.sort l)
  | pi {x : List Tok} {A A' B B' : VExpr} : .pi A' B' ∈ x → TyEq K K.Γ A A' → TyEq K (A :: K.Γ) B B' →
    Ent x (.pi A B)
  | dom {x : List Tok} {D D' : VExpr} {b b' : Tok} : .dom D' b' ∈ x → TyEq K K.Γ D D' → Ent [b'] b →
    Ent x (.dom D b)
  | cod {x : List Tok} {D D' t t' C C' : VExpr} {xin x' : List Tok} {y y' : Tok} : .cod D' t' C' x' y' ∈ x →
    TyEq K K.Γ D D' → TmEq K D t t' → TyEq K K.Γ C C' → (∀ b ∈ x', Ent xin b) → Ent [y'] y →
    Ent x (.cod D t C xin y)
  | lam {x : List Tok} {D t : VExpr} {xin ys : List Tok} {y : Tok} : LamJ x D t xin ys → Ent ys y →
    Ent x (.lam D t xin y)
  | ind {x : List Tok} {I : Name} {l l' : VLevel} {as as' : List (VExpr × VExpr)} : .ind I l' as' ∈ x →
    l ≈ l' → ArgsEq K as as' → Ent x (.ind I l as)
  | cnil {x : List Tok} {I c : Name} {ls ls' : List VLevel} : .cnil I c ls' ∈ x → List.Forall₂ (· ≈ ·) ls ls' →
    Ent x (.cnil I c ls)
  | carg {x : List Tok} {D t : VExpr} {xin X rs : List Tok} {r : Tok} : CJ K x D t X rs →
    (∀ b ∈ xin, Ent X b) → Ent rs r → Ent x (.carg D t xin r)
  | fty {x : List Tok} {pre pre' : Tok} {C C' : VExpr} {y y' : Tok} : .fty pre' C' y' ∈ x → Ent [pre] pre' →
    TyEq K K.Γ C C' → Ent [y'] y → Ent x (.fty pre C y)
/-- `LamJ x D t xin ys`: each element of `ys` is the output of a `lam` of `x` at the argument `t : D`, whose
inputs `xin` entails. -/
inductive LamJ : List Tok → VExpr → VExpr → List Tok → List Tok → Prop where
  | nil {x : List Tok} {D t : VExpr} {xin : List Tok} : LamJ x D t xin []
  | cons {x : List Tok} {D D' t t' : VExpr} {xin x' : List Tok} {y : Tok} {ys : List Tok} :
    .lam D' t' x' y ∈ x → TyEq K K.Γ D D' → TmEq K D t t' → (∀ b ∈ x', Ent xin b) → LamJ x D t xin ys →
    LamJ x D t xin (y :: ys)
end

/-- Downward closure, through finite joins. -/
def Down (P : Tok → Prop) (τ : Tok) : Prop := ∃ x, (∀ b ∈ x, P b) ∧ Ent K x τ

/-- The observations of `Sort l`, up to level equivalence. -/
def Univ (l : VLevel) (τ : Tok) : Prop := ∃ l', τ = .sort l' ∧ l' ≈ l

/-- `CodOK m D t C`: applying a function of type `m` at `t : D` gives a value of type `C`, uniformly in
conversions of the function and of the argument. This is what a `cod` token says about its type. -/
def CodOK (m D t C : VExpr) : Prop :=
  ∀ f f' s, K.env.IsDefEq K.U K.Γ f f' m → K.env.IsDefEq K.U K.Γ s t D →
    K.env.IsDefEq K.U K.Γ (.app f s) (.app f' t) C

/-- The fields of a constructor chain, outermost first, and the token it ends at. -/
def Tok.chain : Tok → List (VExpr × VExpr × List Tok) × Tok
  | .carg D t x r => ((D, t, x) :: r.chain.1, r.chain.2)
  | .sort l => ([], .sort l)
  | .pi A B => ([], .pi A B)
  | .dom D b => ([], .dom D b)
  | .cod D t C x y => ([], .cod D t C x y)
  | .lam D t x y => ([], .lam D t x y)
  | .ind I l as => ([], .ind I l as)
  | .cnil I c ls => ([], .cnil I c ls)
  | .fty pre C y => ([], .fty pre C y)

/-- The chain with fields `fs` ending at `e`. -/
def mkChain (fs : List (VExpr × VExpr × List Tok)) (e : Tok) : Tok := fs.foldr (fun f r => .carg f.1 f.2.1 f.2.2 r) e

/-- Application spines. -/
def appN (f : VExpr) (as : List VExpr) : VExpr := as.foldl .app f

/-- The number of leading `Π` binders. -/
def piArity : VExpr → Nat
  | .forallE _ B => piArity B + 1
  | _ => 0

/-- Peel one `Π` binder per argument, substituting the arguments (as `TelRaw` does): the result type of a
function of type `T` applied to `as`. -/
def piInst : VExpr → Subst → List VExpr → Option VExpr
  | T, σ, [] => some (T.subst σ)
  | .forallE _ B, σ, a :: as => piInst B (σ.cons a) as
  | _, _, _ :: _ => none

/-- The head constant and the arguments of an application spine. -/
def spine : VExpr → Option Name × List VExpr
  | .app f a => ((spine f).1, (spine f).2 ++ [a])
  | .const c _ => (some c, [])
  | _ => (none, [])

/-- The arguments a chain of fields `fs` applies its constructor to, its parameters read off the type's
arguments `as`. -/
def chainArgs (ci : VConstant) (as : List (VExpr × VExpr)) (fs : List (VExpr × VExpr × List Tok)) :
    List VExpr :=
  (as.take (piArity ci.type - fs.length)).map Prod.snd ++ fs.map (·.2.1)

/-- `ChainOK P m T fs e`: the chain of fields `fs` ending at `e` describes `m : T`. The end is a
constructor `c ls` of an inductive `I` that `P` observes, in a universe other than `Prop`, at arguments
`as`; the constructor's result type at the chain's arguments has arguments `as`; `m` is the constructor
applied to them; a value of an η type shows at least one field and is a chain of exactly the constructor's
fields (an η type has no indices, so `as` is its parameters); and each field is typed at its stated type, which is the
constructor's field type at the earlier fields (a field with no tokens has no other tie to its type). -/
def ChainOK (P : Tok → Prop) (m T : VExpr) (fs : List (VExpr × VExpr × List Tok)) : Tok → Prop
  | .cnil I c ls => ∃ l as ci R args, ¬l ≈ .zero ∧ P (.ind I l as) ∧ K.env.constants c = some ci ∧
      piInst (ci.type.instL ls) .id (chainArgs ci as fs) = some R ∧ spine R = (some I, args) ∧
      List.Forall₂ (fun a r => TmEq K a.1 a.2 r) as args ∧
      K.env.IsDefEq K.U K.Γ m (appN (.const c ls) (chainArgs ci as fs)) T ∧
      (K.etaT I → (∃ f ∈ fs, f.2.2 ≠ []) ∧ fs.length + as.length ≤ piArity ci.type) ∧
      ∀ (k : Nat) (hk : k < fs.length), K.env.HasType K.U K.Γ (fs[k]'hk).2.1 (fs[k]'hk).1 ∧
        ∃ A B, piInst (ci.type.instL ls) .id
          ((as.take (piArity ci.type - fs.length)).map Prod.snd ++ (fs.take k).map (·.2.1)) = some (.forallE A B) ∧
          TyEq K K.Γ (fs[k]'hk).1 A
  | _ => False

mutual
/-- `RealAt P m T τ`: the token `τ` is realizable for the term `m : T`, at a type whose observations are `P`.
At a universe the term is the type itself, and a `cod` token records what applying its functions gives. -/
def RealAt (P : Tok → Prop) (m T : VExpr) : Tok → Prop
  | .sort l => P (.sort (.succ l))
  | .pi _ _ => ∃ l, P (.sort l)
  | .dom D b => (∃ l, P (.sort l)) ∧ ∃ l', RealAt (Univ l') D (.sort l') b
  | .cod D t C _ y => ∃ l, P (.sort l) ∧ ∃ l', (l ≈ .zero → l' ≈ .zero) ∧ (∃ u, TyEq K K.Γ T (.sort u)) ∧
      K.env.HasType K.U K.Γ t D ∧ CodOK K m D t C ∧ RealAt (Univ l') C (.sort l') y
  | .lam D t x y => RealAtL (fun b => P (.dom D b)) t D x ∧
      ∃ C, RealAt (fun y' => P (.cod D t C x y')) (.app m t) C y
  | .ind _ l _ => ∃ l', P (.sort l') ∧ l' ≈ l
  | .cnil I c ls => ChainOK K P m T [] (.cnil I c ls)
  | .carg D t x r => ChainOK K P m T ((D, t, x) :: r.chain.1) r.chain.2 ∧
      RealAtL (fun y => P (.fty r.chain.2 D y)) t D x ∧ RealCh P [(D, t, x)] r
  | .fty _ C y => (∃ l, P (.sort l)) ∧ ∃ l', RealAt (Univ l') C (.sort l') y
/-- Every token of the list is realizable at `P` for `m : T`. -/
def RealAtL (P : Tok → Prop) (m T : VExpr) : List Tok → Prop
  | [] => True
  | b :: x => RealAt P m T b ∧ RealAtL P m T x
/-- The later fields of a chain, each realizable at the type's observations of that field after the
prefix `acc` (innermost first). -/
def RealCh (P : Tok → Prop) (acc : List (VExpr × VExpr × List Tok)) : Tok → Prop
  | .carg D t x r => RealAtL (fun y => P (.fty (mkChain acc.reverse r.chain.2) D y)) t D x ∧
      RealCh P ((D, t, x) :: acc) r
  | _ => True
end

/-- Semantic environments: one observation set per de Bruijn index. -/
abbrev SEnv := Nat → Tok → Prop

/-- Extend a semantic environment under a binder. -/
def SEnv.cons (ρ : SEnv) (S : Tok → Prop) : SEnv
  | 0 => S
  | i+1 => ρ i

/-- A constant oracle: the raw observations of each constant at each universe instance. -/
abbrev Oracle := Name → List VLevel → Tok → Prop

variable (O : Oracle)

/-- Raw observations of `M` under `σ` and `ρ`. Constants read their rows from the oracle `O`. -/
def Raw : VExpr → Subst → SEnv → Tok → Prop
  | .bvar i, _, ρ => ρ i
  | .sort l, _, _ => fun τ => τ = .sort l
  | .const c ls, _, _ => O c ls
  | .app f a, σ, ρ => fun y => ∃ D t x, Raw f σ ρ (.lam D t x y) ∧ TmEq K D t (a.subst σ) ∧
      ∀ b ∈ x, Down K (Raw a σ ρ) b
  | .lam A M, σ, ρ => fun τ => ∃ t x y, τ = .lam (A.subst σ) t x y ∧
      K.env.HasType K.U K.Γ t (A.subst σ) ∧ RealAtL K (Down K (Raw A σ ρ)) t (A.subst σ) x ∧
      Raw M (σ.cons t) (ρ.cons (· ∈ x)) y
  | .forallE A B, σ, ρ => fun τ => τ = .pi (A.subst σ) (B.subst σ.lift) ∨
      (∃ b, τ = .dom (A.subst σ) b ∧ Down K (Raw A σ ρ) b) ∨
      ∃ t x y, τ = .cod (A.subst σ) t (B.subst (σ.cons t)) x y ∧ K.env.HasType K.U K.Γ t (A.subst σ) ∧
        RealAtL K (Down K (Raw A σ ρ)) t (A.subst σ) x ∧ Down K (Raw B (σ.cons t) (ρ.cons (· ∈ x))) y

/-- Observations: the downward closure of the raw ones. -/
def Obs (M : VExpr) (σ : Subst) (ρ : SEnv) : Tok → Prop := Down K (Raw K O M σ ρ)

/-! ## Syntactic classes and the token order -/

section Order
variable {K} {O : Oracle}

theorem lv_succ_ne_zero {l : VLevel} : ¬VLevel.succ l ≈ .zero := fun h => by
  have := congrFun (VLevel.equiv_def'.1 h) []; simp [VLevel.eval] at this

theorem TyEq.refl {Γ : List VExpr} {A : VExpr} : TyEq K Γ A A := .inl rfl
theorem TyEq.symm {Γ : List VExpr} {A B : VExpr} : TyEq K Γ A B → TyEq K Γ B A
  | .inl h => .inl h.symm
  | .inr h => .inr h.symm
theorem TyEq.trans {Γ : List VExpr} {A B C : VExpr} : TyEq K Γ A B → TyEq K Γ B C → TyEq K Γ A C
  | .inl rfl, h => h
  | .inr h, .inl rfl => .inr h
  | .inr h1, .inr h2 => .inr (.trans h1 h2)

theorem _root_.Lean4Lean.VEnv.TyChain.defeq {Γ : List VExpr} {D D' t t' : VExpr} (h : TyChain K.env K.U Γ D D') :
    K.env.IsDefEq K.U Γ t t' D → K.env.IsDefEq K.U Γ t t' D' := by
  induction h with
  | one h => exact fun H => .defeqDF h H
  | trans _ _ ih1 ih2 => exact fun H => ih2 (ih1 H)

theorem TyEq.defeq {Γ : List VExpr} {D D' t t' : VExpr} :
    TyEq K Γ D D' → K.env.IsDefEq K.U Γ t t' D → K.env.IsDefEq K.U Γ t t' D'
  | .inl rfl, H => H
  | .inr h, H => h.defeq H

theorem TmEq.symm {D t t' : VExpr} : TmEq K D t t' → TmEq K D t' t
  | .inl h => .inl h.symm
  | .inr h => .inr h.symm
theorem TmEq.trans {D t t' t'' : VExpr} : TmEq K D t t' → TmEq K D t' t'' → TmEq K D t t''
  | .inl rfl, h => h
  | .inr h, .inl rfl => .inr h
  | .inr h1, .inr h2 => .inr (h1.trans h2)
theorem TmEq.conv {D D' t t' : VExpr} (hD : TyEq K K.Γ D D') : TmEq K D t t' → TmEq K D' t t'
  | .inl h => .inl h
  | .inr h => .inr (hD.defeq h)

theorem _root_.Lean4Lean.VEnv.TyChain.map {Γ Γ' : List VExpr} {B B' : VExpr}
    (F : ∀ {X Y : VExpr} {v : VLevel}, K.env.IsDefEq K.U Γ X Y (.sort v) →
      K.env.IsDefEq K.U Γ' X Y (.sort v)) :
    TyChain K.env K.U Γ B B' → TyChain K.env K.U Γ' B B'
  | .one h => .one (F h)
  | .trans h1 h2 => .trans (h1.map F) (h2.map F)

/-- A chain's left end is a type. -/
theorem _root_.Lean4Lean.VEnv.TyChain.isType_l {Γ : List VExpr} {A B : VExpr} :
    TyChain K.env K.U Γ A B → K.env.IsType K.U Γ A
  | .one h => ⟨_, h.hasType.1⟩
  | .trans h _ => h.isType_l

theorem TyEq.chain {Γ : List VExpr} {A B : VExpr} (hA : K.env.IsType K.U Γ A) :
    TyEq K Γ A B → TyChain K.env K.U Γ A B
  | .inl rfl => let ⟨_, h⟩ := hA; .one h
  | .inr h => h

mutual
/-- Nesting depth, the measure of the cut. -/
def Tok.depth : Tok → Nat
  | .sort _ => 1
  | .pi _ _ => 1
  | .dom _ b => b.depth + 1
  | .cod _ _ _ x y => max (Tok.depthL x) y.depth + 1
  | .lam _ _ x y => max (Tok.depthL x) y.depth + 1
  | .ind _ _ _ => 1
  | .cnil _ _ _ => 1
  | .carg _ _ x r => max (Tok.depthL x) r.depth + 1
  | .fty pre _ y => max pre.depth y.depth + 1
def Tok.depthL : List Tok → Nat
  | [] => 0
  | b :: x => max b.depth (Tok.depthL x)
end

theorem Tok.depth_pos (τ : Tok) : 0 < τ.depth := by cases τ <;> simp [Tok.depth]

theorem Tok.depth_le_L {b : Tok} : {x : List Tok} → b ∈ x → b.depth ≤ Tok.depthL x
  | _ :: _, .head _ => by simp only [Tok.depthL]; omega
  | _ :: _, .tail _ h => by simp only [Tok.depthL]; have := Tok.depth_le_L h; omega

theorem Tok.depthL_le {n : Nat} : {x : List Tok} → (∀ b ∈ x, b.depth ≤ n) → Tok.depthL x ≤ n
  | [], _ => Nat.zero_le _
  | b :: x, h => by
    simp only [Tok.depthL]
    have h1 := h b (.head _); have h2 := Tok.depthL_le (fun c hc => h c (.tail _ hc)); omega

theorem Ent.nil_false : (τ : Tok) → ¬Ent K [] τ
  | .sort _, h | .pi _ _, h | .dom _ _, h | .cod _ _ _ _ _, h | .ind _ _ _, h | .cnil _ _ _, h
  | .fty _ _ _, h => by cases h <;> contradiction
  | .carg _ _ _ r, h => by
    cases h with
    | carg hj _ hr =>
      cases hj with
      | nil => exact Ent.nil_false r hr
      | cons hm => contradiction
  | .lam _ _ _ y, h => by
    cases h with
    | lam hj hy =>
      cases hj with
      | nil => exact Ent.nil_false y hy
      | cons hm => contradiction

theorem LamJ.weaken {x x' : List Tok} (H : ∀ b ∈ x, b ∈ x') {D t : VExpr} {xin : List Tok} :
    {ys : List Tok} → LamJ K x D t xin ys → LamJ K x' D t xin ys
  | [], .nil => .nil
  | _ :: _, .cons h e1 e2 e3 hj => .cons (H _ h) e1 e2 e3 (LamJ.weaken H hj)

theorem CJ.weaken {x x' : List Tok} (H : ∀ b ∈ x, b ∈ x') {D t : VExpr} :
    {X rs : List Tok} → CJ K x D t X rs → CJ K x' D t X rs
  | _, _, .nil => .nil
  | _, _, .cons h e1 e2 hj => .cons (H _ h) e1 e2 (CJ.weaken H hj)

theorem ArgsEq.refl : (as : List (VExpr × VExpr)) → ArgsEq K as as
  | [] => .nil
  | _ :: as => .cons ⟨.refl, .inl rfl⟩ (ArgsEq.refl as)

theorem ArgsEq.trans : {as bs cs : List (VExpr × VExpr)} → ArgsEq K as bs → ArgsEq K bs cs → ArgsEq K as cs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons ⟨e1, e2⟩ h, .cons ⟨e3, e4⟩ h' =>
    .cons ⟨e1.trans e3, e2.trans (e4.conv e1.symm)⟩ (ArgsEq.trans h h')

theorem Ent.weaken {x x' : List Tok} (H : ∀ b ∈ x, b ∈ x') {τ : Tok} : Ent K x τ → Ent K x' τ
  | .sort h e => .sort (H _ h) e
  | .pi h e1 e2 => .pi (H _ h) e1 e2
  | .dom h e1 e2 => .dom (H _ h) e1 e2
  | .cod h e1 e2 e3 e4 e5 => .cod (H _ h) e1 e2 e3 e4 e5
  | .lam hj e => .lam (LamJ.weaken H hj) e
  | .ind h e a => .ind (H _ h) e a
  | .cnil h e => .cnil (H _ h) e
  | .carg hj e1 e2 => .carg (CJ.weaken H hj) e1 e2
  | .fty h e1 e2 e3 => .fty (H _ h) e1 e2 e3

mutual
theorem Ent.mem : (τ : Tok) → ∀ {x : List Tok}, τ ∈ x → Ent K x τ
  | .sort _, _, h => .sort h (VLevel.equiv_def'.2 rfl)
  | .pi _ _, _, h => .pi h .refl .refl
  | .dom _ b, _, h => .dom h .refl (Ent.mem b (.head _))
  | .cod _ _ _ x y, _, h => .cod h .refl (.inl rfl) .refl (Ent.memL x) (Ent.mem y (.head _))
  | .lam _ _ x y, _, h => .lam (.cons h .refl (.inl rfl) (Ent.memL x) .nil) (Ent.mem y (.head _))
  | .ind _ _ as, _, h => .ind h (VLevel.equiv_def'.2 rfl) (ArgsEq.refl as)
  | .cnil _ _ _, _, h => .cnil h (lvs_refl _)
  | .carg _ _ x r, _, h => .carg (.cons h .refl (.inl rfl) .nil)
    (fun b hb => Ent.weaken (fun _ h => List.mem_append_left _ h) (Ent.memL x b hb)) (Ent.mem r (.head _))
  | .fty pre _ y, _, h => .fty h (Ent.mem pre (.head _)) .refl (Ent.mem y (.head _))
theorem Ent.memL : (x : List Tok) → ∀ b ∈ x, Ent K x b
  | [], _, h => nomatch h
  | c :: x, b, h => by
    cases h with
    | head => exact Ent.mem c (.head _)
    | tail _ h => exact Ent.weaken (fun _ h => .tail _ h) (Ent.memL x b h)
end

theorem Ent.single {Q : Tok → Prop} {b : Tok} (h : Q b) : ∀ c ∈ [b], Q c := fun c hc => by
  rw [List.mem_singleton] at hc; subst hc; exact h

theorem LamJ.append {x : List Tok} {D t : VExpr} {xin zs : List Tok} (hz : LamJ K x D t xin zs) :
    {ws : List Tok} → LamJ K x D t xin ws → LamJ K x D t xin (ws ++ zs)
  | [], .nil => hz
  | _ :: _, .cons h e1 e2 e3 hj => .cons h e1 e2 e3 (LamJ.append hz hj)

theorem LamJ.mem {x : List Tok} {D t : VExpr} {xin : List Tok} : {ys : List Tok} → LamJ K x D t xin ys →
    ∀ y ∈ ys, ∃ D' t' x', .lam D' t' x' y ∈ x ∧ TyEq K K.Γ D D' ∧ TmEq K D t t' ∧ ∀ b ∈ x', Ent K xin b
  | _ :: _, .cons h e1 e2 e3 hj, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, _, _, h, e1, e2, e3⟩
    · exact LamJ.mem hj y hy

/-- The outputs of `lam`s of `x` at the same argument and inputs. -/
theorem LamJ.same {x : List Tok} {D D' t : VExpr} {xin : List Tok} (e : TyEq K K.Γ D D') :
    {ys : List Tok} → (∀ y ∈ ys, .lam D' t xin y ∈ x) → LamJ K x D t xin ys
  | [], _ => .nil
  | _ :: _, H => .cons (H _ (.head _)) e (.inl rfl) (Ent.memL xin) (LamJ.same e fun y hy => H y (.tail _ hy))

/-- A function token whose output lies below a set, as a join of function tokens. -/
theorem Down.lam {P Q : Tok → Prop} {D D' t : VExpr} {x : List Tok} {y : Tok} (e : TyEq K K.Γ D D')
    (H : ∀ y', Q y' → P (.lam D' t x y')) : Down K Q y → Down K P (.lam D t x y)
  | ⟨L, hL, hle⟩ => ⟨L.map (.lam D' t x), fun τ hτ => by
      obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hτ; exact H y' (hL y' hy'),
    .lam (LamJ.same e fun _ hy => List.mem_map_of_mem hy) hle⟩

theorem Down.nonempty {P : Tok → Prop} {τ : Tok} : Down K P τ → ∃ b, P b
  | ⟨[], _, e⟩ => absurd e (Ent.nil_false _)
  | ⟨b :: _, h, _⟩ => ⟨b, h b (.head _)⟩

theorem Down.one {P : Tok → Prop} {b τ : Tok} (h : P b) (e : Ent K [b] τ) : Down K P τ := ⟨[b], Ent.single h, e⟩

/-- The cut at depth `n`, the hypothesis the `lam` case of the cut at `n + 1` uses. -/
def CutAt (K : Base) (n : Nat) : Prop := ∀ {y : List Tok}, Tok.depthL y ≤ n → ∀ {x : List Tok} {c : Tok},
  (∀ b ∈ y, Ent K x b) → Ent K y c → Ent K x c

theorem LamJ.retarget {n : Nat} (IH : CutAt K n) {x x' xin : List Tok} {D D' t t' : VExpr}
    (dx : Tok.depthL x' ≤ n) (e1 : TyEq K K.Γ D D') (e2 : TmEq K D t t') (e3 : ∀ b ∈ x', Ent K xin b) :
    {ws : List Tok} → LamJ K x D' t' x' ws → LamJ K x D t xin ws
  | [], .nil => .nil
  | _ :: _, .cons h f1 f2 f3 hj =>
    .cons h (e1.trans f1) (e2.trans (f2.conv e1.symm)) (fun b hb => IH dx e3 (f3 b hb))
      (LamJ.retarget IH dx e1 e2 e3 hj)

theorem CJ.retarget {x : List Tok} {D D' t t' : VExpr} (e1 : TyEq K K.Γ D D') (e2 : TmEq K D t t') :
    {X rs : List Tok} → CJ K x D' t' X rs → CJ K x D t X rs
  | _, _, .nil => .nil
  | _, _, .cons h f1 f2 hj => .cons h (e1.trans f1) (e2.trans (f2.conv e1.symm)) (CJ.retarget e1 e2 hj)

theorem CJ.append {x : List Tok} {D t : VExpr} {Z zs : List Tok} (hz : CJ K x D t Z zs) :
    {W ws : List Tok} → CJ K x D t W ws → CJ K x D t (W ++ Z) (ws ++ zs)
  | _, _, .nil => hz
  | _, _, .cons h e1 e2 hj => by rw [List.append_assoc]; exact .cons h e1 e2 (CJ.append hz hj)

theorem CJ.cut {n : Nat} (IH : CutAt K n) {y x : List Tok} (hy : ∀ b ∈ y, b.depth ≤ n + 1)
    (H : ∀ b ∈ y, Ent K x b) {D t : VExpr} : {X rs : List Tok} → CJ K y D t X rs →
    ∃ X' rs', CJ K x D t X' rs' ∧ (∀ b ∈ X, Ent K X' b ∧ b.depth ≤ n) ∧ (∀ r ∈ rs, Ent K rs' r ∧ r.depth ≤ n)
  | _, _, .nil => ⟨[], [], .nil, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | _, _, .cons hm e1 e2 hj => by
    obtain ⟨X', rs', hz, hX, hr⟩ := CJ.cut IH hy H hj
    have hd := Nat.max_le.1 (Nat.le_of_succ_le_succ (hy _ hm))
    have H' := H _ hm
    cases H' with
    | carg hj' e3 e4 =>
      refine ⟨_ ++ X', _ ++ rs', CJ.append hz (CJ.retarget e1 e2 hj'), fun b hb => ?_, fun r hr' => ?_⟩
      · rcases List.mem_append.1 hb with hb | hb
        · exact ⟨Ent.weaken (fun _ h => List.mem_append_left _ h) (e3 b hb),
            Nat.le_trans (Tok.depth_le_L hb) hd.1⟩
        · obtain ⟨h1, h2⟩ := hX b hb
          exact ⟨Ent.weaken (fun _ h => List.mem_append_right _ h) h1, h2⟩
      · rcases List.mem_cons.1 hr' with rfl | hr'
        · exact ⟨Ent.weaken (fun _ h => List.mem_append_left _ h) e4, hd.2⟩
        · obtain ⟨h1, h2⟩ := hr r hr'
          exact ⟨Ent.weaken (fun _ h => List.mem_append_right _ h) h1, h2⟩

theorem LamJ.cut {n : Nat} (IH : CutAt K n) {y x : List Tok} (hy : ∀ b ∈ y, b.depth ≤ n + 1)
    (H : ∀ b ∈ y, Ent K x b) {D t : VExpr} {xin : List Tok} :
    {ys : List Tok} → LamJ K y D t xin ys → ∃ zs, LamJ K x D t xin zs ∧ ∀ y' ∈ ys, Ent K zs y' ∧ y'.depth ≤ n
  | [], .nil => ⟨[], .nil, fun _ h => nomatch h⟩
  | _ :: _, .cons hm e1 e2 e3 hj => by
    obtain ⟨zs, hz, hz'⟩ := LamJ.cut IH hy H hj
    have hd := Nat.max_le.1 (Nat.le_of_succ_le_succ (hy _ hm))
    have H' := H _ hm
    cases H' with
    | lam hj' e' =>
      refine ⟨_ ++ zs, LamJ.append hz (LamJ.retarget IH hd.1 e1 e2 e3 hj'), fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨Ent.weaken (fun _ h => List.mem_append_left _ h) e', hd.2⟩
      · obtain ⟨h1, h2⟩ := hz' b hb
        exact ⟨Ent.weaken (fun _ h => List.mem_append_right _ h) h1, h2⟩

theorem Down.self {P : Tok → Prop} {τ : Tok} (h : P τ) : Down K P τ :=
  ⟨[τ], fun b hb => by rw [List.mem_singleton] at hb; subst hb; exact h, Ent.mem τ (.head _)⟩
theorem Down.mono {P Q : Tok → Prop} (H : ∀ τ, P τ → Q τ) {τ : Tok} : Down K P τ → Down K Q τ
  | ⟨x, h, h'⟩ => ⟨x, fun b hb => H _ (h b hb), h'⟩

section
variable (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- Context conversion of one conversion along a conversion of the head type. -/
theorem ctx_conv1 {A A' X Y V : VExpr} {u : VLevel} (h : K.env.IsDefEq K.U K.Γ A A' (.sort u))
    (H : K.env.IsDefEq K.U (A' :: K.Γ) X Y V) : K.env.IsDefEq K.U (A :: K.Γ) X Y V := by
  have W : Ctx.SubstEq K.env K.U (A :: K.Γ) Subst.id.lift Subst.id.lift (A' :: K.Γ) :=
    (Ctx.SubstEq.id henv hΓ₀).lift_at henv h.hasType.2 (by rw [subst_id]; exact h.symm)
  have c1 : OnCtx (A' :: K.Γ) (K.env.IsType K.U) := by unfold OnCtx; exact ⟨hΓ₀, _, h.hasType.2⟩
  have c2 : OnCtx (A :: K.Γ) (K.env.IsType K.U) := by unfold OnCtx; exact ⟨hΓ₀, _, h.hasType.1⟩
  have := H.substDF henv c1 c2 W
  simpa using this

theorem _root_.Lean4Lean.VEnv.TyChain.ctx {A A' B B' : VExpr} (h : TyChain K.env K.U K.Γ A A') :
    TyChain K.env K.U (A' :: K.Γ) B B' → TyChain K.env K.U (A :: K.Γ) B B' := by
  induction h with
  | one h => exact TyChain.map (ctx_conv1 henv hΓ₀ h)
  | trans _ _ ih1 ih2 => exact fun H => ih1 (ih2 H)

theorem TyEq.ctx {A A' B B' : VExpr} :
    TyEq K K.Γ A A' → TyEq K (A' :: K.Γ) B B' → TyEq K (A :: K.Γ) B B'
  | .inl rfl, h => h
  | .inr _, .inl rfl => .inl rfl
  | .inr h, .inr H => .inr (h.ctx henv hΓ₀ H)

/-- Cut: entailment is transitive through a list. By recursion on the depth of the middle list. -/
theorem Ent.cut : (n : Nat) → CutAt K n
  | 0, y, hy, x, c, _, h => by
    cases y with
    | nil => exact absurd h (Ent.nil_false c)
    | cons b _ => simp only [Tok.depthL] at hy; have := (Nat.max_le.1 hy).1; have := b.depth_pos; omega
  | n + 1, y, hy, x, c, H, h => by
    have sub : ∀ {b}, b ∈ y → b.depth ≤ n + 1 := fun hb => Nat.le_trans (Tok.depth_le_L hb) hy
    have IH : CutAt K n := fun {_} hy' {_ _} H' h' => Ent.cut n hy' H' h'
    cases h with
    | sort hm e =>
      cases H _ hm with
      | sort hm' e' => exact .sort hm' (lv_trans e e')
    | pi hm e1 e2 =>
      cases H _ hm with
      | pi hm' e3 e4 => exact .pi hm' (e1.trans e3) (e2.trans (TyEq.ctx henv hΓ₀ e1 e4))
    | dom hm e1 e2 =>
      have hd := Nat.le_of_succ_le_succ (sub hm)
      cases H _ hm with
      | dom hm' e3 e4 =>
        exact .dom hm' (e1.trans e3) (IH (Tok.depthL_le (Ent.single hd)) (Ent.single e4) e2)
    | cod hm e1 e2 c1 e3 e4 =>
      have hd := Nat.max_le.1 (Nat.le_of_succ_le_succ (sub hm))
      cases H _ hm with
      | cod hm' e5 e6 c2 e7 e8 =>
        exact .cod hm' (e1.trans e5) (e2.trans (e6.conv e1.symm)) (c1.trans c2)
          (fun b hb => IH hd.1 e3 (e7 b hb))
          (IH (Tok.depthL_le (Ent.single hd.2)) (Ent.single e8) e4)
    | lam hj e =>
      obtain ⟨zs, hz, hz'⟩ := LamJ.cut IH (fun _ hb => sub hb) H hj
      exact .lam hz (IH (Tok.depthL_le fun b hb => (hz' b hb).2) (fun b hb => (hz' b hb).1) e)
    | ind hm e a =>
      cases H _ hm with
      | ind hm' e' a' => exact .ind hm' (lv_trans e e') (a.trans a')
    | cnil hm e =>
      cases H _ hm with
      | cnil hm' e' => exact .cnil hm' (lvs_trans e e')
    | carg hj e1 e2 =>
      obtain ⟨X', rs', hz, hX, hr⟩ := CJ.cut IH (fun _ hb => sub hb) H hj
      exact .carg hz
        (fun b hb => IH (Tok.depthL_le fun c hc => (hX c hc).2) (fun c hc => (hX c hc).1) (e1 b hb))
        (IH (Tok.depthL_le fun c hc => (hr c hc).2) (fun c hc => (hr c hc).1) e2)
    | fty hm e1 c e2 =>
      have hd := Nat.max_le.1 (Nat.le_of_succ_le_succ (sub hm))
      cases H _ hm with
      | fty hm' e3 c' e4 =>
        exact .fty hm' (IH (Tok.depthL_le (Ent.single hd.1)) (Ent.single e1) e3) (c.trans c')
          (IH (Tok.depthL_le (Ent.single hd.2)) (Ent.single e4) e2)

theorem Ent.trans {x y : List Tok} {c : Tok} (H : ∀ b ∈ y, Ent K x b) (h : Ent K y c) : Ent K x c :=
  Ent.cut henv hΓ₀ _ (Nat.le_refl _) H h

theorem Down.list {P : Tok → Prop} : {x : List Tok} → (∀ b ∈ x, Down K P b) →
    ∃ X, (∀ c ∈ X, P c) ∧ ∀ b ∈ x, Ent K X b
  | [], _ => ⟨[], by simp, by simp⟩
  | b :: x, H => by
    obtain ⟨X1, h1, e1⟩ := H b (.head _)
    obtain ⟨X2, h2, e2⟩ := Down.list (x := x) (fun c hc => H c (.tail _ hc))
    refine ⟨X1 ++ X2, fun c hc => ?_, fun c hc => ?_⟩
    · rcases List.mem_append.1 hc with hc | hc
      · exact h1 c hc
      · exact h2 c hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact Ent.weaken (fun _ h => List.mem_append_left _ h) e1
      · exact Ent.weaken (fun _ h => List.mem_append_right _ h) (e2 c hc)

theorem Down.ent {P : Tok → Prop} {x : List Tok} {τ : Tok} (H : ∀ b ∈ x, Down K P b) (h : Ent K x τ) :
    Down K P τ :=
  let ⟨X, hX, e⟩ := Down.list henv hΓ₀ H
  ⟨X, hX, Ent.trans henv hΓ₀ e h⟩

theorem Down.of_le {P : Tok → Prop} {τ τ' : Tok} (h : Ent K [τ'] τ) (h' : Down K P τ') : Down K P τ :=
  Down.ent henv hΓ₀ (Ent.single h') h

theorem Down.down {P : Tok → Prop} {τ : Tok} : Down K (Down K P) τ → Down K P τ
  | ⟨_, h, h'⟩ => Down.ent henv hΓ₀ h h'

end
end Order

/-! ## Realizability -/

section Real
variable {K} {O : Oracle}

theorem univ_congr {l l' : VLevel} (h : l ≈ l') (τ : Tok) : Univ l τ ↔ Univ l' τ :=
  ⟨fun ⟨m, e, hm⟩ => ⟨m, e, lv_trans hm h⟩, fun ⟨m, e, hm⟩ => ⟨m, e, lv_trans hm (lv_symm h)⟩⟩

theorem ChainOK.mono {P Q : Tok → Prop} (H : ∀ τ, P τ → Q τ) {m T : VExpr}
    {fs : List (VExpr × VExpr × List Tok)} : (e : Tok) → ChainOK K P m T fs e → ChainOK K Q m T fs e
  | .cnil _ _ _, h => by
    unfold ChainOK at h ⊢; obtain ⟨l, as, ci, R, args, h1, h2, h3⟩ := h
    exact ⟨l, as, ci, R, args, h1, H _ h2, h3⟩
  | .sort _, h | .pi _ _, h | .dom _ _, h | .cod _ _ _ _ _, h | .lam _ _ _ _, h | .ind _ _ _, h
  | .carg _ _ _ _, h | .fty _ _ _, h => by unfold ChainOK at h; exact h.elim

/-- A chain is realizable only at a type that observes an inductive head outside `Prop`. -/
theorem ChainOK.ind {P : Tok → Prop} {m T : VExpr} {fs : List (VExpr × VExpr × List Tok)} :
    (e : Tok) → ChainOK K P m T fs e → ∃ I l as, ¬l ≈ .zero ∧ P (.ind I l as)
  | .cnil _ _ _, h => by
    unfold ChainOK at h; obtain ⟨l, as, _, _, _, h1, h2, _⟩ := h; exact ⟨_, l, as, h1, h2⟩
  | .sort _, h | .pi _ _, h | .dom _ _, h | .cod _ _ _ _ _, h | .lam _ _ _ _, h | .ind _ _ _, h
  | .carg _ _ _ _, h | .fty _ _ _, h => by unfold ChainOK at h; exact h.elim

theorem ChainOK.conv {P : Tok → Prop} {m m' T : VExpr} {fs : List (VExpr × VExpr × List Tok)}
    (hm : K.env.IsDefEq K.U K.Γ m' m T) : (e : Tok) → ChainOK K P m T fs e → ChainOK K P m' T fs e
  | .cnil _ _ _, h => by
    unfold ChainOK at h ⊢; obtain ⟨l, as, ci, R, args, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨l, as, ci, R, args, h1, h2, h3, h4, h5, h6, hm.trans h7, h8⟩
  | .sort _, h | .pi _ _, h | .dom _ _, h | .cod _ _ _ _ _, h | .lam _ _ _ _, h | .ind _ _ _, h
  | .carg _ _ _ _, h | .fty _ _ _, h => by unfold ChainOK at h; exact h.elim

theorem ChainOK.retype {P : Tok → Prop} {m T T' : VExpr} {fs : List (VExpr × VExpr × List Tok)}
    (hT : TyEq K K.Γ T T') : (e : Tok) → ChainOK K P m T fs e → ChainOK K P m T' fs e
  | .cnil _ _ _, h => by
    unfold ChainOK at h ⊢; obtain ⟨l, as, ci, R, args, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨l, as, ci, R, args, h1, h2, h3, h4, h5, h6, hT.defeq h7, h8⟩
  | .sort _, h | .pi _ _, h | .dom _ _, h | .cod _ _ _ _ _, h | .lam _ _ _ _, h | .ind _ _ _, h
  | .carg _ _ _ _, h | .fty _ _ _, h => by unfold ChainOK at h; exact h.elim

/-- A chain at `P` needs one token of `P`. -/
theorem ChainOK.finite {P : Tok → Prop} {m T : VExpr} {fs : List (VExpr × VExpr × List Tok)} :
    (e : Tok) → ChainOK K P m T fs e → ∃ L : List Tok, (∀ b ∈ L, P b) ∧ ChainOK K (· ∈ L) m T fs e
  | .cnil _ _ _, h => by
    unfold ChainOK at h ⊢; obtain ⟨l, as, ci, R, args, h1, h2, h3⟩ := h
    exact ⟨[_], by simpa using h2, l, as, ci, R, args, h1, .head _, h3⟩
  | .sort _, h | .pi _ _, h | .dom _ _, h | .cod _ _ _ _ _, h | .lam _ _ _ _, h | .ind _ _ _, h
  | .carg _ _ _ _, h | .fty _ _ _, h => by unfold ChainOK at h; exact h.elim

mutual
theorem RealAt.mono {P Q : Tok → Prop} (H : ∀ τ, P τ → Q τ) :
    (τ : Tok) → ∀ {m T : VExpr}, RealAt K P m T τ → RealAt K Q m T τ
  | .sort _, _, _, h => by unfold RealAt at h ⊢; exact H _ h
  | .pi _ _, _, _, h => by unfold RealAt at h ⊢; obtain ⟨l, h⟩ := h; exact ⟨l, H _ h⟩
  | .dom _ _, _, _, h => by unfold RealAt at h ⊢; obtain ⟨⟨l, h⟩, h'⟩ := h; exact ⟨⟨l, H _ h⟩, h'⟩
  | .cod _ _ _ _ _, _, _, h => by unfold RealAt at h ⊢; obtain ⟨l, h, h'⟩ := h; exact ⟨l, H _ h, h'⟩
  | .lam _ _ x y, _, _, h => by
    unfold RealAt at h ⊢
    obtain ⟨h1, C, h2⟩ := h
    exact ⟨RealAtL.mono (fun _ => H _) x h1, C, RealAt.mono (fun _ => H _) y h2⟩
  | .ind _ _ _, _, _, h => by unfold RealAt at h ⊢; obtain ⟨l, h, e⟩ := h; exact ⟨l, H _ h, e⟩
  | .cnil _ _ _, _, _, h => by unfold RealAt at h ⊢; exact ChainOK.mono H _ h
  | .carg _ _ x r, _, _, h => by
    unfold RealAt at h ⊢; obtain ⟨h1, h2, h3⟩ := h
    exact ⟨ChainOK.mono H _ h1, RealAtL.mono (fun _ => H _) x h2, RealCh.mono H r h3⟩
  | .fty _ _ _, _, _, h => by unfold RealAt at h ⊢; obtain ⟨⟨l, h⟩, h'⟩ := h; exact ⟨⟨l, H _ h⟩, h'⟩
theorem RealAtL.mono {P Q : Tok → Prop} (H : ∀ τ, P τ → Q τ) :
    (x : List Tok) → ∀ {m T : VExpr}, RealAtL K P m T x → RealAtL K Q m T x
  | [], _, _, _ => by unfold RealAtL; trivial
  | b :: x, _, _, h => by
    unfold RealAtL at h ⊢; exact ⟨RealAt.mono H b h.1, RealAtL.mono H x h.2⟩
theorem RealCh.mono {P Q : Tok → Prop} (H : ∀ τ, P τ → Q τ) :
    (r : Tok) → ∀ {acc : List (VExpr × VExpr × List Tok)}, RealCh K P acc r → RealCh K Q acc r
  | .carg _ _ x r, _, h => by
    unfold RealCh at h ⊢; exact ⟨RealAtL.mono (fun _ => H _) x h.1, RealCh.mono H r h.2⟩
  | .sort _, _, _ | .pi _ _, _, _ | .dom _ _, _, _ | .cod _ _ _ _ _, _, _ | .lam _ _ _ _, _, _
  | .ind _ _ _, _, _ | .cnil _ _ _, _, _ | .fty _ _ _, _, _ => by unfold RealCh; trivial
end

theorem realAtL_iff {P : Tok → Prop} {m T : VExpr} :
    (x : List Tok) → (RealAtL K P m T x ↔ ∀ b ∈ x, RealAt K P m T b)
  | [] => by unfold RealAtL; simp
  | b :: x => by unfold RealAtL; rw [realAtL_iff x]; simp

theorem RealAt.nonempty : (τ : Tok) → ∀ {P : Tok → Prop} {m T : VExpr}, RealAt K P m T τ → ∃ τ', P τ'
  | .sort _, _, _, _, h => by unfold RealAt at h; exact ⟨_, h⟩
  | .pi _ _, _, _, _, h => by unfold RealAt at h; obtain ⟨_, h⟩ := h; exact ⟨_, h⟩
  | .dom _ _, _, _, _, h => by unfold RealAt at h; obtain ⟨⟨_, h⟩, _⟩ := h; exact ⟨_, h⟩
  | .cod _ _ _ _ _, _, _, _, h => by unfold RealAt at h; obtain ⟨_, h, _⟩ := h; exact ⟨_, h⟩
  | .lam _ _ _ y, _, _, _, h => by
    unfold RealAt at h; obtain ⟨_, _, h⟩ := h
    obtain ⟨_, h⟩ := RealAt.nonempty y h; exact ⟨_, h⟩
  | .ind _ _ _, _, _, _, h => by unfold RealAt at h; obtain ⟨_, h, _⟩ := h; exact ⟨_, h⟩
  | .cnil _ _ _, _, _, _, h => by
    unfold RealAt at h; obtain ⟨_, _, _, _, h⟩ := ChainOK.ind _ h; exact ⟨_, h⟩
  | .carg _ _ _ _, _, _, _, h => by
    unfold RealAt at h; obtain ⟨_, _, _, _, h⟩ := ChainOK.ind _ h.1; exact ⟨_, h⟩
  | .fty _ _ _, _, _, _, h => by unfold RealAt at h; obtain ⟨⟨_, h⟩, _⟩ := h; exact ⟨_, h⟩

/-- A `cod` token's application property survives a smaller token and a conversion of the type. -/
theorem codOK_le {m m' D D' t t' C C' : VExpr} (hm : TyEq K K.Γ m m') (e1 : TyEq K K.Γ D D')
    (e2 : TmEq K D t t') (c : TyEq K K.Γ C C') (ht' : K.env.HasType K.U K.Γ t' D')
    (H : CodOK K m' D' t' C') : CodOK K m D t C ∧ K.env.HasType K.U K.Γ t D := by
  have htt : K.env.IsDefEq K.U K.Γ t t' D' := by
    rcases e2 with rfl | e2
    · exact ht'
    · exact e1.defeq e2
  refine ⟨fun f f' s hf hs => ?_, ?_⟩
  · have hf' := hm.defeq hf
    have h1 := H f f' s hf' ((e1.defeq hs).trans htt)
    have h2 := H f' f' t hf'.hasType.2 htt
    exact c.symm.defeq (h1.trans h2.symm)
  · rcases e2 with rfl | e2
    · exact e1.symm.defeq ht'
    · exact e2.hasType.1

/-- Realizability at a universe is downward closed and invariant under conversion of the type
(blueprint `RealAt.down_sort`). -/
theorem RealAt.down_univ {l : VLevel} : (τ : Tok) → ∀ {x : List Tok} {m m' T : VExpr}, Ent K x τ →
    (∀ b ∈ x, RealAt K (Univ l) m' T b) → TyEq K K.Γ m m' → RealAt K (Univ l) m T τ
  | .sort _, _, _, _, _, .sort hb e, H, _ => by
    have h := H _ hb
    unfold RealAt at h ⊢; obtain ⟨m, hm, e'⟩ := h; cases hm
    exact ⟨_, rfl, lv_trans (VLevel.succ_congr e) e'⟩
  | .pi _ _, _, _, _, _, .pi hb _ _, H, _ => by have h := H _ hb; unfold RealAt at h ⊢; exact h
  | .dom _ b, _, _, _, _, .dom hb e1 e, H, _ => by
    have h := H _ hb
    unfold RealAt at h ⊢; obtain ⟨h1, l', h2⟩ := h
    exact ⟨h1, l', RealAt.down_univ b e (Ent.single h2) e1⟩
  | .cod _ _ _ _ y, _, _, _, _, .cod hb e1 e2 c _ e, H, hm => by
    have h := H _ hb
    unfold RealAt at h ⊢; obtain ⟨m, h1, l', h2, hT, ht, hc, h3⟩ := h
    obtain ⟨hc', ht'⟩ := codOK_le hm e1 e2 c ht hc
    exact ⟨m, h1, l', h2, hT, ht', hc', RealAt.down_univ y e (Ent.single h3) c⟩
  | .lam _ _ _ y, _, _, _, _, .lam hj e, H, _ => by
    cases hj with
    | nil => exact absurd e (Ent.nil_false y)
    | cons hb =>
      have h := H _ hb
      unfold RealAt at h; obtain ⟨_, _, h⟩ := h
      obtain ⟨_, ⟨_, h, _⟩⟩ := RealAt.nonempty _ h; cases h
  | .ind _ _ _, _, _, _, _, .ind hb e _, H, _ => by
    have h := H _ hb
    unfold RealAt at h ⊢; obtain ⟨l', h1, h2⟩ := h; exact ⟨l', h1, lv_trans h2 (lv_symm e)⟩
  | .cnil _ _ _, _, _, _, _, .cnil hb _, H, _ => by
    have h := H _ hb
    unfold RealAt at h; obtain ⟨_, _, _, _, ⟨_, h, _⟩⟩ := ChainOK.ind _ h; cases h
  | .carg _ _ _ r, _, _, _, _, .carg hj _ hr, H, _ => by
    cases hj with
    | nil => exact absurd hr (Ent.nil_false r)
    | cons hb =>
      have h := H _ hb
      unfold RealAt at h; obtain ⟨_, _, _, _, ⟨_, h, _⟩⟩ := ChainOK.ind _ h.1; cases h
  | .fty _ _ y, _, _, _, _, .fty hb _ c e, H, _ => by
    have h := H _ hb
    unfold RealAt at h ⊢; obtain ⟨h1, l', h2⟩ := h
    exact ⟨h1, l', RealAt.down_univ y e (Ent.single h2) c⟩

/-- Every kind but `lam` and `carg` is entailed by one member. -/
theorem Ent.pick {x : List Tok} {τ : Tok} (h : Ent K x τ) (hτ : ∀ D t xin y, τ ≠ .lam D t xin y)
    (hτ' : ∀ D t xin r, τ ≠ .carg D t xin r) :
    ∃ b ∈ x, Ent K [b] τ := by
  cases h with
  | sort hb e => exact ⟨_, hb, .sort (.head _) e⟩
  | pi hb e1 e2 => exact ⟨_, hb, .pi (.head _) e1 e2⟩
  | dom hb e1 e2 => exact ⟨_, hb, .dom (.head _) e1 e2⟩
  | cod hb e1 e2 e3 e4 e5 => exact ⟨_, hb, .cod (.head _) e1 e2 e3 e4 e5⟩
  | lam => exact absurd rfl (hτ _ _ _ _)
  | ind hb e a => exact ⟨_, hb, .ind (.head _) e a⟩
  | cnil hb e => exact ⟨_, hb, .cnil (.head _) e⟩
  | carg => exact absurd rfl (hτ' _ _ _ _)
  | fty hb e1 e2 e3 => exact ⟨_, hb, .fty (.head _) e1 e2 e3⟩

/-- Every token of `P` is realizable at some universe for the type `T`: what `P` says about `T`. -/
def TyReal (K : Base) (P : Tok → Prop) (T : VExpr) : Prop := ∀ τ, P τ → ∃ u, RealAt K (Univ u) T (.sort u) τ

/-- Realizability is invariant under conversion of the term (the index is a class, not a term). -/
theorem RealAt.conv : (τ : Tok) → ∀ {P : Tok → Prop} {m m' T : VExpr}, TyReal K P T →
    K.env.IsDefEq K.U K.Γ m m' T → RealAt K P m T τ → RealAt K P m' T τ
  | .sort _, _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h
  | .pi _ _, _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h
  | .dom _ _, _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h
  | .cod _ _ _ _ _, _, _, _, _, _, hmm, h => by
    unfold RealAt at h ⊢; obtain ⟨l, h1, l', h2, ⟨u, hT⟩, ht, hc, h3⟩ := h
    have hu := hT.defeq hmm
    exact ⟨l, h1, l', h2, ⟨u, hT⟩, ht, fun f f' s hf hs => hc f f' s (.defeqDF hu.symm hf) hs, h3⟩
  | .lam D t x y, P, m, m', T, TR, hmm, h => by
    unfold RealAt at h ⊢; obtain ⟨h1, C, h2⟩ := h
    refine ⟨h1, C, ?_⟩
    obtain ⟨y', hy'⟩ := RealAt.nonempty y h2
    obtain ⟨u, hu⟩ := TR _ hy'
    unfold RealAt at hu; obtain ⟨_, _, _, _, _, ht, hc, _⟩ := hu
    refine RealAt.conv y (fun y'' h'' => ?_) (hc m m' t hmm ht) h2
    obtain ⟨u, hu⟩ := TR _ h''
    unfold RealAt at hu; obtain ⟨_, _, l', _, _, _, _, h3⟩ := hu
    exact ⟨l', h3⟩
  | .ind _ _ _, _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h
  | .cnil _ _ _, _, _, _, _, _, hmm, h => by unfold RealAt at h ⊢; exact ChainOK.conv hmm.symm _ h
  | .carg _ _ _ _, _, _, _, _, _, hmm, h => by
    unfold RealAt at h ⊢; exact ⟨ChainOK.conv hmm.symm _ h.1, h.2⟩
  | .fty _ _ _, _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h

/-- Realizability under a conversion of the type `T` (unused by the stage-A clauses). -/
theorem RealAt.retype : (τ : Tok) → ∀ {P : Tok → Prop} {m T T' : VExpr}, TyEq K K.Γ T T' →
    RealAt K P m T τ → RealAt K P m T' τ
  | .sort _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h
  | .pi _ _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h
  | .dom _ _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h
  | .cod _ _ _ _ _, _, _, _, _, e, h => by
    unfold RealAt at h ⊢; obtain ⟨l, h1, l', h2, ⟨u, hT⟩, h3⟩ := h
    exact ⟨l, h1, l', h2, ⟨u, e.symm.trans hT⟩, h3⟩
  | .lam _ _ _ _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h
  | .ind _ _ _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h
  | .cnil _ _ _, _, _, _, _, e, h => by unfold RealAt at h ⊢; exact ChainOK.retype e _ h
  | .carg _ _ _ _, _, _, _, _, e, h => by unfold RealAt at h ⊢; exact ⟨ChainOK.retype e _ h.1, h.2⟩
  | .fty _ _ _, _, _, _, _, _, h => by unfold RealAt at h ⊢; exact h

/-- Nothing is realizable at a type whose observations are all realizable at `Prop`: proofs observe
nothing (blueprint `RealAt.prop_empty`). -/
theorem RealAt.no_sort {P : Tok → Prop} (H : ∀ τ, P τ → ∃ m T, RealAt K (Univ .zero) m T τ)
    (l : VLevel) : ¬P (.sort l) := fun h => by
  obtain ⟨_, _, this⟩ := H _ h; unfold RealAt at this; obtain ⟨m, hm, e⟩ := this; cases hm
  exact lv_succ_ne_zero e

theorem RealAt.prop_empty : (τ : Tok) → ∀ {P : Tok → Prop} {m T : VExpr},
    (∀ τ, P τ → ∃ m T, RealAt K (Univ .zero) m T τ) → ¬RealAt K P m T τ
  | .sort _, _, _, _, H, h => by unfold RealAt at h; exact RealAt.no_sort H _ h
  | .pi _ _, _, _, _, H, h => by unfold RealAt at h; obtain ⟨_, h⟩ := h; exact RealAt.no_sort H _ h
  | .dom _ _, _, _, _, H, h => by
    unfold RealAt at h; obtain ⟨⟨_, h⟩, _⟩ := h; exact RealAt.no_sort H _ h
  | .cod _ _ _ _ _, _, _, _, H, h => by
    unfold RealAt at h; obtain ⟨_, h, _⟩ := h; exact RealAt.no_sort H _ h
  | .lam _ _ _ y, _, _, _, H, h => by
    unfold RealAt at h; obtain ⟨_, _, h⟩ := h
    refine RealAt.prop_empty y (fun y' hy' => ?_) h
    obtain ⟨_, _, this⟩ := H _ hy'; unfold RealAt at this
    obtain ⟨l, ⟨m, hm, e⟩, l', hl, _, _, _, h'⟩ := this; cases hm
    exact ⟨_, _, RealAt.mono (fun τ => (univ_congr (hl e) τ).1) _ h'⟩
  | .ind _ _ _, _, _, _, H, h => by
    unfold RealAt at h; obtain ⟨_, h, _⟩ := h; exact RealAt.no_sort H _ h
  | .cnil _ _ _, _, _, _, H, h => by
    unfold RealAt at h; obtain ⟨_, l, _, hl, h⟩ := ChainOK.ind _ h
    obtain ⟨_, _, this⟩ := H _ h; unfold RealAt at this
    obtain ⟨l', ⟨m, hm, e⟩, e'⟩ := this; cases hm
    exact hl (lv_trans (lv_symm e') e)
  | .carg _ _ _ _, _, _, _, H, h => by
    unfold RealAt at h; obtain ⟨_, l, _, hl, h⟩ := ChainOK.ind _ h.1
    obtain ⟨_, _, this⟩ := H _ h; unfold RealAt at this
    obtain ⟨l', ⟨m, hm, e⟩, e'⟩ := this; cases hm
    exact hl (lv_trans (lv_symm e') e)
  | .fty _ _ _, _, _, _, H, h => by
    unfold RealAt at h; obtain ⟨⟨_, h⟩, _⟩ := h; exact RealAt.no_sort H _ h

mutual
/-- A realizability judgment reads finitely many tokens of its type (blueprint `RealAt.toFinite`). -/
theorem RealAt.finite : (τ : Tok) → ∀ {P : Tok → Prop} {m T : VExpr}, RealAt K P m T τ →
    ∃ L : List Tok, (∀ b ∈ L, P b) ∧ RealAt K (· ∈ L) m T τ
  | .sort _, _, _, _, h => by
    unfold RealAt at h ⊢; exact ⟨[_], by simpa using h, .head _⟩
  | .pi _ _, _, _, _, h => by
    unfold RealAt at h ⊢; obtain ⟨l, h⟩ := h; exact ⟨[_], by simpa using h, l, .head _⟩
  | .dom _ _, _, _, _, h => by
    unfold RealAt at h ⊢; obtain ⟨⟨l, h⟩, h'⟩ := h; exact ⟨[_], by simpa using h, ⟨l, .head _⟩, h'⟩
  | .cod _ _ _ _ _, _, _, _, h => by
    unfold RealAt at h ⊢; obtain ⟨l, h, h'⟩ := h; exact ⟨[_], by simpa using h, l, .head _, h'⟩
  | .lam D t x y, _, _, _, h => by
    unfold RealAt at h ⊢
    obtain ⟨h1, C, h2⟩ := h
    obtain ⟨L1, h1, r1⟩ := RealAtL.finite x h1
    obtain ⟨L2, h2, r2⟩ := RealAt.finite y h2
    refine ⟨L1.map (.dom D) ++ L2.map (.cod D t C x), ?_, ?_, C, ?_⟩
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb; exact h1 c hc
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb; exact h2 c hc
    · exact RealAtL.mono (fun b hb => List.mem_append_left _ (List.mem_map_of_mem hb)) x r1
    · exact RealAt.mono (fun b hb => List.mem_append_right _ (List.mem_map_of_mem hb)) y r2
  | .ind _ _ _, _, _, _, h => by
    unfold RealAt at h ⊢; obtain ⟨l, h, e⟩ := h; exact ⟨[_], by simpa using h, l, .head _, e⟩
  | .cnil _ _ _, _, _, _, h => by unfold RealAt at h ⊢; exact ChainOK.finite _ h
  | .carg D t x r, _, _, _, h => by
    unfold RealAt at h ⊢
    obtain ⟨h0, h1, h2⟩ := h
    obtain ⟨L0, h0, r0⟩ := ChainOK.finite _ h0
    obtain ⟨L1, h1, r1⟩ := RealAtL.finite x h1
    obtain ⟨L2, h2, r2⟩ := RealCh.finite r h2
    refine ⟨L0 ++ (L1.map (.fty r.chain.2 D) ++ L2), ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact h0 b hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb; exact h1 c hc
      · exact h2 b hb
    · exact ChainOK.mono (fun b hb => List.mem_append_left _ hb) _ r0
    · exact RealAtL.mono (fun b hb => List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hb)))
        x r1
    · exact RealCh.mono (fun b hb => List.mem_append_right _ (List.mem_append_right _ hb)) r r2
  | .fty _ _ _, _, _, _, h => by
    unfold RealAt at h ⊢; obtain ⟨⟨l, h⟩, h'⟩ := h; exact ⟨[_], by simpa using h, ⟨l, .head _⟩, h'⟩
theorem RealAtL.finite : (x : List Tok) → ∀ {P : Tok → Prop} {m T : VExpr}, RealAtL K P m T x →
    ∃ L : List Tok, (∀ b ∈ L, P b) ∧ RealAtL K (· ∈ L) m T x
  | [], _, _, _, _ => ⟨[], by simp, by unfold RealAtL; trivial⟩
  | b :: x, _, _, _, h => by
    unfold RealAtL at h ⊢
    obtain ⟨L1, h1, r1⟩ := RealAt.finite b h.1
    obtain ⟨L2, h2, r2⟩ := RealAtL.finite x h.2
    refine ⟨L1 ++ L2, ?_, RealAt.mono (fun _ hb => List.mem_append_left _ hb) b r1,
      RealAtL.mono (fun _ hb => List.mem_append_right _ hb) x r2⟩
    intro c hc; rcases List.mem_append.1 hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc
theorem RealCh.finite : (r : Tok) → ∀ {P : Tok → Prop} {acc : List (VExpr × VExpr × List Tok)},
    RealCh K P acc r → ∃ L : List Tok, (∀ b ∈ L, P b) ∧ RealCh K (· ∈ L) acc r
  | .carg D _ x r, _, acc, h => by
    unfold RealCh at h ⊢
    obtain ⟨L1, h1, r1⟩ := RealAtL.finite x h.1
    obtain ⟨L2, h2, r2⟩ := RealCh.finite r h.2
    refine ⟨L1.map (.fty (mkChain acc.reverse r.chain.2) D) ++ L2, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb; exact h1 c hc
      · exact h2 b hb
    · exact RealAtL.mono (fun b hb => List.mem_append_left _ (List.mem_map_of_mem hb)) x r1
    · exact RealCh.mono (fun b hb => List.mem_append_right _ hb) r r2
  | .sort _, _, _, _ | .pi _ _, _, _, _ | .dom _ _, _, _, _ | .cod _ _ _ _ _, _, _, _ | .lam _ _ _ _, _, _, _
  | .ind _ _ _, _, _, _ | .cnil _ _ _, _, _, _ | .fty _ _ _, _, _, _ => ⟨[], by simp, by unfold RealCh; trivial⟩
end

end Real

/-! ## Substitution, monotonicity and continuity of the interpretation -/

section Interp
variable {K} {O : Oracle}

/-- Renamings as substitutions. -/
def ren (r : Nat → Nat) : Subst := fun i => .bvar (r i)

/-- A renaming lifted under a binder. -/
def liftR (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

theorem ren_lift (r : Nat → Nat) : (ren r).lift = ren (liftR r) := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp [Subst.lift, ren, liftR, VExpr.liftN]

theorem ren_comp (r : Nat → Nat) (σ : Subst) : (ren r).comp σ = fun i => σ (r i) := rfl

theorem subst_cons_liftR (σ : Subst) (t : VExpr) (r : Nat → Nat) :
    (fun i => (σ.cons t) (liftR r i)) = Subst.cons (fun i => σ (r i)) t := by
  funext i; cases i with
  | zero => rfl
  | succ i => rfl

theorem senv_cons_liftR (ρ : SEnv) (S : Tok → Prop) (r : Nat → Nat) :
    (fun i => (ρ.cons S) (liftR r i)) = SEnv.cons (fun i => ρ (r i)) S := by
  funext i; cases i with
  | zero => rfl
  | succ i => rfl

theorem Raw_ren (M : VExpr) : ∀ (r : Nat → Nat) (σ : Subst) (ρ : SEnv),
    Raw K O (M.subst (ren r)) σ ρ = Raw K O M (fun i => σ (r i)) (fun i => ρ (r i)) := by
  induction M with
  | bvar i => intro r σ ρ; rfl
  | sort l => intro r σ ρ; rfl
  | const c ls => intro r σ ρ; rfl
  | app f a ihf iha =>
    intro r σ ρ
    simp only [VExpr.subst, Raw, ihf, iha, subst_subst, ren_comp]
  | lam A M ihA ihM =>
    intro r σ ρ
    simp only [VExpr.subst, Raw, ihA, subst_subst, ren_comp, ren_lift, ihM, subst_cons_liftR,
      senv_cons_liftR]
  | forallE A B ihA ihB =>
    intro r σ ρ
    have hB : (B.subst (ren r).lift).subst σ.lift = B.subst (Subst.lift fun i => σ (r i)) := by
      rw [subst_subst, ← Subst.comp_lift, ren_comp]
    simp only [VExpr.subst, Raw, hB]
    simp only [ihA, subst_subst, ren_comp, ren_lift, ihB, subst_cons_liftR, senv_cons_liftR]

theorem lift_eq_ren (N : VExpr) : N.lift = N.subst (ren Nat.succ) := by
  have := lift_subst (e := N) (σ := Subst.id); rw [subst_id] at this; rw [this]; rfl

/-- Weakening: a lifted term ignores the new variable. -/
theorem Raw_weak (N : VExpr) (σ : Subst) (t : VExpr) (ρ : SEnv) (S : Tok → Prop) :
    Raw K O N.lift (σ.cons t) (ρ.cons S) = Raw K O N σ ρ := by
  rw [lift_eq_ren, Raw_ren]; rfl

theorem Obs_weak (N : VExpr) (σ : Subst) (t : VExpr) (ρ : SEnv) (S : Tok → Prop) :
    Obs K O N.lift (σ.cons t) (ρ.cons S) = Obs K O N σ ρ := by
  unfold Obs; rw [Raw_weak]

theorem comp_lift_cons (τ σ : Subst) (t : VExpr) : τ.lift.comp (σ.cons t) = (τ.comp σ).cons t := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact lift_subst_cons

theorem raw_lift_cons (τ σ : Subst) (t : VExpr) (ρ : SEnv) (S : Tok → Prop) :
    (fun i => Raw K O (τ.lift i) (σ.cons t) (ρ.cons S)) = SEnv.cons (fun i => Raw K O (τ i) σ ρ) S := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact Raw_weak (τ i) σ t ρ S

/-- Substitution: substituting syntax is interpreting it in the composed environment. -/
theorem Raw_subst (M : VExpr) : ∀ (τ σ : Subst) (ρ : SEnv),
    Raw K O (M.subst τ) σ ρ = Raw K O M (τ.comp σ) (fun i => Raw K O (τ i) σ ρ) := by
  induction M with
  | bvar i => intro τ σ ρ; rfl
  | sort l => intro τ σ ρ; rfl
  | const c ls => intro τ σ ρ; rfl
  | app f a ihf iha =>
    intro τ σ ρ
    simp only [VExpr.subst, Raw, ihf, iha, subst_subst]
  | lam A M ihA ihM =>
    intro τ σ ρ
    simp only [VExpr.subst, Raw, ihA, subst_subst, ihM, comp_lift_cons, raw_lift_cons]
  | forallE A B ihA ihB =>
    intro τ σ ρ
    have hB : (B.subst τ.lift).subst σ.lift = B.subst (τ.comp σ).lift := by
      rw [subst_subst, ← Subst.comp_lift]
    simp only [VExpr.subst, Raw, hB]
    simp only [ihA, subst_subst, ihB, comp_lift_cons, raw_lift_cons]

/-- Instantiation (the β contractum). -/
theorem Raw_inst (M a : VExpr) (σ : Subst) (ρ : SEnv) :
    Raw K O (M.inst a) σ ρ = Raw K O M (σ.cons (a.subst σ)) (ρ.cons (Raw K O a σ ρ)) := by
  rw [inst_eq, Raw_subst]
  congr 1
  · funext i; cases i <;> rfl
  · funext i; cases i <;> rfl

theorem Obs_inst (M a : VExpr) (σ : Subst) (ρ : SEnv) :
    Obs K O (M.inst a) σ ρ = Obs K O M (σ.cons (a.subst σ)) (ρ.cons (Raw K O a σ ρ)) := by
  unfold Obs; rw [Raw_inst]

theorem inst_subst_lift (B a : VExpr) (σ : Subst) : (B.subst σ.lift).inst a = B.subst (σ.cons a) := by
  rw [inst_eq, subst_subst, comp_lift_cons]
  congr 1
  funext i; cases i with
  | zero => rfl
  | succ i => exact subst_id

theorem inst_subst_cons (M a : VExpr) (σ : Subst) : (M.inst a).subst σ = M.subst (σ.cons (a.subst σ)) := by
  rw [inst_eq, subst_subst]
  congr 1
  funext i; cases i <;> rfl

/-- Finite lists as a semantic environment. -/
def finEnv (F : Nat → List Tok) : SEnv := fun i b => b ∈ F i

theorem raw_pi {A B : VExpr} {σ : Subst} {ρ : SEnv} :
    Raw K O (.forallE A B) σ ρ (.pi (A.subst σ) (B.subst σ.lift)) := Or.inl rfl
theorem raw_dom {A B : VExpr} {σ : Subst} {ρ : SEnv} {b : Tok} (h : Down K (Raw K O A σ ρ) b) :
    Raw K O (.forallE A B) σ ρ (.dom (A.subst σ) b) := Or.inr (Or.inl ⟨b, rfl, h⟩)
theorem raw_cod {A B : VExpr} {σ : Subst} {ρ : SEnv} {t : VExpr} {x : List Tok} {y : Tok}
    (ht : K.env.HasType K.U K.Γ t (A.subst σ)) (hx : RealAtL K (Down K (Raw K O A σ ρ)) t (A.subst σ) x)
    (hy : Down K (Raw K O B (σ.cons t) (ρ.cons (· ∈ x))) y) :
    Raw K O (.forallE A B) σ ρ (.cod (A.subst σ) t (B.subst (σ.cons t)) x y) := Or.inr (Or.inr ⟨t, x, y, rfl, ht, hx, hy⟩)
theorem raw_lam {A M : VExpr} {σ : Subst} {ρ : SEnv} {t : VExpr} {x : List Tok} {y : Tok}
    (ht : K.env.HasType K.U K.Γ t (A.subst σ)) (hx : RealAtL K (Down K (Raw K O A σ ρ)) t (A.subst σ) x)
    (hy : Raw K O M (σ.cons t) (ρ.cons (· ∈ x)) y) :
    Raw K O (.lam A M) σ ρ (.lam (A.subst σ) t x y) := ⟨t, x, y, rfl, ht, hx, hy⟩

theorem cons_dom {ρ ρ' : SEnv} (H : ∀ i b, ρ i b → Down K (ρ' i) b) (S : Tok → Prop) :
    ∀ i b, (ρ.cons S) i b → Down K ((ρ'.cons S) i) b
  | 0, _, hb => Down.self hb
  | i+1, b, hb => H i b hb

theorem fin_cons {F1 F : Nat → List Tok} {x : List Tok} {ρ : SEnv}
    (hF1 : ∀ i, ∀ b ∈ F1 i, (ρ.cons (· ∈ x)) i b) (h : ∀ i, ∀ b ∈ F1 (i+1), b ∈ F i) :
    ∀ i b, finEnv F1 i b → Down K ((finEnv F).cons (· ∈ x) i) b
  | 0, b, hb => Down.self (hF1 0 b hb)
  | i+1, b, hb => Down.self (h i b hb)

section
variable (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

theorem Raw_app_intro {f a : VExpr} {σ : Subst} {ρ : SEnv} {D t : VExpr} {x : List Tok} {y : Tok}
    (hf : Down K (Raw K O f σ ρ) (.lam D t x y)) (ht : TmEq K D t (a.subst σ))
    (hx : ∀ b ∈ x, Down K (Raw K O a σ ρ) b) : Down K (Raw K O (.app f a) σ ρ) y := by
  obtain ⟨L, hL, hle⟩ := hf
  cases hle with
  | lam hj e =>
    refine ⟨_, fun y' hy' => ?_, e⟩
    obtain ⟨D', t', x', hm, e1, e2, e3⟩ := hj.mem y' hy'
    simp only [Raw]
    exact ⟨_, _, _, hL _ hm, (e2.symm.trans ht).conv e1, fun b hb => Down.ent henv hΓ₀ hx (e3 b hb)⟩

/-- Raising the semantic environment raises the observations. -/
theorem Raw_mono (M : VExpr) : ∀ (σ : Subst) (ρ ρ' : SEnv), (∀ i b, ρ i b → Down K (ρ' i) b) →
    ∀ τ, Raw K O M σ ρ τ → Down K (Raw K O M σ ρ') τ := by
  induction M with
  | bvar i => intro σ ρ ρ' H τ h; exact H i τ h
  | sort l => intro σ ρ ρ' H τ h; exact Down.self h
  | const c ls => intro σ ρ ρ' H τ h; exact Down.self h
  | app f a ihf iha =>
    intro σ ρ ρ' H y h
    simp only [Raw] at h
    obtain ⟨D, t, x, hf, ht, hx⟩ := h
    exact Raw_app_intro henv hΓ₀ (ihf σ ρ ρ' H _ hf) ht
      (fun b hb => Down.down henv hΓ₀ (Down.mono (iha σ ρ ρ' H) (hx b hb)))
  | lam A M ihA ihM =>
    intro σ ρ ρ' H τ h
    simp only [Raw] at h
    obtain ⟨t, x, y, rfl, ht, hx, hy⟩ := h
    exact Down.lam .refl (fun y' hy' => raw_lam ht
      (RealAtL.mono (fun b hb => Down.down henv hΓ₀ (Down.mono (ihA σ ρ ρ' H) hb)) x hx) hy')
      (ihM (σ.cons t) _ _ (cons_dom H _) y hy)
  | forallE A B ihA ihB =>
    intro σ ρ ρ' H τ h
    simp only [Raw] at h
    rcases h with rfl | ⟨b, rfl, hb⟩ | ⟨t, x, y, rfl, ht, hx, hy⟩
    · exact Down.self raw_pi
    · exact Down.self (raw_dom (Down.down henv hΓ₀ (Down.mono (ihA σ ρ ρ' H) hb)))
    · exact Down.self (raw_cod ht
        (RealAtL.mono (fun b hb => Down.down henv hΓ₀ (Down.mono (ihA σ ρ ρ' H) hb)) x hx)
        (Down.down henv hΓ₀ (Down.mono (ihB (σ.cons t) _ _ (cons_dom H _)) hy)))

theorem Obs_mono {M : VExpr} {σ : Subst} {ρ ρ' : SEnv} (H : ∀ i b, ρ i b → Down K (ρ' i) b)
    {τ : Tok} : Obs K O M σ ρ τ → Obs K O M σ ρ' τ :=
  fun h => Down.down henv hΓ₀ (Down.mono (Raw_mono henv hΓ₀ M σ ρ ρ' H) h)

theorem Raw_mono_fin {M : VExpr} {σ : Subst} {F G : Nat → List Tok} (h : ∀ i, ∀ b ∈ F i, b ∈ G i)
    {τ : Tok} : Down K (Raw K O M σ (finEnv F)) τ → Down K (Raw K O M σ (finEnv G)) τ :=
  Obs_mono henv hΓ₀ (fun i b hb => Down.self (h i b hb))

theorem cont_raw {M : VExpr} {σ : Subst} {ρ : SEnv}
    (ih : ∀ τ, Raw K O M σ ρ τ → ∃ F : Nat → List Tok, (∀ i, ∀ b ∈ F i, ρ i b) ∧
      Down K (Raw K O M σ (finEnv F)) τ) :
    ∀ L : List Tok, (∀ b ∈ L, Raw K O M σ ρ b) →
      ∃ F : Nat → List Tok, (∀ i, ∀ b ∈ F i, ρ i b) ∧ ∀ b ∈ L, Down K (Raw K O M σ (finEnv F)) b
  | [], _ => ⟨fun _ => [], by simp, by simp⟩
  | b :: L, h => by
    obtain ⟨F1, hF1, d1⟩ := ih b (h b (.head _))
    obtain ⟨F2, hF2, d2⟩ := cont_raw ih L (fun c hc => h c (.tail _ hc))
    refine ⟨fun i => F1 i ++ F2 i, ?_, ?_⟩
    · intro i c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hF1 i c hc
      · exact hF2 i c hc
    · intro c hc
      cases hc with
      | head => exact Raw_mono_fin henv hΓ₀ (fun _ _ hc => List.mem_append_left _ hc) d1
      | tail _ hc => exact Raw_mono_fin henv hΓ₀ (fun _ _ hc => List.mem_append_right _ hc) (d2 c hc)

theorem cont_list {M : VExpr} {σ : Subst} {ρ : SEnv}
    (ih : ∀ τ, Raw K O M σ ρ τ → ∃ F : Nat → List Tok, (∀ i, ∀ b ∈ F i, ρ i b) ∧
      Down K (Raw K O M σ (finEnv F)) τ)
    (L : List Tok) (h : ∀ b ∈ L, Down K (Raw K O M σ ρ) b) :
    ∃ F : Nat → List Tok, (∀ i, ∀ b ∈ F i, ρ i b) ∧ ∀ b ∈ L, Down K (Raw K O M σ (finEnv F)) b := by
  obtain ⟨X, hX, eX⟩ := Down.list henv hΓ₀ h
  obtain ⟨F, hF, d⟩ := cont_raw henv hΓ₀ ih X hX
  exact ⟨F, hF, fun b hb => Down.ent henv hΓ₀ d (eX b hb)⟩

/-- Continuity: every observation uses finitely many tokens of the environment. -/
theorem Raw_cont (M : VExpr) : ∀ (σ : Subst) (ρ : SEnv) (τ : Tok), Raw K O M σ ρ τ →
    ∃ F : Nat → List Tok, (∀ i, ∀ b ∈ F i, ρ i b) ∧ Down K (Raw K O M σ (finEnv F)) τ := by
  induction M with
  | bvar i =>
    intro σ ρ τ h
    refine ⟨fun j => if j = i then [τ] else [], ?_, Down.self ?_⟩
    · intro j b hb
      by_cases e : j = i
      · subst e; simp at hb; subst hb; exact h
      · simp [e] at hb
    · show τ ∈ (if i = i then [τ] else []); simp
  | sort l => intro σ ρ τ h; exact ⟨fun _ => [], by simp, Down.self h⟩
  | const => intro σ ρ τ h; exact ⟨fun _ => [], by simp, Down.self h⟩
  | app f a ihf iha =>
    intro σ ρ y h
    simp only [Raw] at h
    obtain ⟨D, t, x, hf, ht, hx⟩ := h
    obtain ⟨F1, hF1, d1⟩ := ihf σ ρ _ hf
    obtain ⟨F2, hF2, d2⟩ := cont_list henv hΓ₀ (iha σ ρ) x hx
    refine ⟨fun i => F1 i ++ F2 i, ?_, Raw_app_intro henv hΓ₀
      (Raw_mono_fin henv hΓ₀ (fun _ _ hc => List.mem_append_left _ hc) d1) ht
      (fun b hb => Raw_mono_fin henv hΓ₀ (fun _ _ hc => List.mem_append_right _ hc) (d2 b hb))⟩
    intro i c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hF1 i c hc
    · exact hF2 i c hc
  | lam A M ihA ihM =>
    intro σ ρ τ h
    simp only [Raw] at h
    obtain ⟨t, x, y, rfl, ht, hx, hy⟩ := h
    obtain ⟨F1, hF1, d1⟩ := ihM (σ.cons t) _ y hy
    obtain ⟨L, hL, rL⟩ := RealAtL.finite x hx
    obtain ⟨F2, hF2, d2⟩ := cont_list henv hΓ₀ (ihA σ ρ) L hL
    refine ⟨fun i => F1 (i+1) ++ F2 i, ?_, ?_⟩
    · intro i c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hF1 (i+1) c hc
      · exact hF2 i c hc
    · exact Down.lam .refl (fun y' hy' => raw_lam ht (RealAtL.mono (fun b hb => Raw_mono_fin henv hΓ₀
        (fun _ _ hc => List.mem_append_right _ hc) (d2 b hb)) x rL) hy')
        (Obs_mono henv hΓ₀ (fin_cons hF1 (fun _ _ hb => List.mem_append_left _ hb)) d1)
  | forallE A B ihA ihB =>
    intro σ ρ τ h
    simp only [Raw] at h
    rcases h with rfl | ⟨b, rfl, hb⟩ | ⟨t, x, y, rfl, ht, hx, hy⟩
    · exact ⟨fun _ => [], by simp, Down.self raw_pi⟩
    · obtain ⟨F, hF, d⟩ := cont_list henv hΓ₀ (ihA σ ρ) [b] (Ent.single hb)
      exact ⟨F, hF, Down.self (raw_dom (d b (.head _)))⟩
    · obtain ⟨F1, hF1, d1⟩ := cont_list henv hΓ₀ (ihB (σ.cons t) _) [y] (Ent.single hy)
      obtain ⟨L, hL, rL⟩ := RealAtL.finite x hx
      obtain ⟨F2, hF2, d2⟩ := cont_list henv hΓ₀ (ihA σ ρ) L hL
      refine ⟨fun i => F1 (i+1) ++ F2 i, ?_, ?_⟩
      · intro i c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact hF1 (i+1) c hc
        · exact hF2 i c hc
      · exact Down.self (raw_cod ht (RealAtL.mono (fun b hb => Raw_mono_fin henv hΓ₀
          (fun _ _ hc => List.mem_append_right _ hc) (d2 b hb)) x rL)
          (Obs_mono henv hΓ₀ (fin_cons hF1 (fun _ _ hb => List.mem_append_left _ hb)) (d1 y (.head _))))

end
end Interp

/-- Related substitutions into the base context, and a semantic environment realizable at both. -/
structure Fits (Γ : List VExpr) (σ₁ σ₂ : Subst) (ρ : SEnv) : Prop where
  sub12 : Ctx.SubstEq K.env K.U K.Γ σ₁ σ₂ Γ
  sub21 : Ctx.SubstEq K.env K.U K.Γ σ₂ σ₁ Γ
  real : ∀ {i A}, Lookup Γ i A → ∀ b, ρ i b → RealAt K (Obs K O A σ₁ ρ) (σ₁ i) (A.subst σ₁) b ∧
    RealAt K (Obs K O A σ₂ ρ) (σ₂ i) (A.subst σ₂) b

/-- What soundness proves for `Γ ⊢ M ≡ N : A`. -/
def Sound (Γ : List VExpr) (M N A : VExpr) : Prop :=
  ∀ σ₁ σ₂ ρ, Fits K O Γ σ₁ σ₂ ρ →
    (∀ τ, Obs K O M σ₁ ρ τ ↔ Obs K O N σ₂ ρ τ) ∧
    (∀ τ, Raw K O M σ₁ ρ τ → RealAt K (Obs K O A σ₁ ρ) (M.subst σ₁) (A.subst σ₁) τ) ∧
    (∀ τ, Raw K O N σ₁ ρ τ → RealAt K (Obs K O A σ₁ ρ) (N.subst σ₁) (A.subst σ₁) τ)

/-- The oracle's rows are sound for an environment `E ≤ K.env`: a constant's row is realizable at its
type and stable under level equivalence, and the two sides of a declared defeq observe the same. The
fields quantify over all `σ`, `ρ`: the terms involved are closed. -/
structure Valid (E : VEnv) : Prop where
  le : E ≤ K.env
  const : ∀ {c ci ls}, E.constants c = some ci → (∀ l ∈ ls, l.WF K.U) → ls.length = ci.uvars →
    ∀ σ ρ τ, O c ls τ →
      RealAt K (Obs K O (ci.type.instL ls) σ ρ) (.const c ls) ((ci.type.instL ls).subst σ) τ
  lv : ∀ {c ci ls ls'}, E.constants c = some ci → (∀ l ∈ ls, l.WF K.U) → (∀ l ∈ ls', l.WF K.U) →
    ls.length = ci.uvars → List.Forall₂ (· ≈ ·) ls ls' → ∀ τ, O c ls τ → Down K (O c ls') τ
  defeq : ∀ {df ls}, E.defeqs df → (∀ l ∈ ls, l.WF K.U) → ls.length = df.uvars → ∀ σ₁ σ₂ ρ τ,
    Obs K O (df.lhs.instL ls) σ₁ ρ τ ↔ Obs K O (df.rhs.instL ls) σ₂ ρ τ


/-! ## Soundness -/

section Soundness
variable {K} {O : Oracle}


theorem raw_app_iff {f a : VExpr} {σ : Subst} {ρ : SEnv} {y : Tok} :
    Raw K O (.app f a) σ ρ y ↔ ∃ D t x, Raw K O f σ ρ (.lam D t x y) ∧ TmEq K D t (a.subst σ) ∧
      ∀ b ∈ x, Down K (Raw K O a σ ρ) b := Iff.rfl

theorem raw_lam_iff {A M : VExpr} {σ : Subst} {ρ : SEnv} {τ : Tok} :
    Raw K O (.lam A M) σ ρ τ ↔ ∃ t x y, τ = .lam (A.subst σ) t x y ∧
      K.env.HasType K.U K.Γ t (A.subst σ) ∧ RealAtL K (Down K (Raw K O A σ ρ)) t (A.subst σ) x ∧
      Raw K O M (σ.cons t) (ρ.cons (· ∈ x)) y := Iff.rfl

theorem obs_sort {l : VLevel} {σ : Subst} {ρ : SEnv} {τ : Tok} :
    Obs K O (.sort l) σ ρ τ ↔ Univ l τ := by
  constructor
  · rintro ⟨L, hL, e⟩
    have hL' : ∀ b ∈ L, b = .sort l := hL
    cases e with
    | sort hm e => cases hL' _ hm; exact ⟨_, rfl, e⟩
    | pi hm => cases hL' _ hm
    | dom hm => cases hL' _ hm
    | cod hm => cases hL' _ hm
    | lam hj e =>
      cases hj with
      | nil => exact absurd e (Ent.nil_false _)
      | cons hm => cases hL' _ hm
    | ind hm => cases hL' _ hm
    | cnil hm _ => cases hL' _ hm
    | carg hj _ hr =>
      cases hj with
      | nil => exact absurd hr (Ent.nil_false _)
      | cons hm => cases hL' _ hm
    | fty hm => cases hL' _ hm
  · rintro ⟨l', rfl, e⟩
    exact ⟨_, Ent.single (show Raw K O (.sort l) σ ρ (.sort l) from rfl), .sort (.head _) e⟩

theorem obs_pi_cod {A B : VExpr} {σ : Subst} {ρ : SEnv} {D t C : VExpr} {x : List Tok} {y : Tok}
    (h : Obs K O (.forallE A B) σ ρ (.cod D t C x y)) :
    ∃ t' x' y', TyEq K K.Γ D (A.subst σ) ∧ TmEq K D t t' ∧ TyEq K K.Γ C (B.subst (σ.cons t')) ∧
      (∀ b ∈ x', Ent K x b) ∧ Ent K [y'] y ∧ K.env.HasType K.U K.Γ t' (A.subst σ) ∧
      RealAtL K (Down K (Raw K O A σ ρ)) t' (A.subst σ) x' ∧
      Down K (Raw K O B (σ.cons t') (ρ.cons (· ∈ x'))) y' := by
  obtain ⟨L, hL, e⟩ := h
  cases e with
  | cod hm e1 e2 c e3 e4 =>
    rcases hL _ hm with h | ⟨b, h, hb⟩ | ⟨t', x', y', h, ht, hx, hy⟩
    · cases h
    · cases h
    · cases h; exact ⟨_, _, _, e1, e2, c, e3, e4, ht, hx, hy⟩

theorem obs_pi_dom {A B : VExpr} {σ : Subst} {ρ : SEnv} {D : VExpr} {b : Tok}
    (h : Obs K O (.forallE A B) σ ρ (.dom D b)) :
    TyEq K K.Γ D (A.subst σ) ∧ ∃ b', Ent K [b'] b ∧ Obs K O A σ ρ b' := by
  obtain ⟨L, hL, e⟩ := h
  cases e with
  | dom hm e1 e2 =>
    rcases hL _ hm with h | ⟨b', h, hb⟩ | ⟨t', x', y', h, ht, hx, hy⟩
    · cases h
    · cases h; exact ⟨e1, _, e2, hb⟩
    · cases h

theorem obs_pi_pi {A B : VExpr} {σ : Subst} {ρ : SEnv} {X Y : VExpr}
    (h : Obs K O (.forallE A B) σ ρ (.pi X Y)) :
    TyEq K K.Γ X (A.subst σ) ∧ TyEq K (X :: K.Γ) Y (B.subst σ.lift) := by
  obtain ⟨L, hL, e⟩ := h
  cases e with
  | pi hm e1 e2 =>
    rcases hL _ hm with h | ⟨b', h, hb⟩ | ⟨t', x', y', h, ht, hx, hy⟩
    · cases h; exact ⟨e1, e2⟩
    · cases h
    · cases h

theorem obs_pi_sort {A B : VExpr} {σ : Subst} {ρ : SEnv} {l : VLevel} :
    ¬Obs K O (.forallE A B) σ ρ (.sort l) := by
  rintro ⟨L, hL, e⟩
  cases e with
  | sort hm => rcases hL _ hm with h | ⟨b', h, hb⟩ | ⟨t', x', y', h, ht, hx, hy⟩ <;> cases h

theorem obs_pi_ind {A B : VExpr} {σ : Subst} {ρ : SEnv} {I : Name} {l : VLevel} {as : List (VExpr × VExpr)} :
    ¬Obs K O (.forallE A B) σ ρ (.ind I l as) := by
  rintro ⟨L, hL, e⟩
  cases e with
  | ind hm => rcases hL _ hm with h | ⟨b', h, hb⟩ | ⟨t', x', y', h, ht, hx, hy⟩ <;> cases h

/-- The only tokens realizable at a Π-type are function tokens. -/
theorem real_pi_lam {A B m T : VExpr} {σ : Subst} {ρ : SEnv} {τ : Tok}
    (h : RealAt K (Obs K O (.forallE A B) σ ρ) m T τ) : ∃ D t x y, τ = .lam D t x y := by
  cases τ with
  | lam D t x y => exact ⟨D, t, x, y, rfl⟩
  | sort l => unfold RealAt at h; exact (obs_pi_sort h).elim
  | pi _ _ => unfold RealAt at h; obtain ⟨_, h⟩ := h; exact (obs_pi_sort h).elim
  | dom _ _ => unfold RealAt at h; obtain ⟨⟨_, h⟩, _⟩ := h; exact (obs_pi_sort h).elim
  | cod _ _ _ _ _ => unfold RealAt at h; obtain ⟨_, h, _⟩ := h; exact (obs_pi_sort h).elim
  | ind _ _ _ => unfold RealAt at h; obtain ⟨_, h, _⟩ := h; exact (obs_pi_sort h).elim
  | cnil _ _ _ => unfold RealAt at h; obtain ⟨_, _, _, _, h⟩ := ChainOK.ind _ h; exact (obs_pi_ind h).elim
  | carg _ _ _ _ =>
    unfold RealAt at h; obtain ⟨_, _, _, _, h⟩ := ChainOK.ind _ h.1; exact (obs_pi_ind h).elim
  | fty _ _ _ => unfold RealAt at h; obtain ⟨⟨_, h⟩, _⟩ := h; exact (obs_pi_sort h).elim

/-- A function token realizable at a Π-type has the Π's domain class and an argument of that domain. -/
theorem real_lam_dom {A B m T : VExpr} {σ : Subst} {ρ : SEnv} {D t : VExpr} {x : List Tok} {y : Tok}
    (h : RealAt K (Obs K O (.forallE A B) σ ρ) m T (.lam D t x y)) :
    TyEq K K.Γ D (A.subst σ) ∧ ∃ t', TmEq K D t t' ∧ K.env.HasType K.U K.Γ t' (A.subst σ) := by
  unfold RealAt at h
  obtain ⟨_, C, h2⟩ := h
  obtain ⟨y', hy'⟩ := RealAt.nonempty y h2
  obtain ⟨t', _, _, eD, et, _, _, _, ht', _, _⟩ := obs_pi_cod hy'
  exact ⟨eD, t', et, ht'⟩

theorem tm_defeq {D D' t t' : VExpr} (h : TmEq K D t t') (ht' : K.env.HasType K.U K.Γ t' D')
    (hD : TyEq K K.Γ D D') : K.env.IsDefEq K.U K.Γ t t' D' := by
  rcases h with rfl | h
  · exact ht'
  · exact hD.defeq h

theorem tm_typed {D D' t t' : VExpr} (h : TmEq K D t t') (ht' : K.env.HasType K.U K.Γ t' D')
    (hD : TyEq K K.Γ D D') : K.env.HasType K.U K.Γ t D' := (tm_defeq h ht' hD).hasType.1

theorem Fits.swap {Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv} (h : Fits K O Γ σ₁ σ₂ ρ) :
    Fits K O Γ σ₂ σ₁ ρ := ⟨h.sub21, h.sub12, fun hl b hb => (h.real hl b hb).symm⟩

theorem Fits.left {Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv} (h : Fits K O Γ σ₁ σ₂ ρ) :
    Fits K O Γ σ₁ σ₁ ρ :=
  ⟨h.sub12.left, h.sub12.left, fun hl b hb => ⟨(h.real hl b hb).1, (h.real hl b hb).1⟩⟩

theorem Fits.right {Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv} (h : Fits K O Γ σ₁ σ₂ ρ) :
    Fits K O Γ σ₂ σ₂ ρ := h.swap.left

theorem Fits.cons {Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv} {A t₁ t₂ : VExpr} {u : VLevel}
    {S : Tok → Prop} (h : Fits K O Γ σ₁ σ₂ ρ) (hA : K.env.HasType K.U Γ A (.sort u))
    (h12 : K.env.IsDefEq K.U K.Γ t₁ t₂ (A.subst σ₁)) (h21 : K.env.IsDefEq K.U K.Γ t₂ t₁ (A.subst σ₂))
    (hS : ∀ b, S b → RealAt K (Obs K O A σ₁ ρ) t₁ (A.subst σ₁) b ∧
      RealAt K (Obs K O A σ₂ ρ) t₂ (A.subst σ₂) b) :
    Fits K O (A :: Γ) (σ₁.cons t₁) (σ₂.cons t₂) (ρ.cons S) where
  sub12 := .cons h.sub12 hA h12
  sub21 := .cons h.sub21 hA h21
  real := by
    intro i B hl b hb
    cases hl with
    | zero => simp only [Obs_weak, lift_subst]; exact hS b hb
    | succ hl => simp only [Obs_weak, lift_subst]; exact h.real hl b hb

theorem Sound.symm {Γ : List VExpr} {M N A : VExpr} (h : Sound K O Γ M N A) : Sound K O Γ N M A :=
  fun σ₁ σ₂ ρ hf =>
    ⟨fun τ => ((h σ₂ σ₁ ρ hf.swap).1 τ).symm, (h σ₁ σ₂ ρ hf).2.2, (h σ₁ σ₂ ρ hf).2.1⟩

/-- A sound defeq's left side observes the same under both substitutions. -/
theorem Sound.congr {Γ : List VExpr} {M N A : VExpr} (h : Sound K O Γ M N A) {σ₁ σ₂ : Subst}
    {ρ : SEnv} (hf : Fits K O Γ σ₁ σ₂ ρ) (τ : Tok) : Obs K O M σ₁ ρ τ ↔ Obs K O M σ₂ ρ τ :=
  ((h σ₁ σ₂ ρ hf).1 τ).trans ((h σ₂ σ₂ ρ hf.right).1 τ).symm

/-- A type whose raw observations are realizable at its universe: all its observations are. -/
theorem tyReal_of {A : VExpr} {σ : Subst} {ρ : SEnv} {u : VLevel}
    (h : ∀ τ, Raw K O A σ ρ τ → RealAt K (Obs K O (.sort u) σ ρ) (A.subst σ) ((VExpr.sort u).subst σ) τ) :
    TyReal K (Obs K O A σ ρ) (A.subst σ) := by
  rintro τ ⟨L, h', le⟩
  exact ⟨u, RealAt.down_univ τ le (fun b hb => RealAt.mono (fun _ h => obs_sort.1 h) b (h b (h' b hb))) .refl⟩

/-- A sound type's observations are realizable at its universe, for the type itself. -/
theorem Sound.tyReal {Γ : List VExpr} {A A' : VExpr} {u : VLevel} (s : Sound K O Γ A A' (.sort u))
    {σ₁ σ₂ : Subst} {ρ : SEnv} (hf : Fits K O Γ σ₁ σ₂ ρ) : TyReal K (Obs K O A σ₁ ρ) (A.subst σ₁) :=
  tyReal_of (s σ₁ σ₂ ρ hf).2.1

/-- A Π's observations sliced at one argument are realizable at a universe for the codomain. -/
theorem TyReal.cod {P : Tok → Prop} {T D t C : VExpr} {x : List Tok} (h : TyReal K P T) :
    TyReal K (fun y => P (.cod D t C x y)) C := by
  intro y hy
  obtain ⟨u, hu⟩ := h _ hy
  unfold RealAt at hu
  obtain ⟨_, _, l', _, _, _, _, h3⟩ := hu
  exact ⟨l', h3⟩

/-- A `cod` observation of a type records how applications of its functions compute. -/
theorem TyReal.codOK {P : Tok → Prop} {T D t C : VExpr} {x : List Tok} {y : Tok} (h : TyReal K P T)
    (hy : P (.cod D t C x y)) : CodOK K T D t C ∧ K.env.HasType K.U K.Γ t D := by
  obtain ⟨u, hu⟩ := h _ hy
  unfold RealAt at hu
  obtain ⟨_, _, _, _, _, ht, hc, _⟩ := hu
  exact ⟨hc, ht⟩

theorem RealAtL.retype {P : Tok → Prop} {m T T' : VExpr} (e : TyEq K K.Γ T T') (x : List Tok)
    (h : RealAtL K P m T x) : RealAtL K P m T' x :=
  (realAtL_iff x).2 fun b hb => RealAt.retype b e ((realAtL_iff x).1 h b hb)

/-- Move a realizer along a larger observation set, a type conversion and a term conversion. -/
theorem RealAt.move {P Q : Tok → Prop} {m m' T T' : VExpr} (hPQ : ∀ τ, P τ → Q τ) (TQ : TyReal K Q T')
    (eT : TyEq K K.Γ T T') (em : K.env.IsDefEq K.U K.Γ m m' T') (τ : Tok) (h : RealAt K P m T τ) :
    RealAt K Q m' T' τ :=
  RealAt.conv τ TQ em (RealAt.retype τ eT (RealAt.mono hPQ τ h))

theorem cons_le {ρ : SEnv} {S S' : Tok → Prop} (h : ∀ b, S b → Down K S' b) :
    ∀ i b, (ρ.cons S) i b → Down K ((ρ.cons S') i) b
  | 0, b, hb => h b hb
  | _+1, _, hb => Down.self hb

end Soundness

theorem _root_.Lean4Lean.VEnv.IsDefEqStrong.dk {E env : VEnv} {U : Nat} {Γ : List VExpr} {a b A : VExpr}
    (H : E.IsDefEqStrong U Γ a b A) (hle : E ≤ env) : env.IsDefEq U Γ a b A := H.defeq.mono hle

theorem forall₂_length {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) :
    a.length = b.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem forall₂_lv_symm {a b : List VLevel} (h : List.Forall₂ (· ≈ ·) a b) : List.Forall₂ (· ≈ ·) b a := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (lv_symm e) ih

section Soundness2
variable {K} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

theorem eqv_of {M N : VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv}
    (h1 : ∀ τ, Raw K O M σ₁ ρ τ → Obs K O N σ₂ ρ τ) (h2 : ∀ τ, Raw K O N σ₂ ρ τ → Obs K O M σ₁ ρ τ) :
    ∀ τ, Obs K O M σ₁ ρ τ ↔ Obs K O N σ₂ ρ τ := fun _ =>
  ⟨fun h => Down.down henv hΓ₀ (Down.mono h1 h), fun h => Down.down henv hΓ₀ (Down.mono h2 h)⟩

theorem subst_defeq {Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv} {a a' A : VExpr}
    (hf : Fits K O Γ σ₁ σ₂ ρ) (h : K.env.IsDefEq K.U Γ a a' A) :
    K.env.IsDefEq K.U K.Γ (a.subst σ₁) (a'.subst σ₂) (A.subst σ₁) :=
  h.substDF henv hf.sub12.wf hΓ₀ hf.sub12

/-- Extend a fit by one argument pair, from the realizability of its observations on the left. -/
theorem Fits.cons' {Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv} {A A' t₁ t₂ : VExpr} {u : VLevel}
    {S : Tok → Prop} (hf : Fits K O Γ σ₁ σ₂ ρ) (hA : K.env.HasType K.U Γ A (.sort u))
    (sA : Sound K O Γ A A' (.sort u)) (h12 : K.env.IsDefEq K.U K.Γ t₁ t₂ (A.subst σ₁))
    (hS : ∀ b, S b → RealAt K (Obs K O A σ₁ ρ) t₁ (A.subst σ₁) b) :
    Fits K O (A :: Γ) (σ₁.cons t₁) (σ₂.cons t₂) (ρ.cons S) := by
  have eA := subst_defeq henv hΓ₀ hf hA
  refine Fits.cons hf hA h12 (IsDefEq.defeqDF eA h12.symm) fun b hb => ⟨hS b hb, ?_⟩
  exact RealAt.move (fun τ => (sA.congr hf τ).1) (sA.tyReal hf.right) (.inr (.one eA))
    (IsDefEq.defeqDF eA h12) b (hS b hb)

theorem lam_fwd {Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv} {A A' B body body' : VExpr}
    {u : VLevel} (hf : Fits K O Γ σ₁ σ₂ ρ) (hAA' : K.env.IsDefEq K.U Γ A A' (.sort u))
    (sA : Sound K O Γ A A' (.sort u)) (sb : Sound K O (A :: Γ) body body' B) :
    ∀ τ, Raw K O (.lam A body) σ₁ ρ τ → Obs K O (.lam A' body') σ₂ ρ τ := by
  intro τ h
  obtain ⟨t, x, y, rfl, ht, hx, hy⟩ := raw_lam_iff.1 h
  have e12 := subst_defeq henv hΓ₀ hf hAA'
  have hf' := Fits.cons' henv hΓ₀ hf hAA'.hasType.1 sA ht ((realAtL_iff x).1 hx)
  have hx' : RealAtL K (Down K (Raw K O A' σ₂ ρ)) t (A'.subst σ₂) x :=
    RealAtL.retype (.inr (.one e12)) x (RealAtL.mono (fun τ => ((sA σ₁ σ₂ ρ hf).1 τ).1) x hx)
  exact Down.lam (.inr (.one e12)) (fun y' hy' => raw_lam (IsDefEq.defeqDF e12 ht) hx' hy')
    (((sb _ _ _ hf').1 y).1 (Down.self hy))

theorem pi_fwd {Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv} {A A' body body' : VExpr}
    {u v : VLevel} (hf : Fits K O Γ σ₁ σ₂ ρ) (hAA' : K.env.IsDefEq K.U Γ A A' (.sort u))
    (sA : Sound K O Γ A A' (.sort u)) (hb : K.env.IsDefEq K.U (A :: Γ) body body' (.sort v))
    (sb : Sound K O (A :: Γ) body body' (.sort v)) :
    ∀ τ, Raw K O (.forallE A body) σ₁ ρ τ → Obs K O (.forallE A' body') σ₂ ρ τ := by
  have e12 := subst_defeq henv hΓ₀ hf hAA'
  intro τ h
  rcases h with rfl | ⟨b, rfl, hb'⟩ | ⟨t, x, y, rfl, ht, hx, hy⟩
  · have W := hf.sub12.lift henv hAA'.hasType.1
    have c2 : OnCtx (A.subst σ₁ :: K.Γ) (K.env.IsType K.U) := by
      unfold OnCtx; exact ⟨hΓ₀, _, e12.hasType.1⟩
    have := hb.substDF henv W.wf c2 W
    exact Down.one raw_pi (.pi (.head _) (.inr (.one e12)) (.inr (.one this)))
  · exact Down.one (raw_dom (((sA σ₁ σ₂ ρ hf).1 b).1 hb')) (.dom (.head _) (.inr (.one e12)) (Ent.mem b (.head _)))
  · have hf' := Fits.cons' henv hΓ₀ hf hAA'.hasType.1 sA ht ((realAtL_iff x).1 hx)
    have hx' : RealAtL K (Down K (Raw K O A' σ₂ ρ)) t (A'.subst σ₂) x :=
      RealAtL.retype (.inr (.one e12)) x (RealAtL.mono (fun τ => ((sA σ₁ σ₂ ρ hf).1 τ).1) x hx)
    exact Down.one (raw_cod (IsDefEq.defeqDF e12 ht) hx' (((sb _ _ _ hf').1 y).1 hy))
      (.cod (.head _) (.inr (.one e12)) (.inl rfl) (.inr (.one (subst_defeq henv hΓ₀ hf' hb)))
        (Ent.memL x) (Ent.mem y (.head _)))

/-- β for a substituted abstraction at an argument of its domain. -/
theorem beta_subst {Γ : List VExpr} {σ : Subst} {ρ : SEnv} {A M B t : VExpr} {u : VLevel}
    (hf : Fits K O Γ σ σ ρ) (hA : K.env.HasType K.U Γ A (.sort u)) (hM : K.env.HasType K.U (A :: Γ) M B)
    (ht : K.env.HasType K.U K.Γ t (A.subst σ)) :
    K.env.IsDefEq K.U K.Γ (M.subst (σ.cons t)) (.app ((VExpr.lam A M).subst σ) t) (B.subst (σ.cons t)) := by
  have eA := subst_defeq henv hΓ₀ hf hA
  have W := hf.sub12.lift henv hA
  have c2 : OnCtx (A.subst σ :: K.Γ) (K.env.IsType K.U) := by
    unfold OnCtx; exact ⟨hΓ₀, _, eA.hasType.1⟩
  have hβ := IsDefEq.beta (hM.substDF henv W.wf c2 W) ht
  rw [inst_subst_lift, inst_subst_lift] at hβ
  exact hβ.symm

/-- Function terms are realizable at a Π-type whose domain class contains theirs. -/
theorem real_lam {σ : Subst} {ρ : SEnv} {X A B M : VExpr} {u : VLevel}
    (hXA : K.env.IsDefEq K.U K.Γ (X.subst σ) (A.subst σ) (.sort u))
    (hobs : ∀ τ, Obs K O X σ ρ τ → Obs K O A σ ρ τ)
    (TB : ∀ t x, K.env.HasType K.U K.Γ t (X.subst σ) → RealAtL K (Down K (Raw K O X σ ρ)) t (X.subst σ) x →
      TyReal K (Obs K O B (σ.cons t) (ρ.cons (· ∈ x))) (B.subst (σ.cons t)))
    (hβ : ∀ t, K.env.HasType K.U K.Γ t (X.subst σ) →
      K.env.IsDefEq K.U K.Γ (M.subst (σ.cons t)) (.app ((VExpr.lam X M).subst σ) t) (B.subst (σ.cons t)))
    (hM : ∀ t x, K.env.HasType K.U K.Γ t (X.subst σ) → RealAtL K (Down K (Raw K O X σ ρ)) t (X.subst σ) x →
      ∀ y, Raw K O M (σ.cons t) (ρ.cons (· ∈ x)) y →
        RealAt K (Obs K O B (σ.cons t) (ρ.cons (· ∈ x))) (M.subst (σ.cons t)) (B.subst (σ.cons t)) y) :
    ∀ τ, Raw K O (.lam X M) σ ρ τ →
      RealAt K (Obs K O (.forallE A B) σ ρ) ((VExpr.lam X M).subst σ) ((VExpr.forallE A B).subst σ) τ := by
  intro τ h
  obtain ⟨t, x, y, rfl, ht, hx, hy⟩ := raw_lam_iff.1 h
  have eX : TyEq K K.Γ (X.subst σ) (A.subst σ) := .inr (.one hXA)
  unfold RealAt
  refine ⟨RealAtL.mono (fun b hb => ?_) x hx, B.subst (σ.cons t), RealAt.mono (fun y' hy' => ?_) y
    (RealAt.conv y (TB t x ht hx) (hβ t ht) (hM t x ht hx y hy))⟩
  · exact Down.one (raw_dom (hobs b hb)) (.dom (.head _) eX (Ent.mem b (.head _)))
  · exact Down.one (raw_cod (IsDefEq.defeqDF hXA ht) (RealAtL.retype eX x (RealAtL.mono hobs x hx)) hy')
      (.cod (.head _) eX (.inl rfl) .refl (Ent.memL x) (Ent.mem y' (.head _)))

/-- Π-types are realizable at `Sort (imax u v)`, and their `cod` observations compute applications. -/
theorem real_pi {Γ : List VExpr} {σ : Subst} {ρ : SEnv} {X Y : VExpr} {u v : VLevel}
    (hf : Fits K O Γ σ σ ρ) (hXt : K.env.HasType K.U Γ X (.sort u))
    (hYt : K.env.HasType K.U (X :: Γ) Y (.sort v))
    (hX : ∀ b, Raw K O X σ ρ b → RealAt K (Univ u) (X.subst σ) (.sort u) b)
    (hY : ∀ t x, K.env.HasType K.U K.Γ t (X.subst σ) → RealAtL K (Down K (Raw K O X σ ρ)) t (X.subst σ) x →
      ∀ y, Raw K O Y (σ.cons t) (ρ.cons (· ∈ x)) y → RealAt K (Univ v) (Y.subst (σ.cons t)) (.sort v) y) :
    ∀ τ, Raw K O (.forallE X Y) σ ρ τ → RealAt K (Obs K O (.sort (.imax u v)) σ ρ)
      ((VExpr.forallE X Y).subst σ) ((VExpr.sort (.imax u v)).subst σ) τ := by
  have top : Obs K O (.sort (.imax u v)) σ ρ (.sort (.imax u v)) := obs_sort.2 ⟨_, rfl, lv_refl⟩
  intro τ h
  rcases h with rfl | ⟨b, rfl, hb⟩ | ⟨t, x, y, rfl, ht, hx, hy⟩
  · unfold RealAt; exact ⟨_, top⟩
  · unfold RealAt
    obtain ⟨L, hL, hle⟩ := hb
    exact ⟨⟨_, top⟩, u, RealAt.down_univ b hle (fun c hc => hX c (hL c hc)) .refl⟩
  · unfold RealAt
    obtain ⟨L, hL, hle⟩ := hy
    refine ⟨_, top, v, fun e => VLevel.imax_eq_zero.1 e, ⟨_, .inl rfl⟩, ht, ?_,
      RealAt.down_univ y hle (fun c hc => hY t x ht hx c (hL c hc)) .refl⟩
    intro f f' s hff hs
    have W : Ctx.SubstEq K.env K.U K.Γ (σ.cons s) (σ.cons t) (X :: Γ) := .cons hf.sub12 hXt hs
    have eY := hYt.substDF henv W.wf hΓ₀ W
    have happ := IsDefEq.appDF hff hs
    rw [inst_subst_lift] at happ
    exact IsDefEq.defeqDF eY happ

/-- Soundness of a Π from soundness of its parts (the `forallEDF` rule). -/
theorem sound_pi {Γ : List VExpr} {A A' B B' : VExpr} {u v : VLevel}
    (hAA' : K.env.IsDefEq K.U Γ A A' (.sort u)) (hb : K.env.IsDefEq K.U (A :: Γ) B B' (.sort v))
    (hb' : K.env.IsDefEq K.U (A' :: Γ) B B' (.sort v)) (sA : Sound K O Γ A A' (.sort u))
    (sb : Sound K O (A :: Γ) B B' (.sort v)) (sb' : Sound K O (A' :: Γ) B B' (.sort v)) :
    Sound K O Γ (.forallE A B) (.forallE A' B') (.sort (.imax u v)) := by
  intro σ₁ σ₂ ρ hf
  have hA := hAA'.hasType.1
  have hA' := hAA'.hasType.2
  refine ⟨eqv_of henv hΓ₀ (pi_fwd henv hΓ₀ hf hAA' sA hb sb)
    (pi_fwd henv hΓ₀ hf.swap hAA'.symm sA.symm hb'.symm sb'.symm), ?_, ?_⟩
  · refine real_pi henv hΓ₀ hf.left hA hb.hasType.1
      (fun b h => RealAt.mono (fun _ h => obs_sort.1 h) b ((sA σ₁ σ₂ ρ hf).2.1 b h)) ?_
    intro t x ht hx y hy
    exact RealAt.mono (fun _ h => obs_sort.1 h) y
      ((sb _ _ _ (Fits.cons' henv hΓ₀ hf.left hA sA ht ((realAtL_iff x).1 hx))).2.1 y hy)
  · refine real_pi henv hΓ₀ hf.left hA' hb'.hasType.2
      (fun b h => RealAt.mono (fun _ h => obs_sort.1 h) b ((sA σ₁ σ₂ ρ hf).2.2 b h)) ?_
    intro t x ht hx y hy
    exact RealAt.mono (fun _ h => obs_sort.1 h) y
      ((sb' _ _ _ (Fits.cons' henv hΓ₀ hf.left hA' sA.symm ht ((realAtL_iff x).1 hx))).2.2 y hy)

/-- Applications are realizable at the instantiated codomain. -/
theorem real_app {Γ : List VExpr} {σ : Subst} {ρ : SEnv} {A B f a : VExpr} {u v : VLevel}
    (hf : Fits K O Γ σ σ ρ) (hA : K.env.HasType K.U Γ A (.sort u))
    (hB : K.env.HasType K.U (A :: Γ) B (.sort v)) (sA : Sound K O Γ A A (.sort u))
    (sB : Sound K O (A :: Γ) B B (.sort v)) (TR : TyReal K (Obs K O (.forallE A B) σ ρ) ((VExpr.forallE A B).subst σ))
    (ha : K.env.HasType K.U K.Γ (a.subst σ) (A.subst σ))
    (hfty : K.env.HasType K.U K.Γ (f.subst σ) ((VExpr.forallE A B).subst σ))
    (hfr : ∀ τ, Raw K O f σ ρ τ →
      RealAt K (Obs K O (.forallE A B) σ ρ) (f.subst σ) ((VExpr.forallE A B).subst σ) τ) :
    ∀ y, Raw K O (.app f a) σ ρ y →
      RealAt K (Obs K O (B.inst a) σ ρ) ((VExpr.app f a).subst σ) ((B.inst a).subst σ) y := by
  intro y h
  obtain ⟨D, t, x, hfl, htm, hx⟩ := raw_app_iff.1 h
  have hr := hfr _ hfl
  unfold RealAt at hr
  obtain ⟨_, C, hr2⟩ := hr
  obtain ⟨y0, hy0⟩ := RealAt.nonempty y hr2
  obtain ⟨hc, htD⟩ := TR.codOK hy0
  obtain ⟨t0, _, _, eD0, et0, eC0, _, _, _, _, _⟩ := obs_pi_cod hy0
  have e0 : K.env.IsDefEq K.U K.Γ t0 (a.subst σ) (A.subst σ) := tm_defeq (et0.symm.trans htm) ha eD0
  have W : Ctx.SubstEq K.env K.U K.Γ (σ.cons t0) (σ.cons (a.subst σ)) (A :: Γ) := .cons hf.sub12 hA e0
  have eB := hB.substDF henv W.wf hΓ₀ W
  rw [← inst_subst_cons] at eB
  have eC : TyEq K K.Γ C ((B.inst a).subst σ) := eC0.trans (.inr (.one eB))
  have hs : K.env.IsDefEq K.U K.Γ (a.subst σ) t D := by
    rcases htm with rfl | e
    · exact htD
    · exact e.symm
  have happ : K.env.IsDefEq K.U K.Γ (.app (f.subst σ) t) (.app (f.subst σ) (a.subst σ)) C :=
    (hc _ _ _ hfty hs).symm
  refine RealAt.retype y eC (RealAt.mono (fun y' hy' => ?_) y (RealAt.conv y TR.cod happ hr2))
  · obtain ⟨t', x', y'', eD, et, _, ex, ey, ht', hx', hy''⟩ := obs_pi_cod hy'
    have e1 : K.env.IsDefEq K.U K.Γ t' (a.subst σ) (A.subst σ) := tm_defeq (et.symm.trans htm) ha eD
    have hfit : Fits K O (A :: Γ) (σ.cons t') (σ.cons (a.subst σ)) (ρ.cons (· ∈ x')) :=
      Fits.cons' henv hΓ₀ hf hA sA e1 ((realAtL_iff x').1 hx')
    have h1 : Obs K O B (σ.cons (a.subst σ)) (ρ.cons (· ∈ x')) y' :=
      ((sB _ _ _ hfit).1 y').1 (Down.of_le henv hΓ₀ ey hy'')
    rw [Obs_inst]
    exact Obs_mono henv hΓ₀ (cons_le (fun b hb => Down.ent henv hΓ₀ hx (ex b hb))) h1

theorem app_fwd {Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv} {A B f f' a a' : VExpr}
    (hf : Fits K O Γ σ₁ σ₂ ρ) (sF : Sound K O Γ f f' (.forallE A B)) (sa : Sound K O Γ a a' A)
    (haa : K.env.IsDefEq K.U Γ a a' A) :
    ∀ y, Raw K O (.app f a) σ₁ ρ y → Obs K O (.app f' a') σ₂ ρ y := by
  intro y h
  obtain ⟨D, t, x, hfl, htm, hx⟩ := raw_app_iff.1 h
  obtain ⟨eD, _⟩ := real_lam_dom ((sF σ₁ σ₂ ρ hf).2.1 _ hfl)
  have hl : Obs K O f' σ₂ ρ (.lam D t x y) := ((sF σ₁ σ₂ ρ hf).1 _).1 (Down.self hfl)
  have e : TmEq K (A.subst σ₁) (a.subst σ₁) (a'.subst σ₂) := .inr (subst_defeq henv hΓ₀ hf haa)
  exact Raw_app_intro henv hΓ₀ hl (htm.trans (e.conv eD.symm))
    (fun b hb => ((sa σ₁ σ₂ ρ hf).1 b).1 (hx b hb))

omit henv hΓ₀ in
/-- Nothing is observed of a proof. -/
theorem proof_empty {Γ : List VExpr} {σ₁ σ₂ : Subst} {ρ : SEnv} {p h h' : VExpr}
    (hf : Fits K O Γ σ₁ σ₂ ρ) (sp : Sound K O Γ p p (.sort .zero)) (sh : Sound K O Γ h h' p) :
    ∀ τ, ¬Raw K O h σ₁ ρ τ := by
  intro τ hτ
  refine RealAt.prop_empty τ (fun τ' hτ' => ?_) ((sh σ₁ σ₂ ρ hf).2.1 τ hτ)
  obtain ⟨L, hL, hle⟩ := hτ'
  exact ⟨_, _, RealAt.down_univ τ' hle (fun c hc => RealAt.mono (fun _ h => obs_sort.1 h) c
    ((sp σ₁ σ₂ ρ hf).2.1 c (hL c hc))) .refl⟩

/-- The β-redex is realizable at the instantiated codomain. -/
theorem real_beta {Γ : List VExpr} {σ : Subst} {ρ : SEnv} {A B e e' : VExpr} {u v : VLevel}
    (hf : Fits K O Γ σ σ ρ) (hA : K.env.HasType K.U Γ A (.sort u))
    (hB : K.env.HasType K.U (A :: Γ) B (.sort v)) (he : K.env.HasType K.U (A :: Γ) e B)
    (he' : K.env.HasType K.U Γ e' A) (sA : Sound K O Γ A A (.sort u)) (sB : Sound K O (A :: Γ) B B (.sort v))
    (se : Sound K O (A :: Γ) e e B) (se' : Sound K O Γ e' e' A) :
    ∀ y, Raw K O (.app (.lam A e) e') σ ρ y →
      RealAt K (Obs K O (B.inst e') σ ρ) ((VExpr.app (.lam A e) e').subst σ) ((B.inst e').subst σ) y := by
  intro y h
  obtain ⟨D, t, x, hfl, htm, hx⟩ := raw_app_iff.1 h
  obtain ⟨t₀, x₀, y₀, heq, ht, hx0, hy⟩ := raw_lam_iff.1 hfl
  cases heq
  have e0 := subst_defeq henv hΓ₀ hf he'
  have e1 := tm_defeq htm e0.hasType.1 .refl
  have hfit := Fits.cons' (S := (· ∈ x)) henv hΓ₀ hf hA sA e1 ((realAtL_iff x).1 hx0)
  have hfa := Fits.cons' (S := Raw K O e' σ ρ) henv hΓ₀ hf hA sA e0 (se' σ σ ρ hf).2.1
  have r := (se _ _ _ (Fits.cons' (S := (· ∈ x)) henv hΓ₀ hf hA sA ht ((realAtL_iff x).1 hx0))).2.1 y hy
  have eB := subst_defeq henv hΓ₀ hfit hB
  rw [← inst_subst_cons] at eB
  have ee := subst_defeq henv hΓ₀ hfit he
  rw [← inst_subst_cons] at ee
  have hβ := subst_defeq henv hΓ₀ hf (IsDefEq.beta he he')
  have TQ : TyReal K (Obs K O (B.inst e') σ ρ) ((B.inst e').subst σ) := by
    rw [Obs_inst, inst_subst_cons]; exact sB.tyReal hfa
  refine RealAt.move (fun τ hτ => ?_) TQ (.inr (.one eB)) ((IsDefEq.defeqDF eB ee).trans hβ.symm) y r
  rw [Obs_inst]
  exact Obs_mono henv hΓ₀ (cons_le (fun b hb => hx b hb)) (((sB _ _ _ hfit).1 τ).1 hτ)

/-- The η-expansion of a function is realizable at its Π-type. -/
theorem real_eta {Γ : List VExpr} {σ : Subst} {ρ : SEnv} {A B e : VExpr} {u v : VLevel}
    (hf : Fits K O Γ σ σ ρ) (hA : K.env.HasType K.U Γ A (.sort u))
    (hB : K.env.HasType K.U (A :: Γ) B (.sort v)) (he : K.env.HasType K.U Γ e (.forallE A B))
    (sA : Sound K O Γ A A (.sort u)) (sB : Sound K O (A :: Γ) B B (.sort v))
    (se : Sound K O Γ e e (.forallE A B)) :
    ∀ τ, Raw K O (.lam A (.app e.lift (.bvar 0))) σ ρ τ →
      RealAt K (Obs K O (.forallE A B) σ ρ) ((VExpr.lam A (.app e.lift (.bvar 0))).subst σ)
        ((VExpr.forallE A B).subst σ) τ := by
  have TR := (sound_pi henv hΓ₀ hA hB hB sA sB sB).tyReal hf
  have hη := subst_defeq henv hΓ₀ hf (IsDefEq.eta he)
  intro τ h
  obtain ⟨t, x, y, rfl, ht, hx, hy⟩ := raw_lam_iff.1 h
  obtain ⟨D, t', x', hfl, htm, hx'⟩ := raw_app_iff.1 hy
  rw [Raw_weak] at hfl
  have hr := (se σ σ ρ hf).2.1 _ hfl
  obtain ⟨eD, _⟩ := real_lam_dom hr
  have htm' : TmEq K D t' t := htm
  unfold RealAt at hr ⊢
  obtain ⟨_, C, hr2⟩ := hr
  refine ⟨RealAtL.mono (fun b hb => ?_) x hx, C, ?_⟩
  · exact Down.one (raw_dom hb) (.dom (.head _) .refl (Ent.mem b (.head _)))
  · obtain ⟨y0, hy0⟩ := RealAt.nonempty y hr2
    obtain ⟨hc, htD⟩ := TR.codOK hy0
    have hs : K.env.IsDefEq K.U K.Γ t t' D := by
      rcases htm' with rfl | e
      · exact htD
      · exact e.symm
    refine RealAt.conv y TR.cod (hc _ _ _ hη hs).symm (RealAt.mono (fun y' hy' => ?_) y hr2)
    refine Down.of_le henv hΓ₀ (.cod (.head _) eD.symm (htm'.symm.conv eD) .refl (fun b hb => ?_)
      (Ent.mem y' (.head _))) hy'
    obtain ⟨L, hL, hle⟩ := hx' b hb
    exact Ent.weaken hL hle

theorem sound {E : VEnv} (hv : Valid K O E) {Γ : List VExpr} {M N A : VExpr}
    (H : E.IsDefEqStrong K.U Γ M N A) : Sound K O Γ M N A := by
  induction H with
  | bvar hl _ _ _ =>
    intro σ₁ σ₂ ρ hf
    exact ⟨fun _ => Iff.rfl, fun τ h => (hf.real hl τ h).1, fun τ h => (hf.real hl τ h).1⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 =>
    intro σ₁ σ₂ ρ hf
    exact ⟨fun τ => ((ih1 σ₁ σ₂ ρ hf).1 τ).trans ((ih2 σ₂ σ₂ ρ hf.right).1 τ),
      (ih1 σ₁ σ₂ ρ hf).2.1, (ih2 σ₁ σ₂ ρ hf).2.2⟩
  | sortDF _ _ e =>
    intro σ₁ σ₂ ρ hf
    refine ⟨fun τ => obs_sort.trans ((univ_congr e τ).trans obs_sort.symm), ?_, ?_⟩
    · intro τ h; obtain rfl := h; unfold RealAt; exact obs_sort.2 ⟨_, rfl, lv_refl⟩
    · intro τ h; obtain rfl := h; unfold RealAt
      exact obs_sort.2 ⟨_, rfl, VLevel.succ_congr (lv_symm e)⟩
  | constDF h1 h2 h3 h4 h5 _ _ h8 _ ihT =>
    intro σ₁ σ₂ ρ hf
    have h4' := forall₂_length h5 ▸ h4
    refine ⟨fun τ => ⟨fun ⟨_, h', le⟩ => ?_, fun ⟨_, h', le⟩ => ?_⟩,
      fun τ h => hv.const h1 h2 h4 σ₁ ρ τ h, fun τ h => ?_⟩
    · exact Down.ent henv hΓ₀ (fun b hb => hv.lv h1 h2 h3 h4 h5 b (h' b hb)) le
    · exact Down.ent henv hΓ₀ (fun b hb => hv.lv h1 h3 h2 h4' (forall₂_lv_symm h5) b (h' b hb)) le
    · exact RealAt.retype τ (.inr (.one (subst_defeq henv hΓ₀ hf.left (h8.dk hv.le).symm)))
        (RealAt.mono (fun τ' h' => ((ihT σ₁ σ₁ ρ hf.left).1 τ').2 h') τ (hv.const h1 h3 h4' σ₁ ρ τ h))
  | appDF _ _ hA hB hff ha hBa ihA ihB ihf iha ihBa =>
    intro σ₁ σ₂ ρ hf
    have hA := hA.dk hv.le
    have hB := hB.dk hv.le
    have hff := hff.dk hv.le
    have ha := ha.dk hv.le
    have TR := (sound_pi henv hΓ₀ hA hB hB ihA ihB ihB).tyReal hf.left
    refine ⟨eqv_of henv hΓ₀ (app_fwd henv hΓ₀ hf ihf iha ha)
      (app_fwd henv hΓ₀ hf.swap ihf.symm iha.symm ha.symm), ?_, ?_⟩
    · exact real_app henv hΓ₀ hf.left hA hB ihA ihB TR (subst_defeq henv hΓ₀ hf.left ha.hasType.1)
        (subst_defeq henv hΓ₀ hf.left hff.hasType.1) (ihf σ₁ σ₂ ρ hf).2.1
    · intro y h
      refine RealAt.retype y (.inr (.one (subst_defeq henv hΓ₀ hf.left (hBa.dk hv.le).symm)))
        (RealAt.mono (fun τ hτ => ((ihBa σ₁ σ₁ ρ hf.left).1 τ).2 hτ) y ?_)
      exact real_app henv hΓ₀ hf.left hA hB ihA ihB TR (subst_defeq henv hΓ₀ hf.left ha.hasType.2)
        (subst_defeq henv hΓ₀ hf.left hff.hasType.2) (ihf σ₁ σ₂ ρ hf).2.2 y h
  | lamDF _ _ hAA' hB hB' hb hb' ihA ihB ihB' ihb ihb' =>
    intro σ₁ σ₂ ρ hf
    have hAA' := hAA'.dk hv.le
    have hA := hAA'.hasType.1
    have hA' := hAA'.hasType.2
    refine ⟨eqv_of henv hΓ₀ (lam_fwd henv hΓ₀ hf hAA' ihA ihb)
      (lam_fwd henv hΓ₀ hf.swap hAA'.symm ihA.symm ihb'.symm), ?_, ?_⟩
    · refine real_lam henv hΓ₀ (subst_defeq henv hΓ₀ hf.left hA) (fun _ h => h)
        (fun t x ht hx => ihB.tyReal (Fits.cons' henv hΓ₀ hf.left hA ihA ht ((realAtL_iff x).1 hx)))
        (fun t ht => beta_subst henv hΓ₀ hf.left hA (hb.dk hv.le).hasType.1 ht) ?_
      intro t x ht hx y hy
      exact (ihb _ _ _ (Fits.cons' henv hΓ₀ hf.left hA ihA ht ((realAtL_iff x).1 hx))).2.1 y hy
    · refine real_lam henv hΓ₀ (subst_defeq henv hΓ₀ hf.left hAA'.symm)
        (fun τ h => ((ihA σ₁ σ₁ ρ hf.left).1 τ).2 h)
        (fun t x ht hx => ihB'.tyReal (Fits.cons' henv hΓ₀ hf.left hA' ihA.symm ht ((realAtL_iff x).1 hx)))
        (fun t ht => beta_subst henv hΓ₀ hf.left hA' (hb'.dk hv.le).hasType.2 ht) ?_
      intro t x ht hx y hy
      exact (ihb' _ _ _ (Fits.cons' henv hΓ₀ hf.left hA' ihA.symm ht ((realAtL_iff x).1 hx))).2.2 y hy
  | forallEDF _ _ hAA' hb hb' ihA ihb ihb' =>
    exact sound_pi henv hΓ₀ (hAA'.dk hv.le) (hb.dk hv.le) (hb'.dk hv.le) ihA ihb ihb'
  | defeqDF _ hAB _ ihAB ih =>
    intro σ₁ σ₂ ρ hf
    have mv : ∀ τ, Obs K O _ σ₁ ρ τ → Obs K O _ σ₁ ρ τ := fun τ h => ((ihAB σ₁ σ₁ ρ hf.left).1 τ).1 h
    have eT := subst_defeq henv hΓ₀ hf.left (hAB.dk hv.le)
    exact ⟨(ih σ₁ σ₂ ρ hf).1,
      fun τ h => RealAt.retype τ (.inr (.one eT)) (RealAt.mono mv τ ((ih σ₁ σ₂ ρ hf).2.1 τ h)),
      fun τ h => RealAt.retype τ (.inr (.one eT)) (RealAt.mono mv τ ((ih σ₁ σ₂ ρ hf).2.2 τ h))⟩
  | beta _ _ hA hB he he' _ _ ihA ihB ihe ihe' _ ihee =>
    intro σ₁ σ₂ ρ hf
    have hA := hA.dk hv.le
    have hB := hB.dk hv.le
    have he := he.dk hv.le
    have he' := he'.dk hv.le
    refine ⟨eqv_of henv hΓ₀ (fun y h => ?_) (fun y h => ?_), ?_, (ihee σ₁ σ₂ ρ hf).2.1⟩
    · -- forward
      obtain ⟨D, t, x, hfl, htm, hx⟩ := raw_app_iff.1 h
      obtain ⟨t₀, x₀, y₀, heq, ht, hx0, hy⟩ := raw_lam_iff.1 hfl
      cases heq
      have e0 := subst_defeq henv hΓ₀ hf he'
      have e1 := tm_defeq (htm.trans (.inr e0)) e0.hasType.2 .refl
      have hfit := Fits.cons' (S := (· ∈ x)) henv hΓ₀ hf hA ihA e1 ((realAtL_iff x).1 hx0)
      have h2 := ((ihe _ _ _ hfit).1 y).1 (Down.self hy)
      rw [Obs_inst]
      exact Obs_mono henv hΓ₀ (cons_le (fun b hb => ((ihe' σ₁ σ₂ ρ hf).1 b).1 (hx b hb))) h2
    · -- backward
      rw [Raw_inst] at h
      obtain ⟨F, hF, hy⟩ := Raw_cont henv hΓ₀ _ _ _ y h
      have hx : ∀ b ∈ F 0, Raw K O _ σ₂ ρ b := hF 0
      have hy1 := Obs_mono henv hΓ₀ (ρ' := ρ.cons (· ∈ F 0)) (fun i b hb => by
        cases i with
        | zero => exact Down.self hb
        | succ i => exact Down.self (hF (i+1) b hb)) hy
      have hfit := Fits.cons' (S := (· ∈ F 0)) henv hΓ₀ hf.swap hA ihA (subst_defeq henv hΓ₀ hf.swap he')
        (fun b hb => (ihe' σ₂ σ₂ ρ hf.right).2.1 b (hx b hb))
      obtain ⟨L, hL, hle⟩ := ((ihe _ _ _ hfit).1 y).1 hy1
      have eA21 := subst_defeq henv hΓ₀ hf.swap hA
      have hxr1 := (realAtL_iff (F 0)).2 fun b hb => RealAt.move (fun τ => (ihA.congr hf τ).2)
        (ihA.tyReal hf) (.inr (.one eA21)) (IsDefEq.defeqDF eA21 (subst_defeq henv hΓ₀ hf.swap he'))
        b ((ihe' σ₂ σ₂ ρ hf.right).2.1 b (hx b hb))
      exact ⟨L, fun y' hy' => raw_app_iff.2 ⟨_, _, _, raw_lam (subst_defeq henv hΓ₀ hf.left he').hasType.1
        hxr1 (hL y' hy'), .inl rfl, fun b hb => ((ihe' σ₁ σ₂ ρ hf).1 b).2 (Down.self (hx b hb))⟩, hle⟩
    · exact real_beta henv hΓ₀ hf.left hA hB he he' ihA ihB ihe ihe'
  | eta _ _ hA hB _ he _ _ ihA ihB _ ihe _ _ =>
    intro σ₁ σ₂ ρ hf
    have hA := hA.dk hv.le
    refine ⟨eqv_of henv hΓ₀ (fun τ h => ?_) (fun τ h => ?_),
      real_eta henv hΓ₀ hf.left hA (hB.dk hv.le) (he.dk hv.le) ihA ihB ihe, (ihe σ₁ σ₂ ρ hf).2.1⟩
    · obtain ⟨t, x, y, rfl, ht, hx, hy⟩ := raw_lam_iff.1 h
      obtain ⟨D, t', x', hfl, htm, hx'⟩ := raw_app_iff.1 hy
      rw [Raw_weak] at hfl
      obtain ⟨eD, _⟩ := real_lam_dom ((ihe σ₁ σ₂ ρ hf).2.1 _ hfl)
      have htm' : TmEq K D t' t := htm
      refine ((ihe σ₁ σ₂ ρ hf).1 _).1 (Down.one hfl (.lam (.cons (.head _) eD.symm (htm'.symm.conv eD)
        (fun b hb => ?_) .nil) (Ent.mem y (.head _))))
      obtain ⟨L, hL, hle⟩ := hx' b hb
      exact Ent.weaken hL hle
    · have hr := (ihe σ₂ σ₂ ρ hf.right).2.1 τ h
      obtain ⟨D, t, x, y, rfl⟩ := real_pi_lam hr
      obtain ⟨eD, t'', et, ht''⟩ := real_lam_dom hr
      have e21 := subst_defeq henv hΓ₀ hf.swap hA
      have ht := IsDefEq.defeqDF e21 (tm_typed et ht'' eD)
      unfold RealAt at hr
      have hxr := RealAtL.retype (eD.trans (.inr (.one e21))) x
        (RealAtL.mono (fun b hb => (ihA.congr hf b).2
          (let ⟨_, e, h⟩ := (obs_pi_dom hb).2; Down.of_le henv hΓ₀ e h)) x hr.1)
      obtain ⟨L, hL, hle⟩ := ((ihe σ₁ σ₂ ρ hf).1 _).2 (Down.self h)
      cases hle with
      | lam hj e4 =>
        refine Down.lam (eD.trans (.inr (.one e21))) (Q := (· ∈ _)) (fun y' hy' => ?_) ⟨_, fun _ h => h, e4⟩
        obtain ⟨D', t', x', hm, e1, e2, e3⟩ := hj.mem y' hy'
        refine raw_lam ht hxr (raw_app_iff.2 ⟨D', t', x', ?_, ?_, fun b hb => ⟨x, fun _ h => h, e3 b hb⟩⟩)
        · rw [Raw_weak]; exact hL _ hm
        · exact (e2.conv e1).symm
  | proofIrrel _ _ _ ihp ihh ihh' =>
    intro σ₁ σ₂ ρ hf
    have e1 := proof_empty hf ihp ihh
    have e2 := proof_empty hf.right ihp ihh'
    have e3 := proof_empty hf ihp ihh'
    exact ⟨fun _ => ⟨fun h => let ⟨_, h⟩ := Down.nonempty h; (e1 _ h).elim,
      fun h => let ⟨_, h⟩ := Down.nonempty h; (e2 _ h).elim⟩,
      fun τ h => (e1 τ h).elim, fun τ h => (e3 τ h).elim⟩
  | extra h1 h2 h3 _ _ _ _ _ _ _ _ _ ihl ihr =>
    intro σ₁ σ₂ ρ hf
    exact ⟨hv.defeq h1 h2 h3 σ₁ σ₂ ρ, (ihl σ₁ σ₂ ρ hf).2.1, (ihr σ₁ σ₂ ρ hf).2.1⟩

end Soundness2

/-! ## Oracles: monotonicity, closed terms, fixed points, and the steps that keep an oracle valid -/

section Oracles
variable {K} {O : Oracle}

theorem Raw_monoO {O O' : Oracle} (hO : ∀ c ls τ, O c ls τ → O' c ls τ) (M : VExpr) :
    ∀ (σ : Subst) (ρ : SEnv) (τ : Tok), Raw K O M σ ρ τ → Raw K O' M σ ρ τ := by
  induction M with
  | bvar i => intro σ ρ τ h; exact h
  | sort l => intro σ ρ τ h; exact h
  | const c ls => intro σ ρ τ h; exact hO c ls τ h
  | app f a ihf iha =>
    intro σ ρ y h
    simp only [Raw] at h ⊢
    obtain ⟨D, t, x, hf, ht, hx⟩ := h
    exact ⟨D, t, x, ihf σ ρ _ hf, ht, fun b hb => Down.mono (iha σ ρ) (hx b hb)⟩
  | lam A M ihA ihM =>
    intro σ ρ τ h
    obtain ⟨t, x, y, rfl, ht, hx, hy⟩ := raw_lam_iff.1 h
    exact raw_lam ht (RealAtL.mono (fun b hb => Down.mono (ihA σ ρ) hb) x hx) (ihM _ _ _ hy)
  | forallE A B ihA ihB =>
    intro σ ρ τ h
    simp only [Raw] at h
    rcases h with rfl | ⟨b, rfl, hb⟩ | ⟨t, x, y, rfl, ht, hx, hy⟩
    · exact raw_pi
    · exact raw_dom (Down.mono (ihA σ ρ) hb)
    · exact raw_cod ht (RealAtL.mono (fun b hb => Down.mono (ihA σ ρ) hb) x hx) (Down.mono (ihB _ _) hy)

/-- The least oracle closed under `F` (Knaster-Tarski, impredicatively). -/
def lfpO (F : Oracle → Oracle) : Oracle :=
  fun c ls τ => ∀ X : Oracle, (∀ c ls τ, F X c ls τ → X c ls τ) → X c ls τ

theorem lfpO_fix {F : Oracle → Oracle}
    (mono : ∀ O O' : Oracle, (∀ c ls τ, O c ls τ → O' c ls τ) → ∀ c ls τ, F O c ls τ → F O' c ls τ)
    (c : Name) (ls : List VLevel) (τ : Tok) : lfpO F c ls τ ↔ F (lfpO F) c ls τ := by
  have pre : ∀ c ls τ, F (lfpO F) c ls τ → lfpO F c ls τ :=
    fun c ls τ h X hX => hX c ls τ (mono _ X (fun c ls τ h' => h' X hX) c ls τ h)
  exact ⟨fun h => h (F (lfpO F)) (fun c ls τ h' => mono _ _ pre c ls τ h'), pre c ls τ⟩

theorem lift_agree {k : Nat} {σ σ' : Subst} (H : ∀ i < k, σ i = σ' i) :
    ∀ i < k + 1, σ.lift i = σ'.lift i
  | 0, _ => rfl
  | i+1, h => by show (σ i).lift = (σ' i).lift; rw [H i (by omega)]

theorem cons_agree {k : Nat} {σ σ' : Subst} (H : ∀ i < k, σ i = σ' i) (t : VExpr) :
    ∀ i < k + 1, σ.cons t i = σ'.cons t i
  | 0, _ => rfl
  | i+1, h => H i (by omega)

theorem senv_cons_agree {k : Nat} {ρ ρ' : SEnv} (H : ∀ i < k, ρ i = ρ' i) (S : Tok → Prop) :
    ∀ i < k + 1, ρ.cons S i = ρ'.cons S i
  | 0, _ => rfl
  | i+1, h => H i (by omega)

theorem subst_agree {e : VExpr} : ∀ {k : Nat} {σ σ' : Subst}, e.ClosedN k → (∀ i < k, σ i = σ' i) →
    e.subst σ = e.subst σ' := by
  induction e with
  | bvar i => intro k σ σ' h H; exact H i h
  | sort => intro _ _ _ _ _; rfl
  | const => intro _ _ _ _ _; rfl
  | app f a ihf iha => intro k σ σ' h H; simp only [VExpr.subst, ihf h.1 H, iha h.2 H]
  | lam A B ihA ihB => intro k σ σ' h H; simp only [VExpr.subst, ihA h.1 H, ihB h.2 (lift_agree H)]
  | forallE A B ihA ihB =>
    intro k σ σ' h H; simp only [VExpr.subst, ihA h.1 H, ihB h.2 (lift_agree H)]

/-- A term closed below `k` reads only the first `k` entries of `σ` and `ρ`. -/
theorem Raw_closed {M : VExpr} : ∀ {k : Nat} {σ σ' : Subst} {ρ ρ' : SEnv}, M.ClosedN k →
    (∀ i < k, σ i = σ' i) → (∀ i < k, ρ i = ρ' i) → ∀ τ, Raw K O M σ ρ τ → Raw K O M σ' ρ' τ := by
  induction M with
  | bvar i =>
    intro k σ σ' ρ ρ' h _ Hρ τ hτ
    show ρ' i τ
    rw [← Hρ i h]; exact hτ
  | sort => intro _ _ _ _ _ _ _ _ _ hτ; exact hτ
  | const => intro _ _ _ _ _ _ _ _ _ hτ; exact hτ
  | app f a ihf iha =>
    intro k σ σ' ρ ρ' h Hσ Hρ y hy
    simp only [Raw] at hy ⊢
    obtain ⟨D, t, x, hf, ht, hx⟩ := hy
    refine ⟨D, t, x, ihf h.1 Hσ Hρ _ hf, ?_, fun b hb => Down.mono (iha h.2 Hσ Hρ) (hx b hb)⟩
    rw [← subst_agree h.2 Hσ]; exact ht
  | lam A M ihA ihM =>
    intro k σ σ' ρ ρ' h Hσ Hρ τ hτ
    obtain ⟨t, x, y, rfl, ht, hx, hy⟩ := raw_lam_iff.1 hτ
    have eA := subst_agree h.1 Hσ
    rw [eA] at ht hx ⊢
    exact raw_lam ht (RealAtL.mono (fun b hb => Down.mono (ihA h.1 Hσ Hρ) hb) x hx)
      (ihM h.2 (cons_agree Hσ t) (senv_cons_agree Hρ _) y hy)
  | forallE A B ihA ihB =>
    intro k σ σ' ρ ρ' h Hσ Hρ τ hτ
    have eA := subst_agree h.1 Hσ
    simp only [Raw] at hτ
    rcases hτ with rfl | ⟨b, rfl, hb⟩ | ⟨t, x, y, rfl, ht, hx, hy⟩
    · rw [eA, subst_agree h.2 (lift_agree Hσ)]; exact raw_pi
    · rw [eA]; exact raw_dom (Down.mono (ihA h.1 Hσ Hρ) hb)
    · rw [eA] at ht hx ⊢
      rw [subst_agree (k := k + 1) h.2 (cons_agree Hσ t)]
      exact raw_cod ht (RealAtL.mono (fun b hb => Down.mono (ihA h.1 Hσ Hρ) hb) x hx)
        (Down.mono (ihB h.2 (cons_agree Hσ t) (senv_cons_agree Hρ _)) hy)

theorem closed_subst {e : VExpr} (h : e.ClosedN) (σ : Subst) : e.subst σ = e :=
  (subst_agree (σ' := .id) h (fun _ h => absurd h (Nat.not_lt_zero _))).trans subst_id

theorem Raw_closed0 {M : VExpr} (h : M.ClosedN) {σ σ' : Subst} {ρ ρ' : SEnv} {τ : Tok}
    (hτ : Raw K O M σ ρ τ) : Raw K O M σ' ρ' τ :=
  Raw_closed h (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _)) τ hτ

theorem Valid.empty : Valid K O ∅ where
  le := ⟨fun h => (nomatch h), fun h => h.elim⟩
  const := fun h => (nomatch h)
  lv := fun h => (nomatch h)
  defeq := fun h => h.elim

theorem addConst_cases {E E' : VEnv} {c n : Name} {ci ci' : VConstant} (h : E.addConst c ci = some E')
    (h' : E'.constants n = some ci') : (n = c ∧ ci' = ci) ∨ E.constants n = some ci' := by
  unfold VEnv.addConst at h; split at h <;> cases h
  simp only at h'
  split at h'
  · rename_i e; cases h'; exact .inl ⟨e.symm, rfl⟩
  · exact .inr h'

theorem addConst_defeqs {E E' : VEnv} {c : Name} {ci : VConstant} (h : E.addConst c ci = some E')
    {df : VDefEq} (h' : E'.defeqs df) : E.defeqs df := by
  unfold VEnv.addConst at h; split at h <;> cases h
  exact h'

/-- Adding a constant keeps an oracle valid once the constant's own row is realizable and level-stable. -/
theorem Valid.addConst {E E' : VEnv} {c : Name} {ci : VConstant} (hv : Valid K O E)
    (h : E.addConst c ci = some E') (hle : E' ≤ K.env)
    (hc : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF K.U) → ls.length = ci.uvars →
      ∀ σ ρ τ, O c ls τ →
      RealAt K (Obs K O (ci.type.instL ls) σ ρ) (.const c ls) ((ci.type.instL ls).subst σ) τ)
    (hl : ∀ {ls ls' : List VLevel}, (∀ l ∈ ls, l.WF K.U) → (∀ l ∈ ls', l.WF K.U) → ls.length = ci.uvars →
      List.Forall₂ (· ≈ ·) ls ls' → ∀ τ, O c ls τ → Down K (O c ls') τ) : Valid K O E' where
  le := hle
  const := by
    intro n ci' ls h' hls hlen
    rcases addConst_cases h h' with ⟨rfl, rfl⟩ | h'
    · exact hc hls hlen
    · exact hv.const h' hls hlen
  lv := by
    intro n ci' ls ls' h' hls hls' hlen heq
    rcases addConst_cases h h' with ⟨rfl, rfl⟩ | h'
    · exact hl hls hls' hlen heq
    · exact hv.lv h' hls hls' hlen heq
  defeq := fun hd => hv.defeq (addConst_defeqs h hd)

/-- Adding a defeq keeps an oracle valid once its two sides observe the same. -/
theorem Valid.addDefEq {E : VEnv} {df : VDefEq} (hv : Valid K O E) (hle : E.addDefEq df ≤ K.env)
    (hd : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF K.U) → ls.length = df.uvars → ∀ σ₁ σ₂ ρ τ,
      Obs K O (df.lhs.instL ls) σ₁ ρ τ ↔ Obs K O (df.rhs.instL ls) σ₂ ρ τ) : Valid K O (E.addDefEq df) where
  le := hle
  const := hv.const
  lv := hv.lv
  defeq := by
    intro df' ls h' hls hlen
    rcases h' with rfl | h'
    · exact hd hls hlen
    · exact hv.defeq h' hls hlen

end Oracles

section Delta
variable {K} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

omit henv hΓ₀ in
theorem fits_nil (σ₁ σ₂ : Subst) (ρ : SEnv) : Fits K O [] σ₁ σ₂ ρ :=
  ⟨.nil, .nil, fun h => nomatch h⟩

/-- A closed typing in a valid ordered sub-environment: raw observations are realizable at the type. -/
theorem real_closed {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {e T : VExpr}
    (h : E.HasType K.U [] e T) (σ : Subst) (ρ : SEnv) (τ : Tok) (hτ : Raw K O e σ ρ τ) :
    RealAt K (Obs K O T σ ρ) (e.subst σ) (T.subst σ) τ :=
  (sound henv hΓ₀ hv (IsDefEq.strong (Γ := []) hE trivial h) σ σ ρ (fits_nil σ σ ρ)).2.1 τ hτ

/-- A closed type's observations are realizable at its universe, for the type. -/
theorem tyReal_closed {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {T : VExpr} {u : VLevel}
    (h : E.HasType K.U [] T (.sort u)) (σ : Subst) (ρ : SEnv) : TyReal K (Obs K O T σ ρ) T := by
  have := tyReal_of (real_closed henv hΓ₀ hE hv h σ ρ)
  rwa [closed_subst (IsDefEq.closedN hE h trivial)] at this

/-- A closed defeq in a valid ordered sub-environment: both sides observe the same. -/
theorem obs_closed {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {e e' T : VExpr}
    (h : E.IsDefEq K.U [] e e' T) (σ₁ σ₂ : Subst) (ρ : SEnv) (τ : Tok) :
    Obs K O e σ₁ ρ τ ↔ Obs K O e' σ₂ ρ τ :=
  (sound henv hΓ₀ hv (IsDefEq.strong (Γ := []) hE trivial h) σ₁ σ₂ ρ (fits_nil σ₁ σ₂ ρ)).1 τ

/-- A delta row: if `c`'s row is `v` (typed at `T` in a valid ordered `E`), the row is realizable at
`T` and stable under level equivalence. -/
theorem delta_const {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {c : Name} {n : Nat} {v T : VExpr}
    (hT : E.IsType n [] T) (hvT : E.HasType n [] v T)
    (hrow : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF K.U) → ls.length = n →
      K.env.IsDefEq K.U K.Γ (.const c ls) (v.instL ls) (T.instL ls))
    (hfix : ∀ {ls : List VLevel}, ls.length = n → ∀ τ, O c ls τ ↔ Raw K O (v.instL ls) .id (fun _ _ => False) τ)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = n) (σ : Subst) (ρ : SEnv) (τ : Tok)
    (hτ : O c ls τ) : RealAt K (Obs K O (T.instL ls) σ ρ) (.const c ls) ((T.instL ls).subst σ) τ := by
  obtain ⟨u, hT⟩ := hT
  have hcv := (IsDefEq.closedN hE hvT trivial).instL (ls := ls)
  have hcT := (IsDefEq.closedN hE hT trivial).instL (ls := ls)
  have TQ := tyReal_of (u := u.inst ls) (real_closed henv hΓ₀ hE hv (hT.instL hls) σ ρ)
  refine RealAt.conv τ TQ ?_ (real_closed henv hΓ₀ hE hv (hvT.instL hls) σ ρ τ
    (Raw_closed0 hcv ((hfix hlen τ).1 hτ)))
  rw [closed_subst hcv, closed_subst hcT]
  exact (hrow hls hlen).symm

theorem delta_lv {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {c : Name} {n : Nat} {v T : VExpr}
    (hvT : E.HasType n [] v T)
    (hfix : ∀ {ls : List VLevel}, ls.length = n → ∀ τ, O c ls τ ↔ Raw K O (v.instL ls) .id (fun _ _ => False) τ)
    {ls ls' : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hls' : ∀ l ∈ ls', l.WF K.U) (hlen : ls.length = n)
    (heq : List.Forall₂ (· ≈ ·) ls ls') (τ : Tok) (hτ : O c ls τ) : Down K (O c ls') τ := by
  have e := IsDefEq.instL_r (Γ := []) hE trivial hls hls' heq hvT
  have h := (obs_closed henv hΓ₀ hE hv e .id .id (fun _ _ => False) τ).1 (Down.self ((hfix hlen τ).1 hτ))
  have hlen' : ls'.length = n := (forall₂_length heq) ▸ hlen
  exact Down.mono (fun τ' h' => (hfix hlen' τ').2 h') h

/-- The delta equation `c ≡ w` holds in the model when `c`'s row is `v` and `v ≡ w` in a valid `E`. -/
theorem delta_defeq {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {c : Name} {n : Nat} {v w T : VExpr}
    (hvw : E.IsDefEq n [] v w T)
    (hfix : ∀ {ls : List VLevel}, ls.length = n → ∀ τ, O c ls τ ↔ Raw K O (v.instL ls) .id (fun _ _ => False) τ)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = n) (σ₁ σ₂ : Subst) (ρ : SEnv)
    (τ : Tok) :
    Obs K O ((VExpr.const c (VLevel.params n)).instL ls) σ₁ ρ τ ↔ Obs K O (w.instL ls) σ₂ ρ τ := by
  have e1 : (VExpr.const c (VLevel.params n)).instL ls = .const c ls := by
    show VExpr.const c ((VLevel.params n).map (VLevel.inst ls)) = _
    rw [VLevel.inst_map_id hlen]
  rw [e1]
  have hcl := (IsDefEq.closedN hE hvw trivial).instL (ls := ls)
  refine Iff.trans ?_ (obs_closed henv hΓ₀ hE hv (IsDefEq.instL hls hvw) .id σ₂ ρ τ)
  constructor
  · rintro ⟨L, h', le⟩
    exact ⟨L, fun b hb => Raw_closed0 hcl ((hfix hlen b).1 (h' b hb)), le⟩
  · rintro ⟨L, h', le⟩
    exact ⟨L, fun b hb => (hfix hlen b).2 (Raw_closed0 hcl (h' b hb)), le⟩

end Delta

/-! ## Delta environments: opaque constants and definitions, with the oracle as a least fixed point -/

/-- `df` unfolds `c` at its own universe parameters. -/
def DeltaRow (df : VDefEq) (c : Name) : Prop := df.lhs = .const c (VLevel.params df.uvars)

/-- One round of the delta oracle: a constant observes the right sides of its delta rows in `K.env`. -/
def deltaStep (K : Base) (O : Oracle) : Oracle := fun c ls τ =>
  ∃ df, K.env.defeqs df ∧ DeltaRow df c ∧ ls.length = df.uvars ∧
    Raw K O (df.rhs.instL ls) .id (fun _ _ => False) τ

def deltaO (K : Base) : Oracle := lfpO (deltaStep K)

theorem deltaO_fix (K : Base) (c : Name) (ls : List VLevel) (τ : Tok) :
    deltaO K c ls τ ↔ deltaStep K (deltaO K) c ls τ :=
  lfpO_fix (fun _ _ hO _ _ _ ⟨df, h1, h2, h3, h4⟩ => ⟨df, h1, h2, h3, Raw_monoO hO _ _ _ _ h4⟩) c ls τ

/-- Prefixes of `F` built by opaque constants and definitions, each step stating which delta rows `F`
has for its constant: none for an opaque constant, only its own for a definition. -/
inductive DeltaTrace (F : VEnv) : VEnv → Prop where
  | empty : DeltaTrace F ∅
  | opaq {E E' : VEnv} {c : Name} {ci : VConstant} : DeltaTrace F E → ci.WF E →
    E.addConst c ci = some E' → (∀ df, F.defeqs df → ¬DeltaRow df c) → DeltaTrace F E'
  | defn {E E' : VEnv} {c : Name} {n : Nat} {v T : VExpr} : DeltaTrace F E → E.IsType n [] T →
    E.HasType n [] v T → E.addConst c ⟨n, T⟩ = some E' →
    (∀ df, F.defeqs df → DeltaRow df c → df = ⟨n, .const c (VLevel.params n), v, T⟩) →
    DeltaTrace F (E'.addDefEq ⟨n, .const c (VLevel.params n), v, T⟩)

theorem DeltaTrace.ordered {F E : VEnv} (h : DeltaTrace F E) : E.Ordered := by
  induction h with
  | empty => exact .empty
  | opaq _ hci hadd _ ih => exact .const ih hci hadd
  | defn _ hT hv hadd _ ih =>
    have hle := addConst_le hadd
    have hT' : VConstant.WF _ ⟨_, _⟩ := let ⟨u, h⟩ := hT; ⟨u, h.mono hle⟩
    exact .defeq (.const ih (ci := ⟨_, _⟩) hT hadd) ⟨HasType.const0 (addConst_self hadd) hT', hv.mono hle⟩

theorem DeltaTrace.valid {K : Base} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
    {E : VEnv} (h : DeltaTrace K.env E) (hle : E ≤ K.env) : Valid K (deltaO K) E := by
  induction h with
  | empty => exact Valid.empty
  | opaq _ _ hadd hno ih =>
    have hv := ih ((addConst_le hadd).trans hle)
    refine hv.addConst hadd hle (fun _ _ _ _ τ hτ => ?_) (fun _ _ _ _ τ hτ => ?_)
    · obtain ⟨df, h1, h2, _⟩ := (deltaO_fix K _ _ τ).1 hτ; exact (hno df h1 h2).elim
    · obtain ⟨df, h1, h2, _⟩ := (deltaO_fix K _ _ τ).1 hτ; exact (hno df h1 h2).elim
  | @defn E E' c n v T htr hT hvT hadd huniq ih =>
    have hE := htr.ordered
    have hle' : E' ≤ K.env := addDefEq_le.trans hle
    have hv := ih ((addConst_le hadd).trans hle')
    have hrow : K.env.defeqs ⟨n, .const c (VLevel.params n), v, T⟩ := hle.2 addDefEq_self
    have hfix : ∀ {ls : List VLevel}, ls.length = n → ∀ τ,
        deltaO K c ls τ ↔ Raw K (deltaO K) (v.instL ls) .id (fun _ _ => False) τ := by
      intro ls hlen τ
      refine (deltaO_fix K c ls τ).trans ⟨?_, fun h => ⟨_, hrow, rfl, hlen, h⟩⟩
      rintro ⟨df, h1, h2, _, h4⟩
      obtain rfl := huniq df h1 h2
      exact h4
    have hrowK : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF K.U) → ls.length = n →
        K.env.IsDefEq K.U K.Γ (.const c ls) (v.instL ls) (T.instL ls) := by
      intro ls hls hlen
      have := IsDefEq.extra (Γ := K.Γ) hrow hls hlen
      have e1 : (VExpr.const c (VLevel.params n)).instL ls = .const c ls := by
        show VExpr.const c ((VLevel.params n).map (VLevel.inst ls)) = _
        rw [VLevel.inst_map_id hlen]
      simpa only [e1] using this
    have hv' : Valid K (deltaO K) E' :=
      hv.addConst hadd hle' (fun hls hlen σ ρ τ hτ =>
        delta_const henv hΓ₀ hE hv hT hvT hrowK hfix hls hlen σ ρ τ hτ)
        (fun hls hls' hlen heq τ hτ => delta_lv henv hΓ₀ hE hv hvT hfix hls hls' hlen heq τ hτ)
    exact hv'.addDefEq hle (fun hls hlen σ₁ σ₂ ρ τ => delta_defeq henv hΓ₀ hE hv hvT hfix hls hlen σ₁ σ₂ ρ τ)

end Glued

open Glued in
/-- Chain inversion for every ordered environment that has, for each universe count and well-formed base
context, an oracle whose rows are valid for the whole environment. -/
theorem injChain_of_valid {env : VEnv} (eta : Name → Prop) (henv : env.Ordered)
    (hO : ∀ {U : Nat} {Γ : List VExpr}, OnCtx Γ (env.IsType U) → ∃ O, Valid ⟨env, U, Γ, eta⟩ O env) :
    env.InjChain := by
  have key : ∀ {U : Nat} {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U)) {X Y : VExpr},
      TyChain env U Γ X Y → ∃ O : Oracle, ∀ τ, Obs ⟨env, U, Γ, eta⟩ O X .id (fun _ _ => False) τ ↔
        Obs ⟨env, U, Γ, eta⟩ O Y .id (fun _ _ => False) τ := by
    intro U Γ hΓ X Y h
    obtain ⟨O, hv⟩ := hO hΓ
    refine ⟨O, ?_⟩
    have fits : Fits ⟨env, U, Γ, eta⟩ O Γ .id .id (fun _ _ => False) :=
      ⟨Ctx.SubstEq.id henv hΓ, Ctx.SubstEq.id henv hΓ, fun _ _ hb => hb.elim⟩
    induction h with
    | one h =>
      exact (sound (K := ⟨env, U, Γ, eta⟩) henv hΓ hv (h.strong henv hΓ) _ _ _ fits).1
    | trans _ _ ih1 ih2 => exact fun τ => (ih1 τ).trans (ih2 τ)
  refine ⟨fun hΓ h => ?_, fun hΓ h => ?_, @fun U Γ A A' B B' hΓ h => ?_⟩
  · obtain ⟨O, k⟩ := key hΓ h
    obtain ⟨_, hl, e⟩ := obs_sort.1 ((k _).1 (Down.self rfl))
    cases hl; exact e
  · obtain ⟨O, k⟩ := key hΓ h
    exact obs_pi_sort ((k _).1 (Down.self rfl))
  · obtain ⟨O, k⟩ := key hΓ h
    have := obs_pi_pi ((k _).1 (Down.self raw_pi))
    simp only [VExpr.subst_id, VExpr.id_lift] at this
    obtain ⟨_, hT⟩ := h.isType_l (K := ⟨env, U, Γ, eta⟩)
    obtain ⟨hAt, hBt⟩ := HasType.forallE_inv henv hT
    exact ⟨this.1.chain (K := ⟨env, U, Γ, eta⟩) hAt, this.2.chain (K := ⟨env, U, Γ, eta⟩) hBt⟩

open Glued in
/-- Chain inversion for every environment with no declared defeqs: the empty oracle is valid. -/
theorem injChain_of_noExtra {env : VEnv} (henv : env.Ordered) (hdf : ∀ df, ¬env.defeqs df) :
    env.InjChain :=
  injChain_of_valid (fun _ => False) henv fun _ => ⟨fun _ _ _ => False,
    ⟨.rfl, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim, fun h => absurd h (hdf _)⟩⟩


open Glued in
/-- Chain inversion for an environment built by opaque constants and definitions. -/
theorem injChain_of_deltaTrace {env : VEnv} (h : Glued.DeltaTrace env env) : env.InjChain :=
  injChain_of_valid (fun _ => False) h.ordered fun hΓ => ⟨_, h.valid h.ordered hΓ .rfl⟩

namespace DeltaExample
open Glued VExpr

/-- Non-vacuity control for `injChain_of_deltaTrace`: an opaque `A : Sort 1` and `B := A`, whose
environment carries the delta row `B ≡ A`. -/
def ty1 : VExpr := .sort (.succ .zero)
def E1 : VEnv where
  constants n := if `A = n then some ⟨0, ty1⟩ else none
  defeqs _ := False
def E2 : VEnv where
  constants n := if `B = n then some ⟨0, ty1⟩ else E1.constants n
  defeqs _ := False
def row : VDefEq := ⟨0, .const `B (VLevel.params 0), .const `A [], ty1⟩
def F : VEnv := E2.addDefEq row

theorem ty1_type (E : VEnv) : E.IsType 0 [] ty1 :=
  ⟨_, .sortDF (l := .succ .zero) trivial trivial (VLevel.equiv_def'.2 rfl)⟩

theorem traceF : DeltaTrace F F := by
  have h1 : (∅ : VEnv).addConst `A ⟨0, ty1⟩ = some E1 := rfl
  have h2 : E1.addConst `B ⟨0, ty1⟩ = some E2 := rfl
  have hA : E1.HasType 0 [] (.const `A []) ty1 :=
    .constDF (ci := ⟨0, ty1⟩) rfl (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil
  refine .defn (.opaq (ci := ⟨0, ty1⟩) .empty (ty1_type _) h1 ?_) (ty1_type _) hA h2 ?_
  · rintro df (rfl | h) e
    · injection e with e; exact absurd e (by decide)
    · exact h.elim
  · rintro df (rfl | h) _
    · rfl
    · exact h.elim

example : F.InjChain := injChain_of_deltaTrace traceF
example : ∃ df, F.defeqs df ∧ DeltaRow df `B := ⟨row, .inl rfl, rfl⟩

end DeltaExample

end VEnv
end Lean4Lean
