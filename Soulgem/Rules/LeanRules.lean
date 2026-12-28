module

import all Init.Prelude

/-! Typing rules of Lean 4.38 and, with the switch `older`, of Lean 4.26 to 4.37, after the
published documentation and, where that is silent, after tests with Lean or by our own choice. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules

open Lean (Name)

inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (i : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Level

def eval (v : Nat → Nat) : Level → Nat
  | zero => 0
  | succ l => l.eval v + 1
  | max a b => Nat.max (a.eval v) (b.eval v)
  | imax a b => if b.eval v = 0 then 0 else Nat.max (a.eval v) (b.eval v)
  | param i => v i

def inst (ls : List Level) : Level → Level
  | zero => zero
  | succ l => succ (l.inst ls)
  | max a b => max (a.inst ls) (b.inst ls)
  | imax a b => imax (a.inst ls) (b.inst ls)
  | param i => ls[i]?.getD (param i)

def Scoped (univs : Nat) : Level → Prop
  | zero => True
  | succ l => l.Scoped univs
  | max a b | imax a b => a.Scoped univs ∧ b.Scoped univs
  | param i => i < univs

def LE (a b : Level) : Prop := ∀ v, a.eval v ≤ b.eval v
def AlwaysProp (l : Level) : Prop := ∀ v, l.eval v = 0
def NeverProp (l : Level) : Prop := ∀ v, l.eval v ≠ 0

def params (univs : Nat) : List Level := (List.range univs).map param

end Level

def LevelsEquiv (ls ls' : List Level) : Prop := ∀ v, ls.map (·.eval v) = ls'.map (·.eval v)

inductive Literal where
  | nat (n : Nat)
  | str (s : String)
  | bytes (bs : List UInt8)
  deriving DecidableEq, Repr, Inhabited

inductive Term where
  | var (i : Nat)
  | sort (l : Level)
  | const (c : Name) (ls : List Level)
  | app (f a : Term)
  | lam (A b : Term)
  | pi (A B : Term)
  | letE (A e b : Term)
  | proj (T : Name) (i : Nat) (s : Term)
  | lit (l : Literal)
  deriving DecidableEq, Repr, Inhabited

/-- Entry 0 is the innermost variable; entry `i` lives in the context of the entries after it. -/
abbrev Ctx := List Term

/-- Entry 0 is the outermost binder; entry `i` lives in the context of the entries before it. -/
abbrev Tele := List Term

namespace Term

/-- Inserts `m` variables below the `k` innermost ones. -/
def shift (m : Nat) (k : Nat) : Term → Term
  | var i => if i < k then var i else var (i + m)
  | sort l => sort l
  | const c ls => const c ls
  | app f a => app (f.shift m k) (a.shift m k)
  | lam A b => lam (A.shift m k) (b.shift m (k + 1))
  | pi A B => pi (A.shift m k) (B.shift m (k + 1))
  | letE A e b => letE (A.shift m k) (e.shift m k) (b.shift m (k + 1))
  | proj T i s => proj T i (s.shift m k)
  | lit l => lit l

def up (σ : Nat → Term) : Nat → Term
  | 0 => var 0
  | i + 1 => (σ i).shift 1 0

def subst (σ : Nat → Term) : Term → Term
  | var i => σ i
  | sort l => sort l
  | const c ls => const c ls
  | app f a => app (f.subst σ) (a.subst σ)
  | lam A b => lam (A.subst σ) (b.subst (up σ))
  | pi A B => pi (A.subst σ) (B.subst (up σ))
  | letE A e b => letE (A.subst σ) (e.subst σ) (b.subst (up σ))
  | proj T i s => proj T i (s.subst σ)
  | lit l => lit l

/-- `as` replaces the innermost `as.length` variables, its last element the innermost one. -/
def instMany (b : Term) (as : List Term) : Term :=
  b.subst fun i => as.reverse[i]?.getD (var (i - as.length))

def inst (b a : Term) : Term := b.instMany [a]

def instL (ls : List Level) : Term → Term
  | var i => var i
  | sort l => sort (l.inst ls)
  | const c us => const c (us.map (·.inst ls))
  | app f a => app (f.instL ls) (a.instL ls)
  | lam A b => lam (A.instL ls) (b.instL ls)
  | pi A B => pi (A.instL ls) (B.instL ls)
  | letE A e b => letE (A.instL ls) (e.instL ls) (b.instL ls)
  | proj T i s => proj T i (s.instL ls)
  | lit l => lit l

def Mentions (Ts : List Name) : Term → Prop
  | var _ | sort _ | lit _ => False
  | const c _ => c ∈ Ts
  | app a b | lam a b | pi a b => a.Mentions Ts ∨ b.Mentions Ts
  | letE A e b => A.Mentions Ts ∨ e.Mentions Ts ∨ b.Mentions Ts
  | proj T _ s => T ∈ Ts ∨ s.Mentions Ts

def hasVar (i : Nat) : Term → Bool
  | var j => i == j
  | sort _ | const .. | lit _ => false
  | app a b => a.hasVar i || b.hasVar i
  | lam a b | pi a b => a.hasVar i || b.hasVar (i + 1)
  | letE a e b => a.hasVar i || e.hasVar i || b.hasVar (i + 1)
  | proj _ _ s => s.hasVar i

/-- `t`, whose context is parameters and then `p` further variables, at the levels `ls` and the parameters
`Ds`. -/
def instAt (ls : List Level) (Ds : List Term) (p : Nat) (t : Term) : Term :=
  (t.instL ls).subst fun i => if i < p then var i else
    (Ds.reverse[i - p]?.map (·.shift p 0)).getD (var (i - Ds.length))

def spine : Term → Term × List Term
  | app f a => (f.spine.1, f.spine.2 ++ [a])
  | t => (t, [])

/-- Whether one of the `n` variables from `p` on occurs in `t`. -/
def hasVars (n p : Nat) (t : Term) : Bool := (List.range n).any fun i => t.hasVar (p + i)

/-- Whether `t` leaves no nested occurrence unreplaced. The `n` families are the variables from `p`
on, and the first `r` of these stand for nested occurrences. An occurrence applies a type in
`containers`, listed with its number of parameters, to parameters of which one contains a family.
The indices of an occurrence stay as written. -/
def replaced (containers : List (Name × Nat)) (n r p : Nat) : Term → Bool
  | var _ | sort _ | const .. | lit _ => true
  | app f a =>
    let (h, as) := (app f a).spine
    let isNested := match h with
      | const g _ => containers.contains (g, as.length) && as.any (·.hasVars n p)
      | _ => false
    let isIndex := match h with
      | var i => decide (p ≤ i ∧ i < p + r)
      | _ => false
    !isNested && f.replaced containers n r p &&
      bif isIndex then !a.hasVars r p else a.replaced containers n r p
  | lam a b | pi a b => a.replaced containers n r p && b.replaced containers n r (p + 1)
  | letE a e b => a.replaced containers n r p && e.replaced containers n r p &&
      b.replaced containers n r (p + 1)
  | proj _ _ s => s.replaced containers n r p

/-- Equality of terms, the levels being compared by their values. -/
def EqUpToLevels : Term → Term → Prop
  | var i, var j => i = j
  | sort l, sort l' => LevelsEquiv [l] [l']
  | const c ls, const c' ls' => c = c' ∧ LevelsEquiv ls ls'
  | app a b, app a' b' | lam a b, lam a' b' | pi a b, pi a' b' =>
    a.EqUpToLevels a' ∧ b.EqUpToLevels b'
  | letE a e b, letE a' e' b' => a.EqUpToLevels a' ∧ e.EqUpToLevels e' ∧ b.EqUpToLevels b'
  | proj T i s, proj T' i' s' => T = T' ∧ i = i' ∧ s.EqUpToLevels s'
  | lit l, lit l' => l = l'
  | _, _ => False

def apps (f : Term) (as : List Term) : Term := as.foldl app f
def pis (Δ : Tele) (B : Term) : Term := Δ.foldr pi B
def lams (Δ : Tele) (b : Term) : Term := Δ.foldr lam b

end Term

open Term

def Tele.shift (Δ : Tele) (m k : Nat) : Tele := Δ.mapIdx fun i A => A.shift m (k + i)

/-- The `n` variables that lie above the `m` innermost ones, outermost first. -/
def vars (n m : Nat) : List Term := (List.range n).reverse.map fun i => var (i + m)

namespace Literal

def list (α : Term) (xs : List Term) : Term :=
  xs.foldr (fun x t => apps (const `List.cons [.zero]) [α, x, t]) (app (const `List.nil [.zero]) α)

def expand : Literal → Term
  | nat 0 => const `Nat.zero []
  | nat (n + 1) => app (const `Nat.succ []) (lit (nat n))
  | str s => app (const `String.ofList []) <| list (const `Char []) <|
      s.toList.map fun c => app (const `Char.ofNat []) (lit (nat c.toNat))
  | bytes bs => app (const `ByteArray.mk []) <| apps (const `Array.mk [.zero])
      [const `UInt8 [], list (const `UInt8 []) <|
        bs.map fun b => app (const `UInt8.ofNat []) (lit (nat b.toNat))]

end Literal

def Literal.NatMentions (Ts : List Name) : Nat → Prop
  | 0 => `Nat.zero ∈ Ts
  | n + 1 => `Nat.succ ∈ Ts ∨ NatMentions Ts n

/-- Whether a constant of the literal's constructor form is in `Ts`. -/
def Literal.Mentions (Ts : List Name) : Literal → Prop
  | nat n => NatMentions Ts n
  | str s => (str s).expand.Mentions Ts ∨ ∃ c ∈ s.toList, NatMentions Ts c.toNat
  | bytes bs => (bytes bs).expand.Mentions Ts ∨ ∃ b ∈ bs, NatMentions Ts b.toNat

def Term.LitMentions (Ts : List Name) : Term → Prop
  | var _ | sort _ | const .. => False
  | app a b | lam a b | pi a b => a.LitMentions Ts ∨ b.LitMentions Ts
  | letE A e b => A.LitMentions Ts ∨ e.LitMentions Ts ∨ b.LitMentions Ts
  | proj _ _ s => s.LitMentions Ts
  | lit l => l.Mentions Ts

/-- `type` lives in the context of the parameters, one variable per family and the earlier fields.
A recursive field has `recur = some (γ, j, is)`: its type is convertible to `∀ γ, Fⱼ is`, with `Fⱼ`
the `j`-th family variable. The family variables are not in scope in `γ`, `is`, `Ctor.indices`. -/
structure Field where
  type : Term
  level : Level
  recur : Option (Tele × Nat × List Term) := none
  deriving DecidableEq, Repr, Inhabited

structure Ctor where
  name : Name
  fields : List Field
  indices : List Term
  deriving DecidableEq, Repr, Inhabited

/-- `outer = none`: a type declared by the block. `outer = some (ls, Ds)`: the nested occurrence
`name.{ls} Ds` of an earlier inductive type, with its constructors at these parameters. -/
structure Family where
  name : Name
  indices : Tele
  ctors : List Ctor
  outer : Option (List Level × List Term) := none
  hasProj : Bool := false
  hasEta : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure Block where
  univs : Nat
  params : Tele
  level : Level
  own : List Family
  nested : List Family := []
  largeElim : Bool
  deriving DecidableEq, Repr, Inhabited

structure Const where
  name : Name
  univs : Nat
  type : Term
  deriving DecidableEq, Repr

/-- A pair of closed terms that the environment makes definitionally equal. -/
structure Eqn where
  univs : Nat
  lhs : Term
  rhs : Term
  deriving DecidableEq, Repr

/-- `type` is closed and takes the parameters and the projected value. -/
structure Projection where
  typeName : Name
  index : Nat
  univs : Nat
  type : Term
  deriving DecidableEq, Repr

/-- A projection to a proof. `type` is as in `Projection`, and `family` is the type of `type`. The levels
in `proofs` have to be 0 where the projection is used. -/
structure ProofProjection where
  typeName : Name
  index : Nat
  univs : Nat
  type : Term
  family : Term
  proofs : List Level
  deriving DecidableEq, Repr

def Family.at (f : Family) (B : Block) (c : Name) : Term :=
  match f.outer with
  | none => apps (const c (Level.params B.univs)) (vars B.params.length 0)
  | some (ls, Ds) => apps (const c ls) Ds

def Ctor.recs (c : Ctor) : List (Nat × Tele × Nat × List Term) :=
  c.fields.zipIdx.filterMap fun (a, p) => a.recur.map (p, ·)

namespace Block

variable (B : Block)

def fams : List Family := B.own ++ B.nested
def names : List Name := B.own.map (·.name)

/-- The declared types at the block's own universe levels and parameters. -/
def ownTypes : List Term := B.own.map fun f => f.at B f.name

def famType (f : Family) : Term := pis f.indices (sort B.level)

/-- Replaces the family variables, below `p` fields, by the families. -/
def close (p : Nat) (A : Term) : Term :=
  let n := B.fams.length
  A.subst fun v => if v < p then var v else
    match B.fams[n - 1 - (v - p)]? with
    | some f => if v < p + n then (f.at B f.name).shift p 0 else var (v - n)
    | none => var (v - n)

def types (c : Ctor) : Tele := c.fields.mapIdx fun p a => B.close p a.type

def ctorType (f : Family) (c : Ctor) : Term :=
  pis (B.types c) (apps ((f.at B f.name).shift c.fields.length 0) c.indices)

def typeConsts : List Const := B.own.map fun f => ⟨f.name, B.univs, pis B.params (B.famType f)⟩

def ctorConsts : List Const :=
  B.own.flatMap fun f => f.ctors.map fun c => ⟨c.name, B.univs, pis B.params (B.ctorType f c)⟩

/-! The recursors. Context order: parameters, motives, minor premises, then fields or indices.
The motive's universe is the last level parameter until `motiveFirst` renumbers it. -/

def allCtors : List (Nat × Family × Ctor) :=
  B.fams.zipIdx.flatMap fun (f, j) => f.ctors.map fun c => (j, f, c)

def recUnivs : Nat := if B.largeElim then B.univs + 1 else B.univs
def motiveLevel : Level := if B.largeElim then .param B.univs else .zero
def recLevels : List Level :=
  if B.largeElim then .param B.univs :: Level.params B.univs else Level.params B.univs
def motiveFirst (t : Term) : Term :=
  if B.largeElim then t.instL ((List.range B.univs).map (.param <| · + 1) ++ [.param 0]) else t

def recName (j : Nat) : Name :=
  match B.own[j]? with
  | some f => .str f.name "rec"
  | none => .str (B.names.headD .anonymous) s!"rec_{j - B.own.length + 1}"

def motives : Tele :=
  B.fams.mapIdx fun j f =>
    let ni := f.indices.length
    let major := apps ((f.at B f.name).shift (j + ni) 0) (vars ni 0)
    pis (Tele.shift f.indices j 0 ++ [major]) (sort B.motiveLevel)

/-- Moves a term under `e` local binders after `p` of the `K` fields: `X` variables go below the
fields, and `s` variables go above them. -/
def move (X K p s e : Nat) (t : Term) : Term := (t.shift X (p + e)).shift (K - p + s) e

/-- The minor premise of constructor `c` of family `j`, preceded by `q` other minor premises. -/
def minor (q j : Nat) (f : Family) (c : Ctor) : Term :=
  let n := B.fams.length
  let K := c.fields.length
  let R := c.recs.length
  let X := n + q
  let ihs := c.recs.mapIdx fun s (p, γ, j', is) =>
    let g := γ.length
    let mv (e : Nat) := move X K p s e
    pis (γ.mapIdx mv) <| apps (var (g + s + K + q + (n - 1 - j')))
      (is.map (mv g) ++ [apps (var (g + s + (K - 1 - p))) (vars g 0)])
  pis (Tele.shift (B.types c) X 0 ++ ihs) <| apps (var (R + K + q + (n - 1 - j)))
    (c.indices.map (move X K K R 0) ++ [apps ((f.at B c.name).shift (X + K + R) 0) (vars K R)])

def minors : Tele := B.allCtors.mapIdx fun q (j, f, c) => B.minor q j f c

def recPrefix : Tele := B.params ++ B.motives ++ B.minors

def recConsts : List Const :=
  let X := B.fams.length + B.minors.length
  B.fams.mapIdx fun j f =>
    let ni := f.indices.length
    let major := apps ((f.at B f.name).shift (X + ni) 0) (vars ni 0)
    ⟨B.recName j, B.recUnivs, B.motiveFirst <|
      pis (B.recPrefix ++ Tele.shift f.indices X 0 ++ [major]) <|
        apps (var (1 + ni + B.minors.length + (B.fams.length - 1 - j))) (vars (ni + 1) 0)⟩

/-- `rec P C m is (c b) ≡ m_c b v`, with one `v` for each recursive field. -/
def iotaEqns : List Eqn :=
  let M := B.minors.length
  let X := B.fams.length + M
  let recApp (j e : Nat) (as : List Term) : Term :=
    apps (const (B.recName j) B.recLevels) (vars (B.params.length + X) e ++ as)
  B.allCtors.mapIdx fun q (j, f, c) =>
    let K := c.fields.length
    let Θ := B.recPrefix ++ Tele.shift (B.types c) X 0
    let ihs := c.recs.map fun (p, γ, j', is) =>
      let g := γ.length
      let mv (e : Nat) := move X K p 0 e
      lams (γ.mapIdx mv) <| recApp j' (g + K)
        (is.map (mv g) ++ [apps (var (g + (K - 1 - p))) (vars g 0)])
    { univs := B.recUnivs
      lhs := B.motiveFirst <| lams Θ <| recApp j K <|
        c.indices.map (·.shift X K) ++ [apps ((f.at B c.name).shift (X + K) 0) (vars K 0)]
      rhs := B.motiveFirst <| lams Θ <| apps (var (K + (M - 1 - q))) (vars K 0 ++ ihs) }

def projections : List Projection :=
  B.own.flatMap fun f => if !f.hasProj then [] else
    f.ctors.flatMap fun c => (B.types c).mapIdx fun i A =>
      let σ v := if v < i then proj f.name (i - 1 - v) (var 0) else var (v - i + 1)
      ⟨f.name, i, B.univs, lams (B.params ++ [f.at B f.name]) (A.subst σ)⟩

/-- The levels of field `i` and of the fields before it that a later field mentions. -/
def proofLevels (c : Ctor) (i : Nat) : List Level :=
  c.fields.zipIdx.filterMap fun (a, p) =>
    if p = i ∨ p < i ∧ (c.fields.zipIdx.any fun (b, q) => p < q && b.type.hasVar (q - 1 - p)) then
      some a.level else none

/-- For each type with one constructor and no indices that has no projections otherwise. -/
def proofProjections : List ProofProjection :=
  B.own.flatMap fun f => if f.hasProj || f.indices != [] || f.ctors.length != 1 then [] else
    f.ctors.flatMap fun c => (B.types c).mapIdx fun i A =>
      let Θ := B.params ++ [f.at B f.name]
      let σ v := if v < i then proj f.name (i - 1 - v) (var 0) else var (v - i + 1)
      ⟨f.name, i, B.univs, lams Θ (A.subst σ), pis Θ (sort .zero), proofLevels c i⟩

def projEqns : List Eqn :=
  B.own.flatMap fun f => if !f.hasProj then [] else
    f.ctors.flatMap fun c =>
      let K := c.fields.length
      let mk := apps ((f.at B c.name).shift K 0) (vars K 0)
      (List.range K).map fun i =>
        ⟨B.univs, lams (B.params ++ B.types c) (proj f.name i mk),
          lams (B.params ++ B.types c) (var (K - 1 - i))⟩

def etaEqns : List Eqn :=
  B.own.flatMap fun f => if !f.hasEta then [] else
    f.ctors.map fun c =>
      let Θ := B.params ++ [f.at B f.name]
      let fs := (List.range c.fields.length).map fun i => proj f.name i (var 0)
      ⟨B.univs, lams Θ (var 0), lams Θ (apps ((f.at B c.name).shift 1 0) fs)⟩

def HasField (P : Field → Prop) : Prop :=
  ∃ f ∈ B.fams, ∃ c ∈ f.ctors, ∃ a ∈ c.fields, P a

def Impredicative : Prop := B.level.AlwaysProp ∧ B.HasField fun a => ¬ a.level.AlwaysProp
def Recursive : Prop :=
  ∃ f ∈ B.fams, ∃ c ∈ f.ctors, ∃ A ∈ B.types c, A.Mentions B.names

def CanProj (f : Family) : Prop := f.ctors.length = 1 ∧ f.indices = [] ∧ ¬ B.Impredicative
def CanEta (f : Family) : Prop := f.hasProj ∧ B.own.length = 1 ∧ ¬ B.Recursive
def KLike (f : Family) : Prop := B.level.AlwaysProp ∧ ∃ c, f.ctors = [c] ∧ c.fields = []

def CanLargeElim : Prop :=
  B.level.NeverProp ∨ ∃ f, B.own = [f] ∧ (f.ctors = [] ∨ f.hasEta ∨ B.KLike f)

/-- At most one constructor, and each field is a proof or stands as an index of the result. -/
def DataInIndices (f : Family) : Prop :=
  f.ctors.length ≤ 1 ∧ ∀ c ∈ f.ctors, ∀ p a, c.fields[p]? = some a →
    a.level.AlwaysProp ∨ var (c.fields.length - 1 - p) ∈ c.indices

/-- What Lean 4.26 to 4.37 allow besides `CanEta`: structures declared together. -/
def OlderEta (f : Family) : Prop := f.hasProj ∧ ¬ B.Recursive

/-- What Lean 4.26 to 4.37 allow besides `CanLargeElim`, for `Acc` for example. -/
def OlderLargeElim : Prop := ∃ f, B.own = [f] ∧ B.nested = [] ∧ DataInIndices f

end Block

inductive Decl where
  | axiom (name : Name) (univs : Nat) (type : Term)
  | def (name : Name) (univs : Nat) (type value : Term)
  | opaque (name : Name) (univs : Nat) (type value : Term)
  | theorem (name : Name) (univs : Nat) (type value : Term)
  | quot (older : Bool)
  | induct (B : Block)
  | proofProjs (B : Block)
  deriving DecidableEq, Repr

abbrev Env := List Decl

/-- `inductive Eq {α : Sort u} (a : α) : α → Prop | refl : Eq a a` -/
def eqBlock : Block where
  univs := 1
  params := [sort (.param 0), var 0]
  level := .zero
  own := [{ name := `Eq, indices := [var 1], ctors := [⟨`Eq.refl, [], [var 0]⟩] }]
  largeElim := true

namespace Quot

def rel (α : Term) : Term := pi α (pi (α.shift 1 0) (sort .zero))
def eq (l : Level) (α a b : Term) : Term := apps (const `Eq [l]) [α, a, b]

/-- `∀ a b : α, r a b → f a = f b` in the context `α, r, β, f`. -/
def respects : Term :=
  pis [var 3, var 4, apps (var 4) [var 1, var 0]]
    (eq (.param 1) (var 4) (app (var 3) (var 2)) (app (var 3) (var 1)))

def liftArgs : Tele := [sort (.param 0), rel (var 0), sort (.param 1), pi (var 2) (var 1), respects]

/-- With the older rules, `Quot` of a proposition is a proposition. -/
def consts (older : Bool) : List Const :=
  let u : Level := .param 0
  let quot (r α : Term) : Term := apps (const `Quot [u]) [α, r]
  let mk (α r a : Term) : Term := apps (const `Quot.mk [u]) [α, r, a]
  [⟨`Quot, 1, pis [sort u, rel (var 0)]
      (sort (if older then u else .max (.succ .zero) u))⟩,
   ⟨`Quot.mk, 1, pis [sort u, rel (var 0), var 1] (quot (var 1) (var 2))⟩,
   ⟨`Quot.lift, 2, pis (liftArgs ++ [quot (var 3) (var 4)]) (var 3)⟩,
   ⟨`Quot.ind, 1, pis [sort u, rel (var 0), pi (quot (var 0) (var 1)) (sort .zero),
      pi (var 2) (app (var 1) (mk (var 3) (var 2) (var 0))), quot (var 2) (var 3)]
      (app (var 2) (var 0))⟩]

def eqn : Eqn where
  univs := 2
  lhs := lams (liftArgs ++ [var 4]) <| apps (const `Quot.lift [.param 0, .param 1]) <|
    vars 5 1 ++ [apps (const `Quot.mk [.param 0]) [var 5, var 4, var 0]]
  rhs := lams (liftArgs ++ [var 4]) (app (var 2) (var 0))

end Quot

namespace Decl

def consts : Decl → List Const
  | .axiom c n A | .def c n A _ | .opaque c n A _ | .theorem c n A _ => [⟨c, n, A⟩]
  | .quot older => Quot.consts older
  | .induct B => B.typeConsts ++ B.ctorConsts ++ B.recConsts
  | .proofProjs _ => []

def eqns : Decl → List Eqn
  | .axiom .. | .opaque .. | .theorem .. | .proofProjs _ => []
  | .def c n _ e => [⟨n, const c (Level.params n), e⟩]
  | .quot _ => [Quot.eqn]
  | .induct B => B.iotaEqns ++ B.projEqns ++ B.etaEqns

def projections : Decl → List Projection
  | .induct B => B.projections
  | _ => []

def proofProjections : Decl → List ProofProjection
  | .proofProjs B => B.proofProjections
  | _ => []

end Decl

def Env.consts (E : Env) : List Const := E.flatMap Decl.consts
def Env.eqns (E : Env) : List Eqn := E.flatMap Decl.eqns
def Env.projections (E : Env) : List Projection := E.flatMap Decl.projections
def Env.proofProjections (E : Env) : List ProofProjection := E.flatMap Decl.proofProjections

/-! ### The judgements: `HasType E n Γ e A` and `DefEq E n Γ e e'`, over `n` level parameters -/

mutual

inductive HasType (E : Env) (n : Nat) : Ctx → Term → Term → Prop
  | var {Γ i A} : Γ[i]? = some A → HasType E n Γ (.var i) (A.shift (i + 1) 0)
  | sort {Γ l} : l.Scoped n → HasType E n Γ (.sort l) (.sort (.succ l))
  | const {Γ c ls} : c ∈ E.consts → ls.length = c.univs → (∀ l ∈ ls, l.Scoped n) →
      HasType E n Γ (.const c.name ls) (c.type.instL ls)
  | app {Γ f a A B} : HasType E n Γ f (.pi A B) → HasType E n Γ a A →
      HasType E n Γ (.app f a) (B.inst a)
  | lam {Γ A b B l} : HasType E n Γ A (.sort l) → HasType E n (A :: Γ) b B →
      HasType E n Γ (.lam A b) (.pi A B)
  | pi {Γ A B l l'} : HasType E n Γ A (.sort l) → HasType E n (A :: Γ) B (.sort l') →
      HasType E n Γ (.pi A B) (.sort (.imax l l'))
  | letE {Γ A e b B l} : HasType E n Γ A (.sort l) → HasType E n Γ e A →
      HasType E n Γ (b.inst e) B → HasType E n Γ (.letE A e b) B
  | proj {Γ p s ls Ps} : p ∈ E.projections →
      HasType E n Γ s (apps (.const p.typeName ls) Ps) →
      HasType E n Γ (.proj p.typeName p.index s) (apps (p.type.instL ls) (Ps ++ [s]))
  | proofProj {Γ p s ls Ps} : p ∈ E.proofProjections → (∀ l ∈ p.proofs, (l.inst ls).AlwaysProp) →
      HasType E n [] (p.type.instL ls) (p.family.instL ls) →
      HasType E n Γ s (apps (.const p.typeName ls) Ps) →
      HasType E n Γ (.proj p.typeName p.index s) (apps (p.type.instL ls) (Ps ++ [s]))
  | lit {Γ l A} : HasType E n Γ l.expand A → HasType E n Γ (.lit l) A
  | conv {Γ e A B} : HasType E n Γ e A → DefEq E n Γ A B → HasType E n Γ e B

inductive DefEq (E : Env) (n : Nat) : Ctx → Term → Term → Prop
  | refl {Γ e A} : HasType E n Γ e A → DefEq E n Γ e e
  | symm {Γ e e'} : DefEq E n Γ e e' → DefEq E n Γ e' e
  | trans {Γ e e' e''} : DefEq E n Γ e e' → DefEq E n Γ e' e'' → DefEq E n Γ e e''
  | sort {Γ l l'} : l.Scoped n → l'.Scoped n → LevelsEquiv [l] [l'] →
      DefEq E n Γ (.sort l) (.sort l')
  | const {Γ c ls ls' A A'} : HasType E n Γ (.const c ls) A → HasType E n Γ (.const c ls') A' →
      LevelsEquiv ls ls' → DefEq E n Γ (.const c ls) (.const c ls')
  | app {Γ f f' a a' A B} : HasType E n Γ f (.pi A B) → HasType E n Γ f' (.pi A B) →
      DefEq E n Γ f f' → HasType E n Γ a A → HasType E n Γ a' A → DefEq E n Γ a a' →
      DefEq E n Γ (.app f a) (.app f' a')
  | lam {Γ A A' b b' l} : HasType E n Γ A (.sort l) → DefEq E n Γ A A' →
      DefEq E n (A :: Γ) b b' → DefEq E n Γ (.lam A b) (.lam A' b')
  | pi {Γ A A' B B' l l'} : HasType E n Γ A (.sort l) → DefEq E n Γ A A' →
      HasType E n (A :: Γ) B (.sort l') → DefEq E n (A :: Γ) B B' →
      DefEq E n Γ (.pi A B) (.pi A' B')
  | proj {Γ T i s s' A A'} : HasType E n Γ (.proj T i s) A → HasType E n Γ (.proj T i s') A' →
      DefEq E n Γ s s' → DefEq E n Γ (.proj T i s) (.proj T i s')
  | beta {Γ A b B a} : HasType E n (A :: Γ) b B → HasType E n Γ a A →
      DefEq E n Γ (.app (.lam A b) a) (b.inst a)
  | eta {Γ e A B} : HasType E n Γ e (.pi A B) →
      DefEq E n Γ (.lam A (.app (e.shift 1 0) (.var 0))) e
  | proofIrrel {Γ p h h'} : HasType E n Γ p (.sort .zero) → HasType E n Γ h p →
      HasType E n Γ h' p → DefEq E n Γ h h'
  | zeta {Γ A e b B l} : HasType E n Γ A (.sort l) → HasType E n Γ e A →
      HasType E n Γ (b.inst e) B → DefEq E n Γ (.letE A e b) (b.inst e)
  | lit {Γ l A} : HasType E n Γ l.expand A → DefEq E n Γ (.lit l) l.expand
  | eqn {Γ q ls} : q ∈ E.eqns → ls.length = q.univs → (∀ l ∈ ls, l.Scoped n) →
      DefEq E n Γ (q.lhs.instL ls) (q.rhs.instL ls)

end

def IsType (E : Env) (n : Nat) (Γ : Ctx) (A : Term) : Prop := ∃ l, HasType E n Γ A (.sort l)

def IsTele (E : Env) (n : Nat) : Ctx → Tele → Prop
  | _, [] => True
  | Γ, A :: Δ => IsType E n Γ A ∧ IsTele E n (A :: Γ) Δ

namespace Block

/-- Parameters, one variable per family, and the first `p` fields of `c`. -/
def ctorCtx (B : Block) (c : Ctor) (p : Nat) : Ctx :=
  (B.params ++ B.fams.mapIdx (fun j f => (B.famType f).shift j 0) ++
    (c.fields.take p).map (·.type)).reverse

/-- `∀ γ, Fⱼ is` below `p` fields. -/
def occurrence (B : Block) (p : Nat) (γ : Tele) (j : Nat) (is : List Term) : Term :=
  let n := B.fams.length
  pis (Tele.shift γ n p) <|
    apps (var (γ.length + p + (n - 1 - j))) (is.map (·.shift n (p + γ.length)))

def containers (E : Env) : List (Name × Nat) := E.flatMap fun
  | .induct B => B.own.map fun f => (f.name, B.params.length)
  | _ => []

def occursIn (B : Block) (j : Nat) (f : Family) : Bool :=
  f.ctors.any fun c => c.fields.zipIdx.any fun (a, p) => a.type.hasVar (p + (B.fams.length - 1 - j))

/-- Whether family `j` is, or is declared together with, one that occurs in a family before `j`. -/
def reached (B B₀ : Block) (j : Nat) (f : Family) : Bool :=
  B.fams.zipIdx.any fun (f', k) => f'.outer == f.outer && B₀.names.contains f'.name &&
    (B.fams.take j).any (B.occursIn k)

/-- Whether every type of the container's block comes with `f`, at the same arguments. -/
def together (B B₀ : Block) (f : Family) : Bool :=
  B₀.own.all fun g => B.nested.any fun f' => f'.name == g.name && f'.outer == f.outer

structure FieldOK (E : Env) (B : Block) (Γ : Ctx) (p : Nat) (a : Field) : Prop where
  typed : HasType E B.univs Γ a.type (.sort a.level)
  replaced : a.type.replaced (containers E) B.fams.length B.nested.length p
  univ : B.level.AlwaysProp ∨ a.level.LE B.level
  positive : match a.recur with
    | none => ∃ A : Term, DefEq E B.univs Γ a.type (A.shift B.fams.length p)
    | some (γ, j, is) => j < B.fams.length ∧ DefEq E B.univs Γ a.type (B.occurrence p γ j is)

structure CtorOK (E : Env) (B : Block) (j : Nat) (c : Ctor) : Prop where
  fields : ∀ p a, c.fields[p]? = some a → FieldOK E B (B.ctorCtx c p) p a
  target : HasType E B.univs (B.ctorCtx c c.fields.length)
    (B.occurrence c.fields.length [] j c.indices) (.sort B.level)

def typesEnv (E : Env) (B : Block) : Env :=
  B.typeConsts.map (fun c => .axiom c.name c.univs c.type) ++ E

/-- `f` is the family `g` of `B₀` at the levels `ls` and the parameters `Ds`. -/
structure Instance (B B₀ : Block) (ls : List Level) (Ds : List Term) (f g : Family) : Prop where
  type : (f.at B f.name).EqUpToLevels (((g.at B₀ g.name).instL ls).instMany Ds)
  indices : (pis f.indices (.sort .zero)).EqUpToLevels
    (((pis g.indices (.sort .zero)).instL ls).instMany Ds)
  ctors : f.ctors.map (·.name) = g.ctors.map (·.name) ∧
    ∀ (i : Nat) c c', f.ctors[i]? = some c → g.ctors[i]? = some c' →
      (B.ctorType f c).EqUpToLevels (((B₀.ctorType g c').instL ls).instMany Ds)

/-- Whether `t` contains a type of `B₀` at the levels `ls` and the parameters `Ds`. -/
def HasOwn (B₀ : Block) (ls : List Level) (Ds : List Term) (t : Term) : Prop :=
  ∃ g ∈ B₀.own, ∃ s : Term, s.hasVar 0 ∧ t.EqUpToLevels (s.inst (apps (const g.name ls) Ds))

/-- Recursion inside a container is inherited from the container. If a field of `B₀` at `ls` and `Ds`
leads to a nested family that contains a type of `B₀` at `ls` and `Ds`, then the field is recursive in
`B₀`, leads to that family there, and has the form `∀ γ₀, F is₀` recorded there. -/
def Follows (E : Env) (B B₀ : Block) (ls : List Level) (Ds : List Term) : Prop :=
  ∀ f ∈ B.nested, ∀ g ∈ B₀.fams, B.Instance B₀ ls Ds f g →
    ∀ (i : Nat) c c₀, f.ctors[i]? = some c → g.ctors[i]? = some c₀ →
      ∀ (p : Nat) a a₀, c.fields[p]? = some a → c₀.fields[p]? = some a₀ →
        ∀ γ j is h, a.recur = some (γ, j, is) → B.fams[j]? = some h →
          HasOwn B₀ ls Ds (h.at B h.name) →
          ∃ γ₀ j₀ is₀ h₀, a₀.recur = some (γ₀, j₀, is₀) ∧ B₀.fams[j₀]? = some h₀ ∧
            B.Instance B₀ ls Ds h h₀ ∧
            DefEq (typesEnv E B) B.univs (B.ctorCtx c p) a.type (B.occurrence p
              (γ₀.mapIdx fun i => instAt ls Ds (p + i)) j (is₀.map (instAt ls Ds (p + γ₀.length))))

/-- The `j`-th family `f` is the nested occurrence `g.{ls} Ds` of a type `g` declared in `B₀`. -/
structure NestedOK (E : Env) (B : Block) (j : Nat) (f : Family) (ls : List Level) (Ds : List Term)
    (B₀ : Block) (g : Family) : Prop where
  outer : .induct B₀ ∈ E ∧ g ∈ B₀.own
  inst : B.Instance B₀ ls Ds f g
  mentions : ∃ D ∈ Ds, D.Mentions B.names
  uniform : ∃ Ds' : List Term, (∀ D ∈ Ds', ¬ D.Mentions B.names ∧ ¬ D.LitMentions B.names) ∧
    Ds = Ds'.map (·.instMany B.ownTypes)
  reached : B.reached B₀ j f
  together : B.together B₀ f
  follows : B.Follows E B₀ ls Ds
  typed : HasType (typesEnv E B) B.univs B.params.reverse (f.at B f.name) (B.famType f)

structure OK (older : Bool) (E : Env) (B : Block) : Prop where
  level : B.level.Scoped B.univs
  params : IsTele E B.univs [] B.params
  nonempty : B.own ≠ []
  indices : ∀ f ∈ B.fams, IsTele E B.univs B.params.reverse f.indices
  ctors : ∀ j f, B.fams[j]? = some f → ∀ c ∈ f.ctors, CtorOK E B j c
  own : ∀ f ∈ B.own, f.outer = none
  nested : ∀ i f, B.nested[i]? = some f → ∃ ls Ds B₀ g, f.outer = some (ls, Ds) ∧
    NestedOK E B (B.own.length + i) f ls Ds B₀ g
  proj : ∀ f ∈ B.own, f.hasProj → B.CanProj f
  eta : ∀ f ∈ B.own, f.hasEta → B.CanEta f ∨ older ∧ B.OlderEta f
  largeElim : B.largeElim → B.CanLargeElim ∨ older ∧ B.OlderLargeElim

end Block

/-- `older` selects the rules of Lean 4.26 to 4.37; one value holds for a whole environment. -/
def Decl.OK (older : Bool) (E : Env) : Decl → Prop
  | .axiom _ n A => IsType E n [] A
  | .def _ n A e | .opaque _ n A e => IsType E n [] A ∧ HasType E n [] e A
  | .theorem _ n A e => HasType E n [] A (.sort .zero) ∧ HasType E n [] e A
  | .quot o => o = older ∧ .induct eqBlock ∈ E
  | .induct B => Block.OK older E B
  | .proofProjs B => older ∧ B.level.AlwaysProp ∧ .induct B ∈ E

inductive Env.WF (older : Bool) : Env → Prop
  | nil : Env.WF older []
  | cons {E d} : Env.WF older E → d.OK older E → ((Env.consts (d :: E)).map (·.name)).Nodup →
      Env.WF older (d :: E)

end LeanRules
