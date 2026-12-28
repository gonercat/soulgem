module

public import Soulgem.Statement.Units
public import Soulgem.Statement.DenotesDef
public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Rules.Connect.Trans

/-! What it means that the declarations of a file are typed by the rules. `tm ps t` is the raw term `t` in the terms of the rules, its level
names being those of `ps`. -/

@[expose] public section

set_option autoImplicit false

namespace LeanRules

open Term

/-- The two are types, and equal. -/
def SameType (E : Env) (n : Nat) (Γ : Ctx) (A B : Term) : Prop :=
  ∃ l, HasType E n Γ A (.sort l) ∧ HasType E n Γ B (.sort l) ∧ DefEq E n Γ A B

/-- The two have one type, and are equal. -/
def SameTerm (E : Env) (n : Nat) (Γ : Ctx) (a b : Term) : Prop :=
  ∃ A, HasType E n Γ a A ∧ HasType E n Γ b A ∧ DefEq E n Γ a b

/-- A step at the head. -/
inductive HeadStep (E : Env) : Term → Term → Prop
  | app {f g a : Term} : HeadStep E f g → HeadStep E (.app f a) (.app g a)
  | beta {A b a : Term} : HeadStep E (.app (.lam A b) a) (b.inst a)
  | zeta {A e b : Term} : HeadStep E (.letE A e b) (b.inst e)
  | delta {c : Lean.Name} {n : Nat} {T v u : Term} {us : List Level} : .def c n T v ∈ E → us.length = n → (v.instL us).EqUpToLevels u → HeadStep E (.const c us) u

def underOne (N : Nat → Prop) : Nat → Prop
  | 0 => False
  | i + 1 => N i

def Term.Free (N : Nat → Prop) (t : Term) : Prop := ∀ i, t.hasVar i → ¬ N i

/-- By steps at its head, `t` is binders whose domains read no variable of `N`, and then a variable of `N` at arguments that read none, or it reads none. -/
inductive Shown (E : Env) : (Nat → Prop) → Term → Prop
  | free {N : Nat → Prop} {t : Term} : t.Free N → Shown E N t
  | pi {N : Nat → Prop} {A b : Term} : A.Free N → Shown E (underOne N) b → Shown E N (.pi A b)
  | type {N : Nat → Prop} {i : Nat} {as : List Term} : N i → (∀ a ∈ as, a.Free N) → Shown E N (apps (.var i) as)
  | step {N : Nat → Prop} {t u : Term} : HeadStep E t u → Shown E N u → Shown E N t

inductive ShownCtor (E : Env) : (Nat → Prop) → Term → Prop
  | field {N : Nat → Prop} {A b : Term} : Shown E N A → ShownCtor E (underOne N) b → ShownCtor E N (.pi A b)
  | result {N : Nat → Prop} {i : Nat} {as : List Term} : N i → (∀ a ∈ as, a.Free N) → ShownCtor E N (apps (.var i) as)

namespace Block

/-- The block with every nested family as a type of its own; `names` are the names of its types. -/
def flat (B : Block) (names : List Lean.Name) : Block where
  univs := B.univs
  params := B.params
  level := B.level
  own := B.fams.mapIdx fun j f => { f with name := names.getD j .anonymous, outer := none }
  largeElim := false

def AllFields (B : Block) (P : Field → Prop) : Prop := ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ a ∈ c.fields, P a

/-- The type of constructor `c` of family `j`, below the parameters and one variable for each family. -/
def openCtor (B : Block) (j : Nat) (c : Ctor) : Term := pis (c.fields.map (·.type)) (B.occurrence c.fields.length ([]) j c.indices)

/-- What stands before the indices in the type of a recursor. -/
def recCtx (B : Block) : Ctx := (B.recPrefix.map B.motiveFirst).reverse

end Block

end LeanRules

namespace Soulgem.Own

open Lean (Name)
open LeanRules hiding Ctor
open LeanRules.Term
open Port (tm lv)

section
variable (E : LeanRules.Env) (b : RawBlock) (B : Block)

/-- What the family `f` may do: `i` impredicative, `k` recursors that compute on every proof, `p` projections, `e` eta, `l` recursors into
every sort. The record of a type in format 3.1.0 has none of these. There `p` is what the rules allow, `e` is `p` of a type that is not
recursive, and `l` holds if a recursor has one level parameter more than the types. -/
def FlagsOK (t : IndType) (f : Family) : Prop :=
  match t.flags with
  | .v320 i k p e l => f.hasEta = e ∧ f.hasProj = p ∧ B.largeElim = l ∧
    (e = true → p = true ∧ b.types.length = 1 ∧ t.isRec = false) ∧
    (p = true → f.ctors.length = 1 ∧ f.indices = [] ∧ ∀ c ∈ f.ctors, ∀ a ∈ c.fields, a.level.LE B.level) ∧
    (k = true → B.KLike f) ∧
    (l = true → B.level.NeverProp ∨ B.own.length = 1 ∧ B.nested = [] ∧ (f.ctors = [] ∨ f.ctors.length = 1 ∧ (e || k) = true)) ∧
    if i then B.level.AlwaysProp ∧ p = false ∧ l = false else B.level.AlwaysProp → B.AllFields (·.level.AlwaysProp)
  | .v310 _ => (f.hasProj = true ↔ B.CanProj f) ∧ (f.hasEta = true ↔ f.hasProj = true ∧ t.isRec = false) ∧
    (B.largeElim = true ↔ ∃ R ∈ b.recs, R.params.length = b.params.length + 1)

/-- The type `t` of the record is the family `f`. -/
structure ReadsType (t : IndType) (f : Family) : Prop where
  nindices : t.nindices = f.indices.length
  flags : FlagsOK b B t f
  type : LeanRules.SameType E B.univs B.params.reverse (tm t.params (b.rest t.type)) (B.famType f)
  spelled : ∀ g l, ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (g, .sort l) →
    (B.famType f).EqUpToLevels (tm t.params (b.rest t.type))

/-- The constructor `k` of the type `t` is `c`. -/
structure ReadsCtor (t : IndType) (f : Family) (k : Soulgem.Ctor) (c : LeanRules.Ctor) : Prop where
  nfields : k.nfields = c.fields.length
  result : ∃ g as, k.type.cut (b.nparams + k.nfields) = some (g, Tree.apps (.const t.name (k.params.map .param)) as)
  type : (B.ctorType f c).EqUpToLevels (tm k.params (b.rest k.type))

/-- `cs` are the constructors of `b` after each container of `L` is replaced by a type of its own: those of `B`, of which no container has a
recursor that computes on every proof. -/
structure Splits (L : List Nest) (cs : List (List Tree)) : Prop where
  nests : B.nested.map (fun f => f.at B f.name) = (L.flatMap fun K => (List.range K.block.types.length).map K.type).map (tm b.params)
  types : ∀ (j : Nat) f, B.fams[j]? = some f → ∃ t, (b.unnestedTypes L)[j]? = some t ∧
    LeanRules.SameType E B.univs B.params.reverse (tm b.params t.2) (B.famType f)
  ctors : let B' := B.flat ((b.unnestedTypes L).map (·.1)); B'.own.map (fun f => f.ctors.map (B'.ctorType f)) = cs.map (·.map (tm b.params))
  shown : ∀ (j : Nat) f, B.fams[j]? = some f → ∀ c ∈ f.ctors, ShownCtor E (· < B.fams.length) (B.openCtor j c)
  noK : ∀ K ∈ L, K.block.isK ≠ some true

/-- `find` gives the record of a type. Containers that differ in names or kinds of binders or in annotations may count as different. The
records leave these out, so `b` may have marks in their place (`b'`). -/
def Unnested (find : Name → Option RawBlock) : Prop :=
  ∃ (b' : RawBlock) (L : List Nest) (cs : List (List Tree)), b'.unmark b.mark = b ∧ b'.Unnests find L cs ∧
    Splits E b B (L.map (·.unmark b.mark)) (cs.map (·.map (·.unmark b.mark)))

/-- The type of the major premise is spelled as a constant at parameters and indices. These parameters read no index, and they are those of the
family `f`. -/
def ReadsMajor (f : Family) (R : Recursor) : Prop :=
  ∃ g us as js C ls ps, R.type.cut (R.nparams + R.nmotives + R.nminors + R.nindices) = some (g, .pi (Tree.apps (.const f.name us) (as ++ js)) C) ∧
    js.length = R.nindices ∧ B.motiveFirst ((f.at B f.name).shift (B.fams.length + B.minors.length) 0) = apps (.const f.name ls) ps ∧
    LevelsEquiv (us.map (lv R.params)) ls ∧
    Pts (fun a p => ∃ t, tm R.params a = t.shift R.nindices 0 ∧ SameTerm E B.recUnivs B.recCtx t p) as ps

/-- `R` is the recursor of the family `f`, which has the place `j`. `E` has the block. -/
structure ReadsRec (j : Nat) (f : Family) (R : Recursor) : Prop where
  name : R.name = B.recName j
  nparams : R.nparams = B.params.length
  nmotives : R.nmotives = B.motives.length
  nminors : R.nminors = B.minors.length
  nindices : R.nindices = f.indices.length
  levels : R.params.length = B.recUnivs
  major : ReadsMajor E B f R
  isK : R.k = true → B.fams.length = 1 ∧ B.KLike f
  count : R.rules.length = f.ctors.length ∨ R.rules = ([]) ∧ R.params.length = B.univs
  rules : ∀ (i : Nat) r, R.rules[i]? = some r → ∃ (q : Nat) (c : LeanRules.Ctor) (e : Eqn), f.ctors[i]? = some c ∧ B.allCtors[q]? = some (j, f, c) ∧ B.iotaEqns[q]? = some e ∧
    r.ctor = c.name ∧ r.nfields = c.fields.length ∧ SameTerm E e.univs ([]) (tm R.params r.rhs) e.rhs

end

/-- The record `b` states the block `B` over `E`. -/
structure ReadsBlock (find : Name → Option RawBlock) (E : LeanRules.Env) (b : RawBlock) (B : Block) : Prop where
  names : (LeanRules.Decl.induct B).consts.map (·.name) = b.names
  univs : b.params.length = B.univs
  nparams : b.nparams = B.params.length
  ntypes : b.types.length = B.own.length
  nested : b.types.length + b.nnested = B.fams.length
  isRec : ∀ t ∈ b.types, (t.isRec = true ↔ b.recursive)
  params : ∀ t, b.types[0]? = some t → ∃ T, tm t.params t.type = pis B.params T
  types : ∀ (s : Nat) t f, b.types[s]? = some t → B.own[s]? = some f → ReadsType E b B t f ∧ (b.ctorsOf t.name).length = f.ctors.length ∧
    ∀ (i : Nat) k c, (b.ctorsOf t.name)[i]? = some k → f.ctors[i]? = some c → ReadsCtor b B t f k c
  unnested : Unnested E b B find
  typed : ∀ m ∈ b.members, ∃ k ∈ (LeanRules.Decl.induct B).consts, k.name = m.name ∧ k.univs = m.params.length ∧
    LeanRules.SameType (.induct B :: E) k.univs ([]) (tm m.params m.type) k.type
  recs : ∀ R ∈ b.recs, ∃ j f, B.fams[j]? = some f ∧ ReadsRec (.induct B :: E) B j f R
  /-- In a block of one type the name `Eq` is that of the type. -/
  eqName : `Eq ∈ b.names → b.types.length = 1 → b.types.head?.map (·.name) = some `Eq
  /-- The fields of the block `leanIff` are stated as not recursive. -/
  iff : (∃ v, b = Short.leanIff v) → ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ a ∈ c.fields, a.recur = none

/-- The declaration of the file is `d`, the next one after `E`. -/
inductive States (find : Name → Option RawBlock) (E : LeanRules.Env) : Decl → LeanRules.Decl → Prop
  | axiom {c u} : c.params.Nodup → States find E (.axiom c u) (.axiom c.name c.params.length (tm c.params c.type))
  | def {c x h s l} : c.params.Nodup → States find E (.def c x h s l) (.def c.name c.params.length (tm c.params c.type) (tm c.params x))
  | opaque {c x u l} : c.params.Nodup → States find E (.opaque c x u l) (.opaque c.name c.params.length (tm c.params c.type) (tm c.params x))
  | thm {c x l} : c.params.Nodup → States find E (.thm c x l) (.theorem c.name c.params.length (tm c.params c.type) (tm c.params x))
  | quot {c k o} : States find E (.quot c k) (.quot o)
  | block {ts cs rs B} : ReadsBlock find E ⟨ts, cs, rs⟩ B → States find E (.inductive ts cs rs) (.induct B)

/-- The record of the type `a`, if it is declared in `us`. -/
def recordIn (us : List Decl) (a : Name) : Option RawBlock := us.findSome? fun
  | .inductive ts cs rs => if a ∈ ts.map (·.name) then some ⟨ts, cs, rs⟩ else none
  | _ => none

/-- `E` states the declarations `us`, each over those before it. The projections to proofs, which the rules of format 3.1.0 have, stand in no record. -/
inductive Built : LeanRules.Env → List Decl → Prop
  | nil : Built ([]) ([])
  | cons {E us u d} : Built E us → u ∉ us → States (recordIn us) E u d → Built (d :: E) (u :: us)
  | proofs {E us B} : Built E us → Built (.proofProjs B :: E) us

/-- The safe declarations use only safe declarations, and those of each closed set make up an environment that the rules of the format accept, in some
order, each theorem and opaque constant with its proof. The order may differ from that of the file. -/
def Typed (f : File) : Prop :=
  ∃ v us, Short.Units f v us ∧ Short.Closed us ∧ ∀ S ⊆ us, Short.Closed S → ∃ (E : LeanRules.Env) (ds : List Decl), E.WF v.legacy ∧ Built E ds ∧ ∀ u, u ∈ ds ↔ u ∈ S

end Soulgem.Own
