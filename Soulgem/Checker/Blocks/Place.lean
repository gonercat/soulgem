module

public import Soulgem.Checker.Blocks.Vocab
public import Soulgem.Theory.Blocks.Scope
public import Soulgem.Checker.Blocks.BlockTerm
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Blocks.Skeleton
public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Soulgem.Theory.Blocks.Placed
public import Soulgem.Theory.Typing.Basics
public import Soulgem.Theory.Typing.Raw
public import Soulgem.Judge.Laws

/-! Binders in a context are listed first one first; a term reads the last as `bvar 0`. Terms are stored at the level
names `ps`, for which `ls` is put. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

inductive DForm where
  | const
  | pi (A : Tree) (φ : DForm)
  | recur (k : Nat × Nat) (is : List Tree)

def DForm.Rec : DForm → Prop
  | .const => False
  | .pi _ φ => φ.Rec
  | .recur .. => True

def DForm.Arity (ar : Nat × Nat → Option Nat) : DForm → Prop
  | .const => True
  | .pi _ φ => φ.Arity ar
  | .recur k is => ar k = some is.length

structure DCtor where
  fields : List Tree
  targets : List Tree

structure DGroup where
  own : List Tree
  ctors : List (List DCtor)

structure DInst where
  head : Name
  levels : List RawLevel
  params : List Tree
  group : DGroup
  forms : List (List (List DForm))

abbrev Cxt := List (Tree × RRole)

namespace Cxt

def role (Δ : Cxt) (i : Nat) : Option RRole := (Δ.reverse[i]?).map Prod.snd

structure Has (Φ : Table) (D : Set Name) (Δ : Cxt) (t : Tree) : Prop where
  reads : ∀ i, t.reads i → i < Δ.length
  atoms : t.atoms = ∅
  consts : t.consts Φ ⊆ D

def Only (P : RRole → Prop) (Δ : Cxt) (t : Tree) : Prop := ∀ i, t.reads i → ∃ r, Δ.role i = some r ∧ P r

def types (g : Nat) (own : List Tree) : Cxt := own.zipIdx.map fun x => (x.1.lift x.2 0, .type (g, x.2))

def fields (C : DCtor) (φs : List DForm) (f : Nat) : Cxt :=
  ((C.fields.zip φs).map fun x => (x.1, match x.2 with | .const => RRole.plain | _ => .recursive)).take f

end Cxt

section

variable (Y : Judgements Φ) (D : Set Name) (ps : List Name) (ls : List RawLevel)

structure MeetsIn (Δ : Cxt) (t u : Tree) : Prop where
  eq : Y.eq ps ls (Δ.map Prod.fst) t u
  sort : ∃ l, Y.sort ps ls (Δ.map Prod.fst) t l ∧ Y.sort ps ls (Δ.map Prod.fst) u l
  has : Δ.Has Φ D u

def DForm.Holds (F : Nat → Nat → Option Tree) (opens : Nat → List Tree → Prop) : Nat → Cxt → DForm → Tree → Prop
  | _, Δ, .const, t => ∃ u, MeetsIn Y D ps ls Δ t u ∧ Δ.Only RRole.Plain u
  | e, Δ, .pi A φ, t => ∃ b, MeetsIn Y D ps ls Δ t (.pi A b) ∧ Δ.Only RRole.Plain A ∧
      φ.Holds F opens (e + 1) (Δ ++ [(A, .plain)]) b
  | e, Δ, .recur k is, t => (∀ i ∈ is, Δ.Only RRole.Fixed i) ∧
      ((∃ j, Δ.role j = some (.type k) ∧ MeetsIn Y D ps ls Δ t ((Tree.bvar j).apps is)) ∨
        ∃ g s C Ds, k = (g + 1, s) ∧ F g s = some C ∧ opens g Ds ∧
          MeetsIn Y D ps ls Δ t (C.apps (Ds.map (·.lift e 0) ++ is)))

end

def RawBlock.Splits (b : RawBlock) (ps : List Name) (t G : Tree) : Prop :=
  G.atoms = ∅ ∧ (b.rest t).atoms = ∅ ∧ (b.rest t).own (b.types.map (·.name)) ps b.nparams b.nparams =
    G.put (fun i => if i < b.types.length then .atom (b.types.length - 1 - i) (.sort .zero) else .bvar (i - b.types.length)) 0

def argsAt (ts : List Tree) (i : Nat) : Tree := (ts.reverse[i]?).getD (.bvar (i - ts.length))

def PutAt (ps : List Name) (ls : List RawLevel) (qs : List Name) (us : List RawLevel) (R : Tree) (W : Nat → Tree) (u : Tree) : Prop :=
  Spelt ((R.instL qs (us.map (·.subst ps ls))).put (fun i => (W i).instL ps ls) 0) (u.instL ps ls)

structure DSkel where
  level : RawLevel
  params : List (Tree × RawLevel)
  own : List Tree
  indices : List (List (Tree × RawLevel))
  ctors : List (List DCtor)
  levels : List (List (List RawLevel))
  forms : List (List (List DForm))
  insts : List DInst
  eta : List Bool

section

variable (ps : List Name) (ls : List RawLevel) (r : Nat → Nat)

def cxtVars (Γ : List Tree) : List (Nat × Tree) := go ([]) Γ
where
  go : List (Nat × Tree) → List Tree → List (Nat × Tree)
    | σ, [] => σ
    | σ, A :: As => go ((r σ.length, A.within ps ls σ) :: σ) As

def Tree.inVars (Γ : List Tree) (t : Tree) : Tree := t.within ps ls (cxtVars ps ls r Γ)

def newVars (Γ As : List Tree) : List (Nat × Tree) := ((cxtVars ps ls r (Γ ++ As)).take As.length).reverse

def DForm.inVars : List Tree → DForm → RForm
  | _, .const => .const
  | Γ, .pi A φ => .pi (r Γ.length, A.inVars ps ls r Γ) (φ.inVars (Γ ++ [A]))
  | Γ, .recur k is => .recur k (is.map (·.inVars ps ls r Γ))

end

def evenOdd (n k : Nat) : Nat := if k < n then 2 * k else 2 * (k - n) + 1

section

variable (ps : List Name) (ls : List RawLevel)

def DCtor.inVars (Γ : List Tree) (C : DCtor) (φs : List DForm) : RICtor where
  fields := newVars ps ls (2 * ·) Γ C.fields
  targets := C.targets.map (·.inVars ps ls (2 * ·) (Γ ++ C.fields))
  forms := φs.zipIdx.map fun x => x.1.inVars ps ls (evenOdd (Γ.length + x.2)) (Γ ++ C.fields.take x.2)

def withLevels (xs : List (Nat × Tree)) (us : List RawLevel) : List ((Nat × Tree) × RawLevel) :=
  xs.zipIdx.map fun x => (x.1, (us.getD x.2 .zero).subst ps ls)

def ctorsIn (Γ : List Tree) (o : DGroup) (φs : List (List (List DForm))) : List (List RICtor) :=
  o.ctors.zipIdx.map fun x => x.1.zipIdx.map fun y => y.1.inVars ps ls Γ (((φs[x.2]?).bind (·[y.2]?)).getD ([]))

end

namespace DSkel

variable (S : DSkel) (Y : Judgements Φ) (D : Set Name) (ps : List Name) (ls : List RawLevel)

variable (Φ) in
def former (g s : Nat) : Option Tree :=
  (S.insts[g]?).bind fun J => match Φ.decl J.head with
    | some (.block b) => (b.types[s]?).map fun t => .const t.name J.levels
    | _ => none

def paramCxt : Cxt := S.params.map fun x => (x.1, .param)

def base : Cxt := S.paramCxt ++ Cxt.types 0 S.own

variable (Φ) in
def closer (Δ : Cxt) (i : Nat) : Tree := match Δ.role i with
  | some (.type (g + 1, s)) => match S.former Φ g s, S.insts[g]? with
    | some C, some J => C.apps J.params
    | _, _ => .sort .zero
  | _ => .bvar (i + S.base.length - Δ.length)

structure OccAt (Δ : Cxt) (g : Nat) (J : DInst) (Ds : List Tree) : Prop where
  typed : ∃ s C, S.former Φ g s = some C ∧ Y.typed ps ls (Δ.map Prod.fst) (C.apps Ds)
  has : ∀ t ∈ Ds, Δ.Has Φ D t
  params : List.Forall₂ (fun t P => Spelt ((t.put (S.closer Φ Δ) 0).instL ps ls) (P.instL ps ls)) Ds J.params

structure PlaceAt (Δ : Cxt) (g : Nat) (J : DInst) (Ds : List Tree) (o : DGroup) : Prop extends S.OccAt Y D ps ls Δ g J Ds where
  block : ∃ b, Φ.decl J.head = some (.block b) ∧ b.nparams = Ds.length ∧ b.types.length = o.own.length ∧
    (∀ t ∈ b.types, ∃ r l, ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (r, .sort l)) ∧
    (∀ (s : Nat) t A, b.types[s]? = some t → o.own[s]? = some A →
      (b.rest t.type).atoms = ∅ ∧ (∀ i, (b.rest t.type).reads i → i < Ds.length) ∧ PutAt ps ls t.params J.levels (b.rest t.type) (argsAt Ds) A) ∧
    ∀ (s : Nat) t (c : Nat) k, b.types[s]? = some t → (b.ctorsOf t.name)[c]? = some k →
      ∃ G C, b.Splits k.params k.type G ∧ (o.ctors[s]?).bind (·[c]?) = some C ∧
        (∀ i, G.reads i → i < o.own.length + Ds.length) ∧ PutAt ps ls k.params J.levels G
          (argsAt (Ds.map (·.lift o.own.length 0) ++ (List.range o.own.length).map fun j => .bvar (o.own.length - 1 - j)))
          (C.fields.foldr .pi ((Tree.bvar (C.fields.length + (o.own.length - 1 - s))).apps C.targets))
  fixed : ∀ A ∈ o.own, Δ.Has Φ D A ∧ Δ.Only RRole.Fixed A
  sorts : ∀ (s : Nat) A, o.own[s]? = some A → ∃ l, Y.sort ps ls ((Δ ++ (Cxt.types (g + 1) o.own).take s).map Prod.fst) (A.lift s 0) l

def Holds (Δ : Cxt) (g : Nat) (o : DGroup) (φs : List (List (List DForm))) : Prop :=
  ∀ (s c : Nat) C, (o.ctors[s]?).bind (·[c]?) = some C → ∃ φ, (φs[s]?).bind (·[c]?) = some φ ∧ φ.length = C.fields.length ∧
    (∀ (f : Nat) t ψ, C.fields[f]? = some t → φ[f]? = some ψ →
      (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ f).Has Φ D t ∧
        ψ.Holds Y D ps ls (S.former Φ) (fun g' Ds => ∃ J, S.insts[g']? = some J ∧ S.OccAt Y D ps ls (Δ ++ Cxt.types g o.own) g' J Ds)
          f (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ f) t) ∧
    ∀ t ∈ C.targets, (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ C.fields.length).Has Φ D t ∧
      (Δ ++ Cxt.types g o.own ++ Cxt.fields C φ C.fields.length).Only RRole.Fixed t

def skel (qs : List Name) : Skel where
  lps := qs
  params := withLevels ps ls (newVars ps ls (2 * ·) ([]) (S.params.map Prod.fst)) (S.params.map Prod.snd)
  level := S.level.subst ps ls
  own := newVars ps ls (2 * ·) (S.params.map Prod.fst) ((Cxt.types 0 S.own).map Prod.fst)
  types := S.ctors.zipIdx.map fun x =>
    let ix := S.indices.getD x.2 ([])
    ⟨withLevels ps ls (newVars ps ls (2 * ·) (S.params.map Prod.fst) (ix.map Prod.fst)) (ix.map Prod.snd),
      x.1.zipIdx.map fun y =>
        let C := y.1.inVars ps ls (S.base.map Prod.fst) (((S.forms[x.2]?).bind (·[y.2]?)).getD ([]))
        ⟨withLevels ps ls C.fields (((S.levels[x.2]?).bind (·[y.2]?)).getD ([])), C.targets, C.forms⟩⟩
  insts := S.insts.zipIdx.map fun x => ⟨x.1.head, x.1.levels.map (·.subst ps ls),
    x.1.params.map (·.inVars ps ls (2 * ·) (S.base.map Prod.fst)),
    ctorsIn ps ls ((S.base ++ Cxt.types (x.2 + 1) x.1.group.own).map Prod.fst) x.1.group x.1.forms⟩
  eta := S.eta

variable (Φ) in
def arity : Nat × Nat → Option Nat
  | (0, s) => (S.indices[s]?).map List.length
  | (g + 1, s) => (S.insts[g]?).bind fun J => match Φ.decl J.head with
    | some (.block b) => (b.types[s]?).map (·.nindices)
    | _ => none

structure Groups : Prop where
  params : ∀ (p : Nat) A, (S.params.map Prod.fst)[p]? = some A → Cxt.Has Φ D (S.paramCxt.take p) A
  types : ∀ A ∈ S.own, S.paramCxt.Has Φ D A
  sorts : ∀ (s : Nat) A, S.own[s]? = some A → ∃ l, Y.sort ps ls ((S.paramCxt ++ (Cxt.types 0 S.own).take s).map Prod.fst) (A.lift s 0) l
  arity : ∀ φs ∈ S.forms :: S.insts.map (·.forms), ∀ Φs ∈ φs, ∀ φ ∈ Φs, ∀ ψ ∈ φ, ψ.Arity (S.arity Φ)
  own : S.Holds Y D ps ls S.paramCxt 0 ⟨S.own, S.ctors⟩ S.forms
  insts : ∀ (g : Nat) J, S.insts[g]? = some J → J.head ∈ D ∧ S.PlaceAt Y D ps ls S.base g J J.params J.group ∧
    S.Holds Y D ps ls S.base (g + 1) J.group J.forms ∧
    ∀ b, Φ.decl J.head = some (.block b) → b.params.length = J.levels.length ∧
      ∃ (s : Nat) (t : IndType) (f : Tree) (l : RawLevel), b.types[s]? = some t ∧
        ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (f, .sort l) ∧ LevelEq (l.subst t.params (J.levels.map (·.subst ps ls))) (S.level.subst ps ls)

end DSkel

end Soulgem
