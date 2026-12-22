module

public meta import Soulgem.Standard
public import Lean4Lean.Expr
public import Soulgem.SpecK.NatOps.LevelDec
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
public import Lean4Lean.Theory.Quot
public import Lean4Lean.Theory.VDecl
public import Soulgem.Base
public import Soulgem.CoreDecls
public import Soulgem.Model.BlockFinal
public import Soulgem.Model.BlockTypes
public import Soulgem.Model.NestedAdd
public import Soulgem.NatBlock
public import Soulgem.Spec.Cert
public import Soulgem.Spec.CoreBlock
public import Soulgem.Spec.Env
public import Soulgem.Spec.Eta
public import Soulgem.Spec.Lit
public import Soulgem.Spec.Profile

@[expose] public section

/-! # Spec_K: the translation front end

Spec_K admits a log of the v4.36.0 kernel's own declarations by translating each into Spec's term language and
admitting the image with the matching `Admits` step. Every file range cited below is into the v4.36.0 sources
(src/kernel).

* `TrK look kv env rec Us U Γk Γ e e'`: `e'` is an image of the kernel term `e` (lean4lean's TrExprS shape): typing
  premises on applications, binders and lets; `let` by substitution; literals through `litImage` (a natural number as
  `natB`, a string as the constant of the root it was introduced under: `_lit`, `_litq` or `_litv`); `mdata` erased;
  `proj` at the site `siteOf kv.core rec S`, at the levels and parameters of the image of the major's kernel type
  after `inferK` and `whnfK`. Every image is a function of the term and the inputs (`trK_functional`, Sound.lean).
  `kv : RecView` is the view of the blocks admitted so far: `kv.small c` marks a recursor the kernel has with no
  motive level (it eliminates into `Prop` only), which takes Spec's motive level `0` in front of its levels
  (`padL`); `kv.iota` gives `whnfK` the recursor rules read from Spec's record, never from the kernel's `KRec.rules`.
* `buildK`: a plain block's record, computed from the kernel declaration, the definitions before it and Spec's own
  constant types. `recPinB` checks Spec's generated recursors against the kernel's, through `annNorm` on binder
  domains (the kernel strips the annotations of the raw stated type, Spec those of the image) and, when `rawSmall`
  reads the declaration as eliminating into `Prop` only, at motive level zero; Spec never takes the kernel's
  recursors as its record. `LetTyped`: every stated type with a `let` has a `TrK` image.
* `AdmitsK base E env rec`: the kernel log `E` is admitted, giving `env` and the block records `rec`. Every step's
  output is a function of `base` and the kernel's declarations (`specK_env_unique`). Spec_K's verdict on a log is
  `AcceptsK`: `AdmitsK` over some closed sub-base `coreEnvOf S`; K's statements fix `S` = all
  (`coreEnvOf_all`). The bounded functions (`whnfK`, `inferK`, `trGo`, the builders) take a fuel `n` that every step
  binds existentially; once one returns a result, more fuel returns the same result (`whnfK_mono`, `inferK_mono`,
  `buildE_mono`, `nestedE_mono`). The plain step requires the kernel's route test (`notNested`: the kernel's
  `is_nested_inductive_app` holds of no subterm of a constructor type below its parameters); the nested step
  requires it false and `aux ≠ []`, and computes its record (`nestedE`): the user declaration read from the
  kernel's (`udOfK`), the kernel's own replacement (`elimK`), the translated block by `buildK`, the translation
  handed to Spec (`trOfK`) and the families (`familiesForK`); `nestedPin` checks the restored recursors against the
  kernel's, and the auxiliary types' levels are read off those recursors (`recOvK`).

Agreement with the kernel is shown by rows, not by prose here: for each input the kernel's verdict is printed by
`Environment.addDecl` and Spec_K's is stated beside it. Divergences are registered in `Checks/SpecKGaps.lean` (rows
G1 to G43 and G-ALG), a module nothing imports so that editing a row rebuilds nothing downstream. A forward row
(Spec_K admits more than the kernel) is a record; a reverse row (Spec_K refuses what the kernel accepts) with a
population above 0 in Init and Mathlib blocks closure. A row refused by design stays with its reason: non-core axioms,
unsafe and partial definitions, and an axiom named as a core axiom whose type reads a group the log bound itself
(`propext` stated over a user `Iff`; the kernel checks only that the type is a sort).

Coupling: `Admits.quot` over the log's own `Eq` (the identity model) is sound because Spec has no axiom step over a
quotient a step added. Any change that admits an axiom over a quotient `Admits.quot` added must first move the
quotient's model to the canonical one.

A string literal's image is the kernel's own expansion, `String.ofList (List.cons.{0} Char (Char.ofNat (lit c)) ...)`
with each `lit c` through `natB` (`strB`, `TrK.litStr`), so every rule that reads a literal only through its
expansion holds for the image by congruence (`strB_defeq_strU`, `strB_hasType`).
-/

namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested Soulgem.BlockSem Soulgem.BlockModel ConLeche
  ConLeche.SetTheory

universe u

/-! ## Substitution on kernel terms (for `let`; Lean's `Expr.instantiate1` is an extern, so Spec_K has its own) -/

/-- Shift the loose bound variables of `e` at or above `k` up by `n`. -/
def liftE (n : Nat) : Expr → (k : Nat := 0) → Expr
  | .bvar i, k => .bvar (if i < k then i else i + n)
  | .app f a, k => .app (liftE n f k) (liftE n a k)
  | .lam x t b bi, k => .lam x (liftE n t k) (liftE n b (k + 1)) bi
  | .forallE x t b bi, k => .forallE x (liftE n t k) (liftE n b (k + 1)) bi
  | .letE x t v b nd, k => .letE x (liftE n t k) (liftE n v k) (liftE n b (k + 1)) nd
  | .mdata d e, k => .mdata d (liftE n e k)
  | .proj s i e, k => .proj s i (liftE n e k)
  | e, _ => e

/-- `body[k := v]`: replace bound variable `k` by `v` and lower the variables above it. -/
def instE (body v : Expr) : (k : Nat := 0) → Expr :=
  go body
where
  go : Expr → Nat → Expr
    | .bvar i, k => if i < k then .bvar i else if i = k then liftE k v else .bvar (i - 1)
    | .app f a, k => .app (go f k) (go a k)
    | .lam x t b bi, k => .lam x (go t k) (go b (k + 1)) bi
    | .forallE x t b bi, k => .forallE x (go t k) (go b (k + 1)) bi
    | .letE x t w b nd, k => .letE x (go t k) (go w k) (go b (k + 1)) nd
    | .mdata d e, k => .mdata d (go e k)
    | .proj s i e, k => .proj s i (go e k)
    | e, _ => e

/-! ## Projection sites and images -/

inductive PSite where
  | block (b : SBlock) (c : SCtor)
  | iff
  | nonempty

def _root_.Soulgem.Spec.SBlock.piCtor? (kp : Soulgem.Spec.KProfile) (b : SBlock) (j : Nat) : Option SCtor :=
  (b.smallCtor? kp j).filter fun c => c.fields.any fun f => !f.sort.isAlwaysZero

def siteOfBlock (kp : Soulgem.Spec.KProfile) (S : Name) (r : RBlock) : Option PSite :=
  if r.tr.types.isEmpty && r.tr.aux.isEmpty && (r.b.piCtor? kp 0).isNone then
    match r.b.types with
    | [t] =>
      if t.name == S && t.indices.isEmpty then
        match t.ctors with
        | [c] =>
          if c.fields.all (fun f => f.cert matches .plain _ && !mentions r.b.names f.ty) then some (.block r.b c)
          else none
        | _ => none
      else none
    | _ => none
  else none

def siteOf (kp : Soulgem.Spec.KProfile) (core : Name → Bool) (rec : List RBlock) (S : Name) : Option PSite :=
  if core `Iff && S == `Iff then some .iff
  else if core `Nonempty && S == `Nonempty then some .nonempty
  else rec.findSome? (siteOfBlock kp S)

/-- A site whose images are admitted only as proofs: a block without an eta constructor, `Iff`, `Nonempty`. -/
def PSite.needsProof (kp : Soulgem.Spec.KProfile) : PSite → Bool
  | .block b _ => (b.etaCtor? kp).isNone
  | .iff => true
  | .nonempty => true

def PSite.ctorName : PSite → Name
  | .block _ c => c.name
  | .iff => `Iff.intro
  | .nonempty => `Nonempty.intro

def PSite.nparams : PSite → Nat
  | .block b _ => b.nparams
  | .iff => 2
  | .nonempty => 1

def PSite.nfields : PSite → Nat
  | .block _ c => c.fields.length
  | .iff => 2
  | .nonempty => 1

def PSite.uvars : PSite → Nat
  | .block b _ => b.uvars
  | .iff => 0
  | .nonempty => 1

/-- The binders a projection is read under: the parameters, then the major `x : S params`. -/
def PSite.tel : PSite → List VExpr
  | .block b _ => b.params ++ [appN (.const (b.types[0]!).name (ownLevels b.uvars)) (vars b.nparams 0 b.nparams)]
  | .iff => [.sort .zero, .sort .zero, .app (.app (.const `Iff []) (.bvar 1)) (.bvar 0)]
  | .nonempty => [.sort (.param 0), .app (.const `Nonempty [.param 0]) (.bvar 0)]

def PSite.body (kp : Soulgem.Spec.KProfile) : PSite → Nat → VExpr
  | .block b c, i => b.projV kp c (b.nparams + 1) (var (b.nparams + 1) b.nparams) i
  | .iff, i =>
    let iffAB : VExpr := .app (.app (.const `Iff []) (.bvar 2)) (.bvar 1)
    let motive : VExpr := .lam iffAB (if i = 0 then .forallE (.bvar 3) (.bvar 3) else .forallE (.bvar 2) (.bvar 4))
    let minor : VExpr := .lam (.forallE (.bvar 2) (.bvar 2)) (.lam (.forallE (.bvar 2) (.bvar 4)) (.bvar (1 - i)))
    appN (.const `Iff.rec [.zero]) [.bvar 2, .bvar 1, motive, minor, .bvar 0]
  | .nonempty, _ =>
    appN (.const `Nonempty.rec [.param 0])
      [.bvar 1, .lam (.app (.const `Nonempty [.param 0]) (.bvar 1)) (.bvar 2), .lam (.bvar 1) (.bvar 0), .bvar 0]

/-- The projection function: `body` closed over `tel`. -/
def PSite.fn (kp : Soulgem.Spec.KProfile) (st : PSite) (i : Nat) : VExpr := Spec.lamTel st.tel (st.body kp i)

/-- `f as` with its leading lambdas contracted by substitution. -/
def appBeta : VExpr → List VExpr → VExpr
  | .lam _ b, a :: as => appBeta (b.inst a) as
  | f, as => appN f as

def projImage (kp : Soulgem.Spec.KProfile) (st : PSite) (i : Nat) (ls : List VLevel) (ps : List VExpr) (e : VExpr) : VExpr :=
  appBeta ((st.fn kp i).instL ls) (ps ++ [e])

/-! ## Member sites

A projection on member `j` of a plain record that step 1 gives no site (a recursive field, an index, a mutual
member) is read through member `j`'s recursor, as step 1's `projV`, with the induction-hypothesis binders of the
recursive minors and the major read at its indices. The kernel's `infer_proj` (type_checker.cpp 247-292) has no
`is_rec` or index test. -/

def _root_.Soulgem.Spec.SBlock.ihTel (b : SBlock) (motive : Nat → VExpr) (c : SCtor) (d : Nat) : List VExpr :=
  let n := b.nparams
  let nf := c.fields.length
  let R := c.recFields
  (List.range R.length).map fun r =>
    let (a, xs, k, idx) := R[r]!
    let E := d + nf + r
    let nx := xs.length
    let xsP := (List.range nx).map fun e => consumeAnn (place (n + a + e) (b.σ2 a d E) (E + e) xs[e]!)
    let d' := E + nx
    let idxP := idx.map fun t => place (n + a + nx) (b.σ2 a d E) d' t
    Spec.forallTel xsP (.app (appN ((motive k).liftN (d' - d)) idxP) (appN (var d' (d + a)) (vars d' E nx)))

def _root_.Soulgem.Spec.SBlock.projVR (kp : Soulgem.Spec.KProfile) (b : SBlock) (j : Nat) (c : SCtor) (d : Nat) (is : List VExpr) (y : VExpr)
    (i : Nat) : VExpr :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let f := c.fields[i]!
  let Ij := b.types[j]!
  let m := Ij.indices.length
  let T := if !c.fieldDep i then b.place' (n + i) d d f.ty
    else Spec.subst (fun k => if h : k < i then
        have : i - 1 - k < i := by omega
        projVR kp b j c d is y (i - 1 - k)
      else var d (n - 1 - (k - i))) f.ty
  let F := if !c.fieldDep i then b.place' (n + i) d (d + m + 1) f.ty
    else Spec.subst (fun k => if h : k < i then
        have : i - 1 - k < i := by omega
        projVR kp b j c (d + m + 1) (vars (d + m + 1) d m) (var (d + m + 1) (d + m)) (i - 1 - k)
      else var (d + m + 1) (n - 1 - (k - i))) f.ty
  let idxJ := (List.range m).map fun a => b.place' (n + a) d (d + a) Ij.indices[a]!
  let majJ := appN (.const Ij.name own) (vars (d + m) 0 n ++ vars (d + m) d m)
  let motive (k : Nat) : VExpr := if k = j then Spec.lamTel (idxJ ++ [majJ]) F else b.dummyMotive k d T
  let minor (k : Nat) (c' : SCtor) : VExpr :=
    let ihs := b.ihTel motive c' d
    if k = j then Spec.lamTel (b.etaFields c d ++ b.ihTel motive c d)
      (var (d + c.fields.length + (b.ihTel motive c d).length) (d + i))
    else Spec.lamTel (b.etaFields c' d ++ ihs) (.lam (T.liftN (c'.fields.length + ihs.length)) (.bvar 0))
  appN (.const (b.recName j) (if b.largeK kp then f.sort :: own else own))
    (vars d 0 n ++ (List.range b.ntypes).map motive ++
      (List.range b.ntypes).flatMap (fun k => (b.types[k]!).ctors.map (minor k)) ++ is ++ [y])
termination_by i

structure MSite where
  r : RBlock
  j : Nat
  c : SCtor

def msiteOfBlock (kp : Soulgem.Spec.KProfile) (S : Name) (r : RBlock) : Option MSite :=
  if (siteOfBlock kp S r).isSome then none else
  match (List.range r.nuser).find? (fun j => (r.b.types[j]?.map (·.name)) == some S) with
  | some j => match r.b.types[j]? with
    | some t => match t.ctors with
      | [c] => if (r.b.piCtor? kp j).isSome then none else some ⟨r, j, c⟩
      | _ => none
    | none => none
  | none => none

def piSiteOfBlock (kp : Soulgem.Spec.KProfile) (S : Name) (r : RBlock) : Option MSite :=
  match (List.range r.nuser).find? (fun j => (r.b.types[j]?.map (·.name)) == some S) with
  | some j => (r.b.piCtor? kp j).map fun c => ⟨r, j, c⟩
  | none => none

/-- `S`'s site: `siteOf` first, else the first record with a member site. -/
def siteOfAll (kp : Soulgem.Spec.KProfile) (core : Name → Bool) (rec : List RBlock) (S : Name) : Option (PSite ⊕ MSite) :=
  match siteOf kp core rec S with
  | some st => some (.inl st)
  | none => (rec.findSome? (msiteOfBlock kp S)).map .inr

def MSite.nparams (s : MSite) : Nat := s.r.b.nparams
def MSite.nidx (s : MSite) : Nat := (s.r.b.types[s.j]!).indices.length
def MSite.nfields (s : MSite) : Nat := s.c.fields.length
def MSite.uvars (s : MSite) : Nat := s.r.b.uvars

def piSiteOf (kp : Soulgem.Spec.KProfile) (core : Name → Bool) (rec : List RBlock) (S : Name) : Option MSite :=
  if (siteOfAll kp core rec S).isSome then none else rec.findSome? (piSiteOfBlock kp S)

def MSite.needsProof (kp : Soulgem.Spec.KProfile) (s : MSite) : Bool := !s.r.b.largeK kp

def MSite.tel (s : MSite) : List VExpr :=
  let b := s.r.b
  let n := b.nparams
  let Ij := b.types[s.j]!
  let m := Ij.indices.length
  b.params ++ (List.range m).map (fun a => b.place' (n + a) n (n + a) Ij.indices[a]!) ++
    [appN (.const Ij.name (ownLevels b.uvars)) (vars (n + m) 0 n ++ vars (n + m) n m)]

/-- Field `i` of the major under `tel`. -/
def MSite.body (kp : Soulgem.Spec.KProfile) (s : MSite) (i : Nat) : VExpr :=
  let D := s.nparams + s.nidx + 1
  s.r.b.projVR kp s.j s.c D (vars D s.nparams s.nidx) (var D (s.nparams + s.nidx)) i

def restoreR (r : RBlock) (e : VExpr) : VExpr :=
  if r.tr.aux.isEmpty then e else r.tr.restore (auxRecTable r.b r.nuser) r.b.nparams e

def MSite.fn (kp : Soulgem.Spec.KProfile) (s : MSite) (i : Nat) : VExpr := restoreR s.r (Spec.lamTel s.tel (s.body kp i))

theorem MSite.fn_plain (kp : Soulgem.Spec.KProfile) (s : MSite) (i : Nat) (hpl : s.r.tr.aux = []) :
    s.fn kp i = Spec.lamTel s.tel (s.body kp i) := by
  simp [MSite.fn, restoreR, hpl]

/-- The image of field `i` of a major with image `e` of type `I_j ls ps is`. -/
def mImage (kp : Soulgem.Spec.KProfile) (s : MSite) (i : Nat) (ls : List VLevel) (ps is : List VExpr) (e : VExpr) : VExpr :=
  appBeta ((s.fn kp i).instL ls) (ps ++ is ++ [e])

def siteInfo (kp : Soulgem.Spec.KProfile) (core : Name → Bool) (rec : List RBlock) (S : Name) : Option (Name × Nat × Nat) :=
  match siteOfAll kp core rec S with
  | some (.inl st) => some (st.ctorName, st.nparams, 0)
  | some (.inr s) => some (s.c.name, s.nparams, s.nidx)
  | none => (piSiteOf kp core rec S).map fun s => (s.c.name, s.nparams, s.nidx)

/-- Head and arguments of a Spec application, arguments in order. -/
def spineV : VExpr → VExpr × List VExpr
  | .app f a => let p := spineV f; (p.1, p.2 ++ [a])
  | e => (e, [])

def levelEqK : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEqK a b
  | .max a b, .max c d => levelEqK a c && levelEqK b d
  | .imax a b, .imax c d => levelEqK a c && levelEqK b d
  | .param a, .param b => a == b
  | .mvar a, .mvar b => a.name == b.name
  | _, _ => false

/-- `levelEqK` on lists, pointwise with equal lengths. -/
def levelsEqK : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEqK a b && levelsEqK as bs
  | _, _ => false

/-- `is_explicit` (level.cpp 52-62) with `get_depth`: `succ^k zero` gives `k`. -/
def explicitDepthK : Level → Option Nat
  | .zero => some 0
  | .succ l => (explicitDepthK l).map (· + 1)
  | _ => none

/-- `to_offset` (level.cpp 65-72): `succ^k l` with `l` not a successor, as `(l, k)`. -/
def toOffsetK : Level → Level × Nat
  | .succ l => let (b, k) := toOffsetK l; (b, k + 1)
  | l => (l, 0)

/-- `is_not_zero` (level.cpp 149-160). -/
def isNotZeroK : Level → Bool
  | .succ _ => true
  | .max a b => isNotZeroK a || isNotZeroK b
  | .imax _ b => isNotZeroK b
  | _ => false

/-- `l` is `max a b` with `x` equal to `a` or `b`. -/
def maxHasK (l x : Level) : Bool :=
  match l with
  | .max a b => levelEqK a x || levelEqK b x
  | _ => false

/-- `mk_max` (level.cpp 74-97), case for case. -/
def mkMaxK (l1 l2 : Level) : Level :=
  match explicitDepthK l1, explicitDepthK l2 with
  | some d1, some d2 => if d1 ≥ d2 then l1 else l2
  | _, _ =>
    if levelEqK l1 l2 then l1
    else if levelEqK l1 .zero then l2
    else if levelEqK l2 .zero then l1
    else if maxHasK l2 l1 then l2
    else if maxHasK l1 l2 then l1
    else if levelEqK (toOffsetK l1).1 (toOffsetK l2).1 then
      (if (toOffsetK l1).2 > (toOffsetK l2).2 then l1 else l2)
    else .max l1 l2

/-- `mk_imax` (level.cpp 105-116), case for case (`is_one` is `succ zero`). -/
def mkIMaxK (l1 l2 : Level) : Level :=
  if isNotZeroK l2 then mkMaxK l1 l2
  else if levelEqK l2 .zero then l2
  else if levelEqK l1 .zero || levelEqK l1 (.succ .zero) then l2
  else if levelEqK l1 l2 then l1
  else .imax l1 l2

def instL (ps : List Name) (us : List Level) : Level → Level
  | .succ l => .succ (instL ps us l)
  | .max a b =>
    let a' := instL ps us a
    let b' := instL ps us b
    if levelEqK a' a && levelEqK b' b then .max a b else mkMaxK a' b'
  | .imax a b =>
    let a' := instL ps us a
    let b' := instL ps us b
    if levelEqK a' a && levelEqK b' b then .imax a b else mkIMaxK a' b'
  | .param n => ((ps.zip us).find? (·.1 == n)).elim (.param n) (·.2)
  | l => l

/-- Universe instantiation on kernel terms. -/
def instLE (ps : List Name) (us : List Level) : Expr → Expr
  | .sort u => .sort (instL ps us u)
  | .const c vs => .const c (vs.map (instL ps us))
  | .app f a => .app (instLE ps us f) (instLE ps us a)
  | .lam x t b bi => .lam x (instLE ps us t) (instLE ps us b) bi
  | .forallE x t b bi => .forallE x (instLE ps us t) (instLE ps us b) bi
  | .letE x t v b nd => .letE x (instLE ps us t) (instLE ps us v) (instLE ps us b) nd
  | .mdata d e => .mdata d (instLE ps us e)
  | .proj s i e => .proj s i (instLE ps us e)
  | e => e

/-- Head and arguments of an application, arguments in order. -/
def spine : Expr → Expr × List Expr
  | .app f a => let p := spine f; (p.1, p.2 ++ [a])
  | e => (e, [])

/-- `f as` with leading beta redexes contracted. -/
def betaE : Expr → List Expr → Expr
  | .lam _ _ b _, a :: as => betaE (instE b a) as
  | f, as => as.foldl .app f

def pinFuel : Nat := 256

/-! ## The kernel's input (7.R): declarations with the recursors the kernel generated -/

structure KRec where
  name : Name
  lps : List Name
  type : Expr
  rules : List (Name × Nat × Expr)

structure KDecl where
  decl : Declaration
  recs : List KRec := []

/-- The export's kernel rules and each inductive type's stated `hasLargeElim`, read only under `statedFlags`. -/
structure KMode where
  prof : Soulgem.Spec.KProfile
  largeElim : Name → Bool

def KMode.k436 : KMode := ⟨.k436, fun _ => true⟩

/-- The kernel stores iota rules for the recursors of the block whose first type is `n` (inductive.cpp `mk_rec_rules`). -/
def KMode.ruled (m : KMode) (n : Name) : Bool := !m.prof.statedFlags || m.largeElim n

theorem KMode.ruled_k436 (n : Name) : KMode.k436.ruled n = true := rfl

/-- The names `KMode.ruled` is read at: each inductive declaration's first type. -/
def KMode.heads (E : List KDecl) : List Name :=
  E.filterMap fun k => match k.decl with
    | .inductDecl _ _ tys _ => some ((tys.head?.map (·.name)).getD .anonymous)
    | _ => none

/-- `hasLargeElim` as the log's kernel recursors show it: the head's recursor takes a motive universe. -/
def KMode.ofLog (p : Soulgem.Spec.KProfile) (E : List KDecl) : KMode :=
  ⟨p, fun n => (E.findSome? fun k => match k.decl with
    | .inductDecl lps _ tys _ =>
      if (tys.head?.map (·.name)).getD .anonymous == n then
        some (k.recs.any fun r => r.name == .str n "rec" && r.lps.length == lps.length + 1)
      else none
    | _ => none).getD true⟩

def KMode.AgreesOn (m : KMode) (E : List KDecl) : Bool :=
  (KMode.heads E).all fun n => m.largeElim n == (KMode.ofLog m.prof E).largeElim n

/-- `m` and `m'` read the same profile and the same `ruled` at the heads of `E`. -/
def KMode.Agree (m m' : KMode) (E : List KDecl) : Prop :=
  m.prof = m'.prof ∧ ∀ n ∈ KMode.heads E, m.ruled n = m'.ruled n

/-! ### The reserved-name escape

Spec reserves the names `litName s` (root component `_lit`, Spec/Lit.lean) for string literals. Spec_K reads a kernel
log `E` as `escE E`: `escLit` gives a name whose root component is a string starting with `_lit` one more `_` after
those four characters (`_lit.x` to `_lit_.x`, `_litx` to `_lit_x`) and fixes every other name (`escLit_of_root`).
`escK` applies it to every name a kernel declaration carries. Every Spec_K function compares escaped names with
escaped names, and no escaped name is reserved (`isLitName_escLit`), so `AdmitsK`'s reservation premises hold on
`escE E`. `escLit` is applied once: it is not idempotent, no Spec_K function unescapes, and `unescLit` is its left
inverse (`unescLit_escLit`). -/

/-- The root string's escape: one more `_` after a leading `_lit`. -/
def escRootStr (s : String) : String :=
  match s.toList with
  | '_' :: 'l' :: 'i' :: 't' :: r => String.ofList ('_' :: 'l' :: 'i' :: 't' :: '_' :: r)
  | _ => s

def unescRootStr (s : String) : String :=
  match s.toList with
  | '_' :: 'l' :: 'i' :: 't' :: '_' :: r => String.ofList ('_' :: 'l' :: 'i' :: 't' :: r)
  | _ => s

/-- The root component is a string starting with `_lit`. -/
def rootStartsLit : Name → Bool
  | .anonymous => false
  | .str p s => if p.isAnonymous then (match s.toList with | '_' :: 'l' :: 'i' :: 't' :: _ => true | _ => false)
      else rootStartsLit p
  | .num p _ => rootStartsLit p

def escLit : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (escLit p) (if p.isAnonymous then escRootStr s else s)
  | .num p k => .num (escLit p) k

def unescLit : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (unescLit p) (if p.isAnonymous then unescRootStr s else s)
  | .num p k => .num (unescLit p) k

/-- `escLit` on every constant and projection name of a kernel term. -/
def escExpr : Expr → Expr
  | .const c us => .const (escLit c) us
  | .app f a => .app (escExpr f) (escExpr a)
  | .lam x t b bi => .lam x (escExpr t) (escExpr b) bi
  | .forallE x t b bi => .forallE x (escExpr t) (escExpr b) bi
  | .letE x t v b nd => .letE x (escExpr t) (escExpr v) (escExpr b) nd
  | .mdata d e => .mdata d (escExpr e)
  | .proj S i e => .proj (escLit S) i (escExpr e)
  | e => e

def escDefn (v : DefinitionVal) : DefinitionVal :=
  { v with name := escLit v.name, type := escExpr v.type, value := escExpr v.value, all := v.all.map escLit }

def escDecl : Declaration → Declaration
  | .axiomDecl v => .axiomDecl { v with name := escLit v.name, type := escExpr v.type }
  | .defnDecl v => .defnDecl (escDefn v)
  | .thmDecl v =>
    .thmDecl { v with name := escLit v.name, type := escExpr v.type, value := escExpr v.value, all := v.all.map escLit }
  | .opaqueDecl v =>
    .opaqueDecl { v with name := escLit v.name, type := escExpr v.type, value := escExpr v.value, all := v.all.map escLit }
  | .quotDecl => .quotDecl
  | .mutualDefnDecl vs => .mutualDefnDecl (vs.map escDefn)
  | .inductDecl lps nps tys u => .inductDecl lps nps (tys.map fun t =>
      { t with
        name := escLit t.name, type := escExpr t.type,
        ctors := t.ctors.map fun c => { name := escLit c.name, type := escExpr c.type } }) u

def escK (k : KDecl) : KDecl :=
  { decl := escDecl k.decl,
    recs := k.recs.map fun r => { name := escLit r.name, lps := r.lps, type := escExpr r.type,
                                  rules := r.rules.map fun (c, nf, rhs) => (escLit c, nf, escExpr rhs) } }

/-- The log Spec_K reads: the export with every name escaped, once. -/
def escE (E : List KDecl) : List KDecl := E.map escK

def defValOf (E : List KDecl) (c : Name) : Option (List Name × Expr) :=
  (E.map KDecl.decl).foldl (fun acc d => match d with
    | .defnDecl v => if v.name = c then some (v.levelParams, v.value) else acc
    | .thmDecl v => if v.name = c then some (v.levelParams, v.value) else acc
    | _ => acc) none

def quotTypes : List (Name × List Name × Expr) :=
  let u : Level := .param `u
  let v : Level := .param `v
  let pi (n : Name) (t b : Expr) (bi : BinderInfo := .default) : Expr := .forallE n t b bi
  let rel (k : Nat) : Expr := pi `a (.bvar k) (pi `a (.bvar (k + 1)) (.sort .zero))
  let quot (a r : Nat) : Expr := .app (.app (.const ``Quot [u]) (.bvar a)) (.bvar r)
  [(``Quot, [`u], pi `α (.sort u) (pi `r (rel 0) (.sort u)) .implicit),
   (``Quot.mk, [`u], pi `α (.sort u) (pi `r (rel 0) (pi `a (.bvar 1) (quot 2 1))) .implicit),
   (``Quot.lift, [`u, `v],
    pi `α (.sort u) (bi := .implicit) <| pi `r (rel 0) (bi := .implicit) <| pi `β (.sort v) (bi := .implicit) <|
    pi `f (pi `a (.bvar 2) (.bvar 1)) <|
    pi `h (pi `a (.bvar 3) <| pi `b (.bvar 4) <| pi `x (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)) <|
      .app (.app (.app (.const ``Eq [v]) (.bvar 4)) (.app (.bvar 3) (.bvar 2))) (.app (.bvar 3) (.bvar 1))) <|
    pi `q (quot 4 3) (.bvar 3)),
   (``Quot.ind, [`u],
    pi `α (.sort u) (bi := .implicit) <| pi `r (rel 0) (bi := .implicit) <|
    pi `β (pi `q (quot 1 0) (.sort .zero)) (bi := .implicit) <|
    pi `mk (pi `a (.bvar 2) (.app (.bvar 1) (.app (.app (.app (.const ``Quot.mk [u]) (.bvar 3)) (.bvar 2))
      (.bvar 0)))) <|
    pi `q (quot 3 2) (.app (.bvar 2) (.bvar 0)))]

/-- A Spec level as a kernel level, parameter `i` named `_u.i` (for `typeOfEnvV`). -/
def toLevelK : VLevel → Level
  | .zero => .zero
  | .succ l => .succ (toLevelK l)
  | .max a b => .max (toLevelK a) (toLevelK b)
  | .imax a b => .imax (toLevelK a) (toLevelK b)
  | .param i => .param (.num `_u i)

/-- A recursor's name, `T.rec`. -/
def isRecName : Name → Bool
  | .str _ "rec" => true
  | _ => false

def padL {α : Type} (small : Name → Bool) (c : Name) (z : α) (us : List α) : List α :=
  if small c && isRecName c then z :: us else us

theorem padL_of_not_rec {α : Type} (small : Name → Bool) {c : Name} (h : isRecName c = false) (z : α)
    (us : List α) : padL small c z us = us := by simp [padL, h]

def unpadV (small : Name → Bool) (c : Name) : List VLevel → List VLevel
  | .zero :: us => if small c && isRecName c then us else .zero :: us
  | us => us

/-! ## Stand-in constants

A stand-in is a constant under a reserved root that stands for a kernel form: a string literal, a literal's proof
slot, a small member's hidden projection. One table lists the families; the read-back (`litC?`, `piDecode?`,
`toExprK`), `Transfer.IsLitStep` and the escape lemmas (Escape.lean) are derived from it, so a new family is a new
row with its read-back kind, and `ReadBack`'s matches are exhaustive. -/

/-- What a stand-in constant reads back as. -/
inductive ReadBack where
  | strLit
  | proj
  | none
  deriving DecidableEq

structure StandIn where
  root : String
  readBack : ReadBack
  litStep : Bool

def standIns : List StandIn :=
  [⟨"_lit", .strLit, true⟩, ⟨"_litq", .strLit, true⟩, ⟨"_litv", .strLit, true⟩, ⟨"_litp", .none, true⟩,
   ⟨"_litj", .proj, false⟩]

def standInOf? (r : String) : Option StandIn := standIns.find? (·.root == r)

/-- A name's first component (`Escape.lean`'s lemmas read it). -/
def rootComp : Name → Option String
  | .anonymous => none
  | .str .anonymous s => some s
  | .str p _ => rootComp p
  | .num p _ => rootComp p

/-- The string a stand-in constant reads back as: a `strLit` family's constant `root.s` at no levels. -/
def litC? (c : Name) (us : List VLevel) : Option String :=
  match us, c with
  | [], .str (.str .anonymous r) s => match standInOf? r with
    | some f => match f.readBack with
      | .strLit => some s
      | .proj => none
      | .none => none
    | none => none
  | _, _ => none

def prefixRoot (r : String) : Name → Name
  | .anonymous => .str .anonymous r
  | .str p s => .str (prefixRoot r p) s
  | .num p k => .num (prefixRoot r p) k

def unprefixRoot : Name → Name
  | .anonymous => .anonymous
  | .str .anonymous _ => .anonymous
  | .str (.str p t) s => .str (unprefixRoot (.str p t)) s
  | .str (.num p k) s => .str (unprefixRoot (.num p k)) s
  | .num p k => .num (unprefixRoot p) k

def piName (I : Name) (k i : Nat) : Name := .num (.num (prefixRoot "_litj" I) k) i

/-- `(I, k, i)` of a name in a `proj` family. -/
def piDecode? : Name → Option (Name × Nat × Nat)
  | .num (.num J k) i =>
    match rootComp J with
    | some r => match standInOf? r with
      | some f => match f.readBack with
        | .proj => some (unprefixRoot J, k, i)
        | .strLit => none
        | .none => none
      | none => none
    | none => none
  | _ => none

/-- A term's head constant and its argument count. -/
def constArity? : VExpr → Option (Name × Nat)
  | .const c _ => some (c, 0)
  | .app f _ => (constArity? f).map fun p => (p.1, p.2 + 1)
  | _ => none

/-- `f` is a π constant applied to exactly its `k` parameters and indices, so `.app f a` is a full π application. -/
def piHead? (f : VExpr) : Option (Name × Nat) :=
  match constArity? f with
  | some (c, n) => match piDecode? c with
    | some (I, k, i) => if n = k then some (I, i) else none
    | none => none
  | none => none

def toExprK (small : Name → Bool) : VExpr → Expr
  | .bvar i => .bvar i
  | .sort u => .sort (toLevelK u)
  | .const c us => match litC? c us with
    | some s => .lit (.strVal s)
    | none => .const c ((unpadV small c us).map toLevelK)
  | .app f a => match piHead? f with
    | some (I, i) => .proj I i (toExprK small a)
    | none => .app (toExprK small f) (toExprK small a)
  | .lam t b => .lam `_ (toExprK small t) (toExprK small b) .default
  | .forallE t b => .forallE `_ (toExprK small t) (toExprK small b) .default

def piNames (r : RBlock) (j : Nat) (i : Nat) : Name :=
  piName (r.b.types[j]!).name (r.b.nparams + (r.b.types[j]!).indices.length) i

/-- The image of field `i` of a major with image `e` of type `I_j ls ps is` at a π site: `πᵢ ps is e`. -/
def piImage (s : MSite) (i : Nat) (ls : List VLevel) (args : List VExpr) (e : VExpr) : VExpr :=
  appN (.const (piNames s.r s.j i) ls) (args ++ [e])

def typeOfEnvV (small : Name → Bool) (env : VEnv) (c : Name) : Option (List Name × Expr) :=
  (env.constants c).map fun ci => ((List.range ci.uvars).map (.num `_u ·), toExprK small ci.type)

structure IotaK where
  lps : List Name
  nparams : Nat
  npre : Nat
  nidx : Nat
  rules : List (Name × Nat × Expr)
  indName : Name
  isK : Bool
  structLike : Bool

structure RecView where
  small : Name → Bool
  iota : Name → Option IotaK
  ctor : Name → Option Nat
  core : Name → Bool
  quotOn : Bool

/-- No block read: nothing padded, no iota, no constructor. -/
def RecView.empty : RecView := ⟨fun _ => false, fun _ => none, fun _ => none, fun _ => true, true⟩

variable {kv : RecView} {small : Name → Bool}

/-! ## The canonical record: `buildK`, a function of the declaration

Its recursors are compared with the kernel's by `recPinB`. -/

/-! ### The literal image: binary through Nat's own recursor, so Spec_K's -/

def strB (s : String) : VExpr :=
  let char : VExpr := .const ``Char []
  .app (.const ``String.ofList []) <| s.toList.foldr (init := .app (.const ``List.nil [.zero]) char) fun c e =>
    .app (.app (.app (.const ``List.cons [.zero]) char) (.app (.const ``Char.ofNat []) (natB c.toNat))) e

def litNameV (s : String) : Name := .str (.str .anonymous "_litv") s

def litRoot (has : Name → Bool) (s : String) : Name :=
  if has (litName s) then litName s
  else if has (litNameQ s) then litNameQ s
  else if has (litNameV s) then litNameV s
  else litName s

def litImage (has : Name → Bool) : Literal → VExpr
  | .natVal n => natB n
  | .strVal s => .const (litRoot has s) []
  | .byteArrayVal _ => .sort .zero

/-- The names of an environment, as `litImage` reads them. -/
def envHas (env : VEnv) (c : Name) : Bool := (env.constants c).isSome

def strG (f : Nat → VExpr) (s : String) : VExpr :=
  let char : VExpr := .const ``Char []
  .app (.const ``String.ofList []) <| s.toList.foldr (init := .app (.const ``List.nil [.zero]) char) fun c e =>
    .app (.app (.app (.const ``List.cons [.zero]) char) (.app (.const ``Char.ofNat []) (f c.toNat))) e
theorem strB_eq_strG (s : String) : strB s = strG natB s := rfl
/-- `Expr.strLitToConstructor`, each character `lit c` read as the unary chain `succ^c zero`. -/
def strU (s : String) : VExpr := strG (fun n => Nat.repeat natSuccV n natZeroV) s
def strCoreConsts : List (Name × VConstant) :=
  let tu : VExpr := .sort (.succ (.param 0))
  let lst (a : VExpr) : VExpr := .app (.const ``List [.param 0]) a
  let chr : VExpr := .const ``Char []
  [(``Char, ⟨0, .sort (.succ .zero)⟩),
   (``List, ⟨1, .forallE tu tu⟩),
   (``List.nil, ⟨1, .forallE tu (lst (.bvar 0))⟩),
   (``List.cons, ⟨1, .forallE tu (.forallE (.bvar 0) (.forallE (lst (.bvar 1)) (lst (.bvar 2))))⟩),
   (``String, ⟨0, .sort (.succ .zero)⟩),
   (``Char.ofNat, ⟨0, .forallE natTy chr⟩),
   (``String.ofList, ⟨0, .forallE (.app (.const ``List [.zero]) chr) strTy⟩)]
/-- `env` holds the seven constants at those types (the string analogue of 3b's `NatCore`). -/
def StrCore (env : VEnv) : Prop := ∀ p ∈ strCoreConsts, env.constants p.1 = some p.2

/-- `List.{0} Char`, the type of a string literal's character list. -/
def lstTy : VExpr := .app (.const ``List [.zero]) (.const ``Char [])

/-- The Nat block's record is admitted. -/
def NatRec (rec : List RBlock) : Prop := RBlock.plain natBlock ∈ rec

deriving instance DecidableEq for FieldCert, SField, SCtor, SType, SBlock, UType, Aux, Translated, RBlock
instance (rec : List RBlock) : Decidable (NatRec rec) := inferInstanceAs (Decidable (_ ∈ rec))

/-- `env` holds the Nat block as `SBlock.add` adds it (its constants and both iota rules). -/
def NatIn (kp : Soulgem.Spec.KProfile) (env : VEnv) : Prop := ∃ env₀ env₁, natBlock.add kp env₀ = some env₁ ∧ env₁ ≤ env

def _root_.Lean4Lean.VEnv.addClo (e : VEnv) (n : Name) (ci : VConstant) : VEnv :=
  { e with constants := fun m => if n = m then some ci else e.constants m }

/-- Route (c)'s table environment: only the constants a check names, over a base (checker reach's cost rung). -/
def tableEnv (base : VEnv) (tbl : List (Name × VConstant)) : VEnv :=
  ⟨fun n => match tbl.lookup n with | some c => some c | none => base.constants n, base.defeqs⟩

/-- A block's constants in `SBlock.add`'s order: types, constructors, recursors. -/
def _root_.Soulgem.Spec.SBlock.addedConsts (kp : Soulgem.Spec.KProfile) (b : SBlock) : List (Name × VConstant) :=
  b.types.map (fun t => (t.name, { uvars := b.uvars, type := t.type })) ++
  b.ctors.map (fun c => (c.name, { uvars := b.uvars, type := c.type })) ++
  (List.range b.ntypes).map (fun d => (b.recName d, { uvars := b.recUvars kp, type := b.recType kp d }))

/-- `SBlock.add`'s result written out: one `addClo` level per constant, then the iota rules. -/
def _root_.Soulgem.Spec.SBlock.addClo (kp : Soulgem.Spec.KProfile) (b : SBlock) (env : VEnv) : VEnv :=
  (List.range b.ntypes).foldl (fun e d =>
    (List.range (b.types[d]!).ctors.length).foldl (fun e q => e.addDefEq (b.iota kp d q)) e)
    ((b.addedConsts kp).foldl (fun e p => e.addClo p.1 p.2) env)

/-! Terms of the Nat block's recursor type and of the doubling step, named for the meaning proofs below. -/
def motTy (u : VLevel) : VExpr := .forallE natTy (.sort u)
def zeroMinorTy : VExpr := .app (.bvar 0) natZeroV
def succMinorTy : VExpr :=
  .forallE natTy (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (natSuccV (.bvar 1))))

def dblC : VExpr := .lam natTy natTy
def dblS : VExpr := .lam natTy (.lam natTy (natSuccV (natSuccV (.bvar 0))))

def levelAlwaysZero : Level → Bool
  | .zero => true
  | .max a b => levelAlwaysZero a && levelAlwaysZero b
  | .imax _ b => levelAlwaysZero b
  | _ => false

/-- `levelAlwaysZero` on a Spec level (a block record's `level`). -/
def vlevelAlwaysZero : VLevel → Bool
  | .zero => true
  | .max a b => vlevelAlwaysZero a && vlevelAlwaysZero b
  | .imax _ b => vlevelAlwaysZero b
  | _ => false

def quotMkPos (on : Bool) (c : Name) : Option Nat :=
  if on && c == ``Quot.lift then some 5 else if on && c == ``Quot.ind then some 4 else none

def kMajor (inf : List Expr → Expr → Option Expr) (w : Expr → Option Expr) (I : IotaK) (Γ : List Expr)
    (m : Expr) : Option (Option Expr) := do
  let T ← w (← inf Γ m)
  return match spine T with
  | (.const S ls, targs) =>
    if S == I.indName then I.rules.head?.map fun r => (targs.take I.nparams).foldl .app (.const r.1 ls) else none
  | _ => none

def etaMajor (inf : List Expr → Expr → Option Expr) (w : Expr → Option Expr) (I : IotaK) (Γ : List Expr)
    (m : Expr) : Option (Option Expr) :=
  match I.structLike, I.rules.head? with
  | true, some (cn, nf, _) =>
    if (match spine m with | (.const c _, _) => c != cn | _ => true) then do
      let T ← w (← inf Γ m)
      match spine T with
      | (.const S ls, targs) =>
        if S == I.indName then do
          let s ← w (← inf Γ T)
          return match s with
          | .sort l => if levelAlwaysZero l then none else
            some ((List.range nf).foldl (fun acc i => .app acc (.proj S i m))
              ((targs.take I.nparams).foldl .app (.const cn ls)))
          | _ => none
        else some none
      | _ => some none
    else some none
  | _, _ => some none

def whnfS (look : Name → Option (List Name × Expr)) (kv : RecView) (inf : List Expr → Expr → Option Expr) :
    Nat → List Expr → Expr → Option Expr
  | 0, _, _ => none
  | n + 1, Γ, .mdata _ e => whnfS look kv inf n Γ e
  | n + 1, Γ, .letE _ _ v b _ => whnfS look kv inf n Γ (instE b v)
  | n + 1, Γ, e => match spine e with
    | (.const c us, as) => match look c with
      | some p => whnfS look kv inf n Γ (betaE (instLE p.1 us p.2) as)
      | none => match quotMkPos kv.quotOn c with
        | some k => match as[k]?, as[3]? with
          | some q, some f => do
            let q' ← whnfS look kv inf n Γ q
            match spine q' with
            | (.const cn _, [_, _, a]) =>
              if cn == ``Quot.mk then whnfS look kv inf n Γ ((as.drop (k + 1)).foldl .app (.app f a)) else some e
            | _ => some e
          | _, _ => some e
        | none => match kv.iota c with
          | none => some e
          | some I => match as[I.npre + I.nidx]? with
            | none => some e
            | some m => do
              let m1 ← if I.isK then (kMajor inf (fun x => whnfS look kv inf n Γ x) I Γ m).map (·.getD m) else some m
              let m' ← whnfS look kv inf n Γ m1
              let m'' ← match m' with
                | .lit (.strVal s) => whnfS look kv inf n Γ (Literal.strVal s).toConstructor
                | .lit l => some l.toConstructor
                | _ => (etaMajor inf (fun x => whnfS look kv inf n Γ x) I Γ m').map (·.getD m')
              match spine m'' with
              | (.const cn _, margs) => match I.rules.find? (·.1 == cn) with
                | some (_, nf, rhs) =>
                  if margs.length == I.nparams + nf then
                    whnfS look kv inf n Γ (betaE (instLE I.lps us rhs)
                      (as.take I.npre ++ margs.drop I.nparams ++ as.drop (I.npre + I.nidx + 1)))
                  else some e
                | none => some e
              | _ => some e
    | (h@(.lam ..), as@(_ :: _)) => whnfS look kv inf n Γ (betaE h as)
    | (.mdata _ h, as) => whnfS look kv inf n Γ (as.foldl .app h)
    | (.letE _ _ v b _, as@(_ :: _)) => whnfS look kv inf n Γ (as.foldl .app (instE b v))
    | (.proj _ i m, as) => do
      let m' ← whnfS look kv inf n Γ m
      let c ← match m' with
        | .lit (.strVal s) => whnfS look kv inf n Γ (Literal.strVal s).toConstructor
        | x => some x
      match spine c with
      | (.const cn _, margs) => match kv.ctor cn with
        | some np => match margs[np + i]? with
          | some f => whnfS look kv inf n Γ (as.foldl .app f)
          | none => some e
        | none => some e
      | _ => some e
    | _ => some e

/-- The sort `w` reduces `e` to, in the context `Γ`. -/
def asSort (w : List Expr → Expr → Option Expr) (Γ : List Expr) (e : Expr) : Option Level :=
  match w Γ e with
  | some (.sort u) => some u
  | _ => none

/-- The kernel's infer_proj, the parameters: instantiate a constructor type's leading binders, with `w` before each. -/
def instParamsK (w : List Expr → Expr → Option Expr) (Γ : List Expr) : Expr → List Expr → Option Expr
  | ty, [] => some ty
  | ty, a :: as => match w Γ ty with
    | some (.forallE _ _ b _) => instParamsK w Γ (instE b a) as
    | _ => none

def fieldTypeK (w : List Expr → Expr → Option Expr) (Γ : List Expr) (S : Name) (e : Expr) :
    Expr → Nat → Nat → Option Expr
  | ty, _, 0 => match w Γ ty with
    | some (.forallE _ d _ _) => some d
    | _ => none
  | ty, j, k + 1 => match w Γ ty with
    | some (.forallE _ _ b _) => fieldTypeK w Γ S e (instE b (.proj S j e)) (j + 1) k
    | _ => none

def inferW (w : List Expr → Expr → Option Expr) (small : Name → Bool) (typeOf : Name → Option (List Name × Expr))
    (site : Name → Option (Name × Nat × Nat)) : Nat → List Expr → Expr → Option Expr
  | 0, _, _ => none
  | _ + 1, Γ, .bvar i => (Γ[i]?).map fun A => liftE (i + 1) A
  | _ + 1, _, .sort u => some (.sort (.succ u))
  | _ + 1, _, .const c us => (typeOf c).map fun p => instLE p.1 (padL small c .zero us) p.2
  | n + 1, Γ, .app f a => do
    match ← w Γ (← inferW w small typeOf site n Γ f) with
    | .forallE _ _ b _ => some (instE b a)
    | _ => none
  | n + 1, Γ, .lam x t b bi => do some (.forallE x t (← inferW w small typeOf site n (t :: Γ) b) bi)
  | n + 1, Γ, .forallE _ t b _ => do
    let u ← asSort w Γ (← inferW w small typeOf site n Γ t)
    let v ← asSort w (t :: Γ) (← inferW w small typeOf site n (t :: Γ) b)
    some (.sort (.imax u v))
  | n + 1, Γ, .letE _ _ v b _ => inferW w small typeOf site n Γ (instE b v)
  | n + 1, Γ, .mdata _ e => inferW w small typeOf site n Γ e
  | _ + 1, _, .lit (.natVal _) => some (.const ``Nat [])
  | _ + 1, _, .lit (.strVal _) => some (.const ``String [])
  | n + 1, Γ, .proj S i e => do
    let T ← w Γ (← inferW w small typeOf site n Γ e)
    match spine T with
    | (.const S' us, as) => do
      guard (S' == S)
      let (cn, np, ni) ← site S
      guard (as.length == np + ni)
      let (lps, cty) ← typeOf cn
      fieldTypeK w Γ S e (← instParamsK w Γ (instLE lps us cty) (as.take np)) 0 i
    | _ => none
  | _, _, _ => none

def whnfAt (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr))
    (site : Name → Option (Name × Nat × Nat)) : Nat → Nat → List Expr → Expr → Option Expr
  | 0, n => whnfS look kv (fun _ _ => none) n
  | d + 1, n => whnfS look kv (inferW (whnfAt look kv typeOf site d n) kv.small typeOf site n) n

def whnfK (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr))
    (site : Name → Option (Name × Nat × Nat)) (n : Nat) : List Expr → Expr → Option Expr :=
  whnfAt look kv typeOf site n n

/-- Type inference at fuel `n` with Spec_K's `whnfK` at fuel `n`. -/
def inferK (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr))
    (site : Name → Option (Name × Nat × Nat)) (n : Nat) : List Expr → Expr → Option Expr :=
  inferW (whnfK look kv typeOf site n) kv.small typeOf site n

/-! ## The term translation -/

inductive TrK (kp : Soulgem.Spec.KProfile) (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock) (Us : List Name)
    (U : Nat) : List Expr → List VExpr → Expr → VExpr → Prop where
  | bvar {Γk Γ i A} : Γ[i]? = some A → TrK kp look kv env rec Us U Γk Γ (.bvar i) (.bvar i)
  | sort {Γk Γ u u'} : VLevel.ofLevel Us u = some u' → TrK kp look kv env rec Us U Γk Γ (.sort u) (.sort u')
  | const {Γk Γ c us us'} : (env.constants c).isSome → us.mapM (VLevel.ofLevel Us) = some us' →
      (kv.small c = true → ∃ ci, env.constants c = some ci ∧ ci.uvars = us.length + 1) →
      TrK kp look kv env rec Us U Γk Γ (.const c us) (.const c (padL kv.small c .zero us'))
  | app {Γk Γ f a f' a' A B} : env.HasType U Γ f' (.forallE A B) → env.HasType U Γ a' A →
      TrK kp look kv env rec Us U Γk Γ f f' → TrK kp look kv env rec Us U Γk Γ a a' →
      TrK kp look kv env rec Us U Γk Γ (.app f a) (.app f' a')
  | lam {Γk Γ x t b bi t' b'} : env.IsType U Γ t' → TrK kp look kv env rec Us U Γk Γ t t' →
      TrK kp look kv env rec Us U (t :: Γk) (t' :: Γ) b b' → TrK kp look kv env rec Us U Γk Γ (.lam x t b bi) (.lam t' b')
  | forallE {Γk Γ x t b bi t' b'} : env.IsType U Γ t' → env.IsType U (t' :: Γ) b' →
      TrK kp look kv env rec Us U Γk Γ t t' → TrK kp look kv env rec Us U (t :: Γk) (t' :: Γ) b b' →
      TrK kp look kv env rec Us U Γk Γ (.forallE x t b bi) (.forallE t' b')
  | letE {Γk Γ x t v b nd t' v' e'} : env.IsType U Γ t' → env.HasType U Γ v' t' →
      TrK kp look kv env rec Us U Γk Γ t t' → TrK kp look kv env rec Us U Γk Γ v v' →
      TrK kp look kv env rec Us U Γk Γ (instE b v) e' → TrK kp look kv env rec Us U Γk Γ (.letE x t v b nd) e'
  | litNat {Γk Γ n} : NatRec rec → TrK kp look kv env rec Us U Γk Γ (.lit (.natVal n)) (natB n)
  | litStr {Γk Γ s} : env.constants (litName s) = some ⟨0, strTy⟩ →
      TrK kp look kv env rec Us U Γk Γ (.lit (.strVal s)) (.const (litName s) [])
  | litStrQ {Γk Γ s} : env.constants (litName s) = none → env.constants (litNameQ s) = some ⟨0, strTy⟩ →
      TrK kp look kv env rec Us U Γk Γ (.lit (.strVal s)) (.const (litNameQ s) [])
  | litStrV {Γk Γ s} : env.constants (litName s) = none → env.constants (litNameQ s) = none →
      env.constants (litNameV s) = some ⟨0, strTy⟩ →
      TrK kp look kv env rec Us U Γk Γ (.lit (.strVal s)) (.const (litNameV s) [])
  | mdata {Γk Γ d e e'} : TrK kp look kv env rec Us U Γk Γ e e' → TrK kp look kv env rec Us U Γk Γ (.mdata d e) e'
  | proj {Γk Γ S i e e' Tk T Timg ls ps A n} {st : PSite} : TrK kp look kv env rec Us U Γk Γ e e' →
      inferK look kv (typeOfEnvV kv.small env) (siteInfo kp kv.core rec) n Γk e = some Tk →
      whnfK look kv (typeOfEnvV kv.small env) (siteInfo kp kv.core rec) n Γk Tk = some T →
      TrK kp look kv env rec Us U Γk Γ T Timg → spineV Timg = (.const S ls, ps) → siteOf kp kv.core rec S = some st →
      i < st.nfields → ls.length = st.uvars → ps.length = st.nparams → env.HasType U Γ e' Timg →
      env.HasType U Γ (projImage kp st i ls ps e') A → (st.needsProof kp = true → env.HasType U Γ A (.sort .zero)) →
      TrK kp look kv env rec Us U Γk Γ (.proj S i e) (projImage kp st i ls ps e')
  | projM {Γk Γ S i e e' Tk T Timg ls args A n} {s : MSite} : TrK kp look kv env rec Us U Γk Γ e e' →
      inferK look kv (typeOfEnvV kv.small env) (siteInfo kp kv.core rec) n Γk e = some Tk →
      whnfK look kv (typeOfEnvV kv.small env) (siteInfo kp kv.core rec) n Γk Tk = some T →
      TrK kp look kv env rec Us U Γk Γ T Timg → spineV Timg = (.const S ls, args) → siteOfAll kp kv.core rec S = some (.inr s) →
      i < s.nfields → ls.length = s.uvars → args.length = s.nparams + s.nidx → env.HasType U Γ e' Timg →
      env.HasType U Γ (mImage kp s i ls (args.take s.nparams) (args.drop s.nparams) e') A →
      (s.needsProof kp = true → env.HasType U Γ A (.sort .zero)) →
      TrK kp look kv env rec Us U Γk Γ (.proj S i e) (mImage kp s i ls (args.take s.nparams) (args.drop s.nparams) e')
  | projPi {Γk Γ S i e e' Tk T Timg ls args A n} {s : MSite} : TrK kp look kv env rec Us U Γk Γ e e' →
      inferK look kv (typeOfEnvV kv.small env) (siteInfo kp kv.core rec) n Γk e = some Tk →
      whnfK look kv (typeOfEnvV kv.small env) (siteInfo kp kv.core rec) n Γk Tk = some T →
      TrK kp look kv env rec Us U Γk Γ T Timg → spineV Timg = (.const S ls, args) → piSiteOf kp kv.core rec S = some s →
      i < s.nfields → ls.length = s.uvars → args.length = s.nparams + s.nidx → env.HasType U Γ e' Timg →
      env.HasType U Γ (piImage s i ls args e') A →
      TrK kp look kv env rec Us U Γk Γ (.proj S i e) (piImage s i ls args e')

def trGo (kp : Soulgem.Spec.KProfile) (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr)) (rec : List RBlock) (Us : List Name)
    (n : Nat) (tr : List Expr → Expr → Option VExpr) : List Expr → Expr → Option VExpr
  | _, .lit (.byteArrayVal _) => none
  | _, .lit l => some (litImage (fun c => (typeOf c).isSome) l)
  | _, .bvar i => some (.bvar i)
  | _, .sort u => (VLevel.ofLevel Us u).map .sort
  | _, .const c us => (us.mapM (VLevel.ofLevel Us)).map fun us' => .const c (padL kv.small c .zero us')
  | Γk, .app f a => return .app (← trGo kp look kv typeOf rec Us n tr Γk f) (← trGo kp look kv typeOf rec Us n tr Γk a)
  | Γk, .lam _ t b _ =>
    return .lam (← trGo kp look kv typeOf rec Us n tr Γk t) (← trGo kp look kv typeOf rec Us n tr (t :: Γk) b)
  | Γk, .forallE _ t b _ =>
    return .forallE (← trGo kp look kv typeOf rec Us n tr Γk t) (← trGo kp look kv typeOf rec Us n tr (t :: Γk) b)
  | Γk, .mdata _ e => trGo kp look kv typeOf rec Us n tr Γk e
  | Γk, .letE _ t v b _ => do
    let _ ← trGo kp look kv typeOf rec Us n tr Γk t
    let _ ← trGo kp look kv typeOf rec Us n tr Γk v
    tr Γk (instE b v)
  | Γk, .proj S i e => do
    let e' ← trGo kp look kv typeOf rec Us n tr Γk e
    let T ← whnfK look kv typeOf (siteInfo kp kv.core rec) n Γk (← inferK look kv typeOf (siteInfo kp kv.core rec) n Γk e)
    match spineV (← tr Γk T) with
    | (.const S' ls, ps) => do
      match siteOfAll kp kv.core rec S with
      | some (.inl st) =>
        guard (S' == S && decide (i < st.nfields) && ls.length == st.uvars && ps.length == st.nparams)
        some (projImage kp st i ls ps e')
      | some (.inr s) =>
        guard (S' == S && decide (i < s.nfields) && ls.length == s.uvars && ps.length == s.nparams + s.nidx)
        some (mImage kp s i ls (ps.take s.nparams) (ps.drop s.nparams) e')
      | none => match piSiteOf kp kv.core rec S with
        | some s =>
          guard (S' == S && decide (i < s.nfields) && ls.length == s.uvars && ps.length == s.nparams + s.nidx)
          some (piImage s i ls ps e')
        | none => none
    | _ => none
  | _, _ => none

def trF (kp : Soulgem.Spec.KProfile) (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr)) (rec : List RBlock) (Us : List Name) :
    Nat → List Expr → Expr → Option VExpr
  | 0 => fun _ _ => none
  | n + 1 => trGo kp look kv typeOf rec Us n (trF kp look kv typeOf rec Us n)

/-- A telescope's domains translated, each in the context of the ones before it. -/
def trTel (tr : List Expr → Expr → Option VExpr) : List Expr → List Expr → Option (List VExpr)
  | _, [] => some []
  | Γk, d :: ds => do return (← tr Γk d) :: (← trTel tr (d :: Γk) ds)

/-! ## Declarations -/

/-- A definition, theorem or opaque constant whose type and value have `ci`'s as images. -/
def DefImage (kp : Soulgem.Spec.KProfile) (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock) (n : Name)
    (lps : List Name) (ty val : Expr) (ci : VDefVal) : Prop :=
  ci.name = n ∧ ci.uvars = lps.length ∧ TrK kp look kv env rec lps lps.length [] [] ty ci.type ∧
    TrK kp look kv env rec lps lps.length [] [] val ci.value

def declConsts : Declaration → List (Name × List Name × Expr)
  | .axiomDecl v => [(v.name, v.levelParams, v.type)]
  | .inductDecl lps _ tys _ =>
    tys.flatMap fun t => (t.name, lps, t.type) :: t.ctors.map fun c => (c.name, lps, c.type)
  | _ => []

/-- Some `let` anywhere in the term. -/
def hasLet : Expr → Bool
  | .letE .. => true
  | .app f a => hasLet f || hasLet a
  | .lam _ t b _ => hasLet t || hasLet b
  | .forallE _ t b _ => hasLet t || hasLet b
  | .mdata _ e => hasLet e
  | .proj _ _ e => hasLet e
  | _ => false

def declTypes (tys : List InductiveType) : List Expr :=
  tys.flatMap fun t => t.type :: t.ctors.map (·.type)

def LetTyped (kp : Soulgem.Spec.KProfile) (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (b : SBlock) (tys : List InductiveType) : Prop :=
  (∀ t ∈ tys, hasLet t.type = true → ∃ e', TrK kp look kv env rec lps lps.length [] [] t.type e') ∧
  ∀ envC, b.withTypes env = some envC → ∀ t ∈ tys, ∀ c ∈ t.ctors, hasLet c.type = true →
    ∃ e', TrK kp look kv envC rec lps lps.length [] [] c.type e'

theorem SBlock.withTypes_isSome_of_add {kp : Soulgem.Spec.KProfile} {b : SBlock} {env env' : VEnv} (h : b.add kp env = some env') :
    (b.withTypes env).isSome = true := by
  unfold SBlock.add at h
  cases hw : b.withTypes env with
  | none => simp [hw] at h
  | some _ => rfl

def coreShape : List (Name × Nat × List Name) :=
  [(`Eq, 2, [`Eq.refl]), (`Iff, 2, [`Iff.intro]), (`Nonempty, 1, [`Nonempty.intro])]

def quotNamesK : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

def quotInK (E : List KDecl) : Bool := (E.map KDecl.decl).any fun d => d matches .quotDecl

def CoreMatches (kp : Soulgem.Spec.KProfile) (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock)
    (base : VEnv) (d : Declaration) : Prop :=
  (d = .quotDecl ∧ ∀ c ∈ quotNamesK, base.constants c ≠ none) ∨
    (declConsts d ≠ [] ∧ (∀ c ∈ declConsts d, ∃ ci, base.constants c.1 = some ci ∧
      ci.uvars = c.2.1.length ∧ TrK kp look kv env rec c.2.1 c.2.1.length [] [] c.2.2 ci.type) ∧
      match d with
      | .inductDecl _ nps tys u => u = false ∧ ∃ t, tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape
      | .axiomDecl v => v.isUnsafe = false
      | _ => False)

def isNonemptyDecl : Declaration → Bool
  | .inductDecl _ _ [t] _ => t.name == `Nonempty
  | _ => false

def recNamedK (rec : List RBlock) (n : Name) : Bool :=
  rec.any fun r => (r.b.types.take r.nuser).any (·.name == n)

def coreRecK (d : Declaration) (rec : List RBlock) : List RBlock :=
  if isNonemptyDecl d then rec ++ [RBlock.plain Core.nonemptyBlock] else rec

theorem recNamedK_false {rec : List RBlock} {n : Name} (h : recNamedK rec n = false) :
    ∀ r ∈ rec, ∀ t ∈ r.b.types.take r.nuser, t.name ≠ n := by
  intro r hr t ht he
  have h2 : recNamedK rec n = true :=
    List.any_eq_true.mpr ⟨r, hr, List.any_eq_true.mpr ⟨t, ht, by simp [he]⟩⟩
  rw [h] at h2
  cases h2

def UDeclImage (kp : Soulgem.Spec.KProfile) (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (ud : UDecl) : Prop :=
  ud.uvars = lps.length ∧ ud.nparams = nps ∧ ud.types.length = tys.length ∧
    ∀ k < tys.length, ∃ t ∈ tys[k]?, ∃ v ∈ ud.types[k]?, v.name = t.name ∧
      TrK kp look kv env rec lps lps.length [] [] t.type v.type ∧ v.ctors.length = t.ctors.length ∧
      ∀ m < t.ctors.length, ∃ c ∈ t.ctors[m]?, ∃ vc ∈ v.ctors[m]?, vc.1 = c.name ∧
        TrK kp look kv env rec lps lps.length [] [] c.type vc.2

def sortOfK (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr)) (site : Name → Option (Name × Nat × Nat))
    (n : Nat) (Γ : List Expr) (e : Expr) : Option Level := do
  asSort (whnfK look kv typeOf site n) Γ (← inferK look kv typeOf site n Γ e)

def teleK (w : List Expr → Expr → Option Expr) : Nat → List Expr → Expr → Option (List Expr × Level)
  | 0, _, _ => none
  | n + 1, Γ, e => match w Γ e with
    | some (.forallE _ d b _) => (teleK w n (d :: Γ) b).map fun p => (d :: p.1, p.2)
    | some (.sort u) => some ([], u)
    | _ => none

def dropPis : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .forallE _ _ b _ => dropPis n b
  | _, _ => none

def mentionsE (ns : List Name) : Expr → Bool
  | .const c _ => ns.contains c
  | .app f a => mentionsE ns f || mentionsE ns a
  | .lam _ t b _ => mentionsE ns t || mentionsE ns b
  | .forallE _ t b _ => mentionsE ns t || mentionsE ns b
  | .letE _ t v b _ => mentionsE ns t || mentionsE ns v || mentionsE ns b
  | .mdata _ e => mentionsE ns e
  | .proj _ _ e => mentionsE ns e
  | _ => false

def isParamsL : List Name → List Level → Bool
  | [], [] => true
  | n :: ns, .param m :: us => n == m && isParamsL ns us
  | _, _ => false

def isBVar (j : Nat) : Expr → Bool
  | .bvar i => i == j
  | _ => false

def validIndApp (lps ns : List Name) (nidx : List Nat) (nps D : Nat) (t : Expr) : Option Nat :=
  match spine t with
  | (.const c us, as) => do
    let k ← ns.idxOf? c
    guard (isParamsL lps us && as.length == nps + nidx.getD k 0)
    guard ((List.range nps).all fun i => isBVar (nps + D - 1 - i) (as.getD i (.sort .zero)))
    guard ((as.drop nps).all fun a => !mentionsE ns a)
    some k
  | _ => none

def certWalk (w : List Expr → Expr → Option Expr) (lps ns : List Name) (nidx : List Nat) (nps : Nat)
    (Γ : List Expr) : Nat → Nat → List Expr → Expr → Option (Option (List Expr × Nat × List Expr))
  | 0, _, _, _ => none
  | n + 1, D, xs, t => match w (xs.reverse ++ Γ) t with
    | some (.forallE _ d b _) => certWalk w lps ns nidx nps Γ n (D + 1) (xs ++ [d]) b
    | some t' => some ((validIndApp lps ns nidx nps D t').map fun k => (xs, k, (spine t').2.drop nps))
    | none => none

def fieldCertK (w : List Expr → Expr → Option Expr) (tr : List Expr → Expr → Option VExpr)
    (lps ns : List Name) (nidx : List Nat) (nps : Nat) (n D : Nat) (Γ : List Expr) (dom : Expr) : Option FieldCert :=
  if !mentionsE ns dom then (tr Γ dom).map .plain
  else do
    match ← certWalk w lps ns nidx nps Γ n D [] dom with
    | some (xs, k, idx) => do
      some (.recursive (← trTel tr Γ xs) k (← idx.mapM (tr (xs.reverse ++ Γ))))
    | none => do
      let w' ← w Γ dom
      guard (!mentionsE ns w')
      some (.plain (← tr Γ w'))

def ctorFields (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr)) (site : Name → Option (Name × Nat × Nat))
    (n : Nat) (tr : List Expr → Expr → Option VExpr) (lps ns : List Name) (nidx : List Nat) (nps : Nat) :
    Nat → List Expr → Expr → Option (List SField × List VExpr)
  | D, Γ, .forallE _ d b _ => do
    let s ← sortOfK look kv typeOf site n Γ d
    let f : SField := ⟨← tr Γ d, ← VLevel.ofLevel lps s, ← fieldCertK (whnfK look kv typeOf site n) tr lps ns nidx nps n D Γ d⟩
    let (fs, idx) ← ctorFields look kv typeOf site n tr lps ns nidx nps (D + 1) (d :: Γ) b
    some (f :: fs, idx)
  | D, Γ, t => do
    let _ ← validIndApp lps ns nidx nps D t
    some ([], ← ((spine t).2.drop nps).mapM (tr Γ))

def buildK (kp : Soulgem.Spec.KProfile) (n : Nat) (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr)) (rec : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) : Option SBlock := do
  let typeOf' : Name → Option (List Name × Expr) := fun c =>
    match tys.find? (·.name == c) with
    | some t => some (lps, t.type)
    | none => typeOf c
  let tr := trF kp look kv typeOf' rec lps n
  let teles ← tys.mapM fun t => teleK (whnfK look kv typeOf' (siteInfo kp kv.core rec) n) n [] t.type
  let (tele0, l0) ← teles.head?
  guard (teles.all fun p => nps ≤ p.1.length)
  let params := tele0.take nps
  let ns := tys.map (·.name)
  let nidx := teles.map fun p => p.1.length - nps
  let types ← (tys.zip teles).mapM fun (t, ds, _) => do
    let ctors ← t.ctors.mapM fun c => do
      let (fields, idx) ←
        ctorFields look kv typeOf' (siteInfo kp kv.core rec) n tr lps ns nidx nps 0 params.reverse (← dropPis nps c.type)
      some ({ name := c.name, type := ← tr [] c.type, fields, idx } : SCtor)
    some ({ name := t.name, type := ← tr [] t.type, indices := ← trTel tr params.reverse (ds.drop nps),
            ctors } : SType)
  some { uvars := lps.length, params := ← trTel tr [] params, level := ← VLevel.ofLevel lps l0, types }

def rawSmall (b : SBlock) (tys : List InductiveType) (nps : Nat) : Bool :=
  !(b.level.isNeverZero ||
    match tys with
    | [t] => match t.ctors with
      | [] => true
      | [c] => match (b.types[0]?).bind (·.ctors[0]?), dropPis nps c.type with
        | some sc, some body => match dropPis sc.fields.length body with
          | some res =>
            (List.range sc.fields.length).all fun a =>
              (sc.fields[a]!).sort.isAlwaysZero || (spine res).2.any (isBVar (sc.fields.length - 1 - a))
          | none => false
        | _, _ => false
      | _ => false
    | _ => false)

def kSmall (m : KMode) (b : SBlock) (tys : List InductiveType) (nps : Nat) : Bool :=
  if m.prof.statedFlags then !m.ruled ((tys.head?.map (·.name)).getD .anonymous) else rawSmall b tys nps

theorem kSmall_k436 (b : SBlock) (tys : List InductiveType) (nps : Nat) :
    kSmall .k436 b tys nps = rawSmall b tys nps := rfl

def nestedSmall (m : KMode) (b : SBlock) (n : Name) : Bool := m.prof.statedFlags && b.largeK m.prof && !m.ruled n

theorem nestedSmall_k436 (b : SBlock) (n : Name) : nestedSmall .k436 b n = false := rfl

def smallCond (m : KMode) (r : RBlock) (tys : List InductiveType) (nps : Nat) : Bool :=
  (m.prof.statedFlags && !r.tr.aux.isEmpty && (r.b.types.take r.nuser).map (·.name) == tys.map (·.name) &&
    nestedSmall m r.b ((tys.head?.map (·.name)).getD .anonymous)) ||
  r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.largeK m.prof && r.b.types.map (·.name) == tys.map (·.name) &&
    kSmall m r.b tys nps

theorem smallCond_k436 (r : RBlock) (tys : List InductiveType) (nps : Nat) : smallCond .k436 r tys nps =
    (r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large && r.b.types.map (·.name) == tys.map (·.name) &&
      rawSmall r.b tys nps) := rfl

def smallRec (m : KMode) (E : List KDecl) (rec : List RBlock) (c : Name) : Bool :=
  (E.map KDecl.decl).any fun d => match d with
    | .inductDecl _ nps tys _ => tys.any fun t => c == .str t.name "rec" && rec.any fun r => smallCond m r tys nps
    | _ => false

theorem smallRec_k436 (E : List KDecl) (rec : List RBlock) (c : Name) : smallRec .k436 E rec c =
    ((E.map KDecl.decl).any fun d => match d with
      | .inductDecl _ nps tys _ => tys.any fun t => c == .str t.name "rec" && rec.any fun r =>
        r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large && r.b.types.map (·.name) == tys.map (·.name) &&
          rawSmall r.b tys nps
      | _ => false) := rfl

def piDomains : Expr → List Expr
  | .forallE _ t b _ => t :: piDomains b
  | _ => []

def isRecTys (tys : List InductiveType) : Bool :=
  let ns := tys.map (·.name)
  tys.any fun t => t.ctors.any fun c => (piDomains c.type).any (mentionsE ns)

def isRecK (E : List KDecl) (J : Name) : Bool :=
  ((E.map KDecl.decl).findSome? fun d => match d with
    | .inductDecl _ _ tys _ => if tys.any (·.name == J) then some (isRecTys tys) else none
    | _ => none).getD true

def iotaOfPlain (kp : Soulgem.Spec.KProfile) (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) : Option IotaK :=
  rec.findSome? fun r =>
    let b := r.b
    if !(r.tr.types.isEmpty && r.tr.aux.isEmpty) then none else
    (List.range b.ntypes).findSome? fun d =>
      if b.recName d == c then
        let uv := if small c then b.uvars else b.recUvars kp
        let rhs (q : Nat) : VExpr :=
          if small c then (b.ruleRhs kp d q).instL (.zero :: ownLevels b.uvars) else b.ruleRhs kp d q
        let t := b.types[d]!
        some { lps := (List.range uv).map (.num `_u ·), nparams := b.nparams, npre := b.pre,
               nidx := t.indices.length,
               rules := (List.range t.ctors.length).map fun q =>
                 ((t.ctors[q]!).name, (t.ctors[q]!).fields.length, toExprK small (rhs q)),
               indName := t.name,
               isK := b.ntypes == 1 && vlevelAlwaysZero b.level && t.ctors.length == 1 &&
                 ((t.ctors[0]?).map (·.fields.isEmpty)).getD false,
               structLike := t.ctors.length == 1 && t.indices.isEmpty && !isRec t.name }
      else none

def indFactsOf (isRec : Name → Bool) (rec : List RBlock) (C : Name) : Option (Nat × Bool) :=
  (RBlock.find rec C).bind fun (r, d) => (r.b.types[d]?).map fun t =>
    (r.b.nparams, t.ctors.length == 1 && t.indices.isEmpty && !isRec C)

def iotaOfNested (kp : Soulgem.Spec.KProfile) (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) : Option IotaK :=
  rec.findSome? fun r =>
    if r.tr.aux.isEmpty then none else
    let b := r.b
    let names := (List.range r.nuser).map b.recName ++ (auxRecTable b r.nuser).map (·.2)
    if !names.contains c then none else
    let outs := nestedRecs kp r.tr b r.nuser
    (List.range outs.length).findSome? fun d => do
      let o ← outs[d]?
      guard (o.name == c)
      let t ← b.types[d]?
      let sm := kp.statedFlags && small c
      let lps := (List.range (if sm then b.uvars else b.recUvars kp)).map (.num `_u ·)
      let rules := (List.range t.ctors.length).filterMap fun q => do
        let (cn, rhs) ← o.rules[q]?
        let sc ← t.ctors[q]?
        some (cn, sc.fields.length, toExprK small (if sm then rhs.instL (.zero :: ownLevels b.uvars) else rhs))
      if d < r.nuser then
        some { lps, nparams := b.nparams, npre := b.pre, nidx := t.indices.length, rules, indName := t.name,
               isK := false, structLike := t.ctors.length == 1 && t.indices.isEmpty && !isRec t.name }
      else
        let a ← r.tr.aux[d - r.nuser]?
        let .const C _ := (headArgs a.key).1 | none
        let (np, sl) ← indFactsOf isRec rec C
        some { lps, nparams := np, npre := b.pre, nidx := t.indices.length, rules, indName := C,
               isK := false, structLike := sl }

theorem iotaOfNested_k436 (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) :
    iotaOfNested .k436 small isRec rec c =
    (rec.findSome? fun r =>
      if r.tr.aux.isEmpty then none else
      let b := r.b
      let names := (List.range r.nuser).map b.recName ++ (auxRecTable b r.nuser).map (·.2)
      if !names.contains c then none else
      let outs := nestedRecs .k436 r.tr b r.nuser
      (List.range outs.length).findSome? fun d => do
        let o ← outs[d]?
        guard (o.name == c)
        let t ← b.types[d]?
        let lps := (List.range (b.recUvars .k436)).map (.num `_u ·)
        let rules := (List.range t.ctors.length).filterMap fun q => do
          let (cn, rhs) ← o.rules[q]?
          let sc ← t.ctors[q]?
          some (cn, sc.fields.length, toExprK small rhs)
        if d < r.nuser then
          some { lps, nparams := b.nparams, npre := b.pre, nidx := t.indices.length, rules, indName := t.name,
                 isK := false, structLike := t.ctors.length == 1 && t.indices.isEmpty && !isRec t.name }
        else
          let a ← r.tr.aux[d - r.nuser]?
          let .const C _ := (headArgs a.key).1 | none
          let (np, sl) ← indFactsOf isRec rec C
          some { lps, nparams := np, npre := b.pre, nidx := t.indices.length, rules, indName := C,
                 isK := false, structLike := sl }) := rfl

def iotaOf (kp : Soulgem.Spec.KProfile) (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) : Option IotaK :=
  (iotaOfPlain kp small isRec rec c).orElse fun _ => iotaOfNested kp small isRec rec c

def ctorParamsOf (rec : List RBlock) (c : Name) : Option Nat :=
  rec.findSome? fun r =>
    if (r.b.types.take r.nuser).any (·.ctors.any (·.name == c)) then some r.b.nparams else none

def coreRecRule : Name → Option (Name × Nat × VExpr)
  | `Eq => some (`Eq.refl, 0, Core.Eq_rec_iota0.rhs)
  | `Iff => some (`Iff.intro, 2, Core.Iff_rec_iota0.rhs)
  | `Nonempty => some (`Nonempty.intro, 1, Core.Nonempty_rec_iota0.rhs)
  | _ => none

def coreIotaRows : List (Name × Nat × Nat × Nat × Nat × Bool × Bool) :=
  [(`Eq, 2, 2, 4, 1, true, false), (`Iff, 1, 2, 4, 0, false, true), (`Nonempty, 1, 1, 3, 0, false, true)]

def coreIotaOf (c : Name) : Option IotaK :=
  coreIotaRows.findSome? fun (n, uv, np, npre, nidx, k, sl) =>
    if c == .str n "rec" then (coreRecRule n).map fun (cn, nf, rhs) =>
      { lps := (List.range uv).map (.num `_u ·), nparams := np, npre := npre, nidx := nidx,
        rules := [(cn, nf, toExprK (fun _ => false) rhs)], indName := n, isK := k, structLike := sl }
    else none

def hasCoreDecl (E : List KDecl) (n : Name) : Bool :=
  (E.map KDecl.decl).any fun d => match d with
    | .inductDecl _ _ [t] _ => t.name == n
    | _ => false

def coreIota (core : Name → Bool) (E : List KDecl) (c : Name) : Option IotaK :=
  match c with
  | .str n "rec" => if core n && hasCoreDecl E n then coreIotaOf c else none
  | _ => none

def coreCtorParams (core : Name → Bool) (E : List KDecl) (c : Name) : Option Nat :=
  coreIotaRows.findSome? fun (n, _, np, _, _, _, _) =>
    match coreRecRule n with
    | some (cn, _, _) => if core n && c == cn && hasCoreDecl E n then some np else none
    | none => none

def recViewG (m : KMode) (core : Name → Bool) (E : List KDecl) (rec : List RBlock) : RecView :=
  { small := smallRec m E rec,
    iota := fun c => (iotaOf m.prof (smallRec m E rec) (isRecK E) rec c).orElse fun _ => coreIota core E c,
    ctor := fun c => (ctorParamsOf rec c).orElse fun _ => coreCtorParams core E c,
    core := core,
    quotOn := core `Quot.lift || quotInK E }

def recView (m : KMode) (E : List KDecl) (rec : List RBlock) : RecView := recViewG m (fun _ => true) E rec

def gateNames : List Name := [`Eq, `Iff, `Nonempty, `Quot.lift]

def coreAt (base : VEnv) (n : Name) : Bool := !(gateNames.contains n) || (base.constants n).isSome

def buildE (m : KMode) (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) : Option SBlock :=
  buildK m.prof n (defValOf E) (recViewG m core E rec) (typeOfEnvV (recViewG m core E rec).small env) rec lps nps tys

def levelsUpTo : List VLevel → List VLevel → Bool
  | [], [] => true
  | u :: us, v :: vs => Soulgem.SpecK.NatOps.levelEqB u v && levelsUpTo us vs
  | _, _ => false

def eqUpToLv : VExpr → VExpr → Bool
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => Soulgem.SpecK.NatOps.levelEqB u v
  | .const c us, .const d vs => c == d && levelsUpTo us vs
  | .app f a, .app g b => eqUpToLv f g && eqUpToLv a b
  | .lam t b, .lam s c => eqUpToLv t s && eqUpToLv b c
  | .forallE t b, .forallE s c => eqUpToLv t s && eqUpToLv b c
  | _, _ => false

def pinEq : Option VExpr → VExpr → Bool
  | some x, y => eqUpToLv x y
  | none, _ => false

theorem levelEqB_refl (u : VLevel) : Soulgem.SpecK.NatOps.levelEqB u u = true := by
  simp [Soulgem.SpecK.NatOps.levelEqB]

theorem levelsUpTo_refl : ∀ us : List VLevel, levelsUpTo us us = true
  | [] => rfl
  | u :: us => by simp [levelsUpTo, levelEqB_refl, levelsUpTo_refl us]

theorem eqUpToLv_refl : ∀ e : VExpr, eqUpToLv e e = true
  | .bvar _ => by simp [eqUpToLv]
  | .sort u => levelEqB_refl u
  | .const _ us => by simp [eqUpToLv, levelsUpTo_refl]
  | .app f a => by simp [eqUpToLv, eqUpToLv_refl f, eqUpToLv_refl a]
  | .lam t b => by simp [eqUpToLv, eqUpToLv_refl t, eqUpToLv_refl b]
  | .forallE t b => by simp [eqUpToLv, eqUpToLv_refl t, eqUpToLv_refl b]

theorem pinEq_of_beq {a : Option VExpr} {y : VExpr} (h : (a == some y) = true) : pinEq a y = true := by
  have : a = some y := by simpa using h
  subst this
  exact eqUpToLv_refl y

def annNorm : VExpr → VExpr
  | .app f a => .app (annNorm f) (annNorm a)
  | .lam t b => .lam (consumeAnn (annNorm t)) (annNorm b)
  | .forallE t b => .forallE (consumeAnn (annNorm t)) (annNorm b)
  | e => e

theorem consumeAnn_annNorm_consumeAnn (e : VExpr) :
    consumeAnn (annNorm (consumeAnn e)) = consumeAnn (annNorm e) := by
  induction e using consumeAnn.induct with
  | case1 A _ _ ih => simp only [consumeAnn, annNorm]; exact ih
  | case2 A _ _ ih => simp only [consumeAnn, annNorm]; exact ih
  | case3 A _ ih => simp only [consumeAnn, annNorm]; exact ih
  | case4 A _ ih => simp only [consumeAnn, annNorm]; exact ih
  | case5 e h1 h2 h3 h4 => rw [show consumeAnn e = e by unfold consumeAnn; split <;> simp_all]

theorem annNorm_forallE_consumeAnn (t b : VExpr) :
    annNorm (.forallE (consumeAnn t) b) = annNorm (.forallE t b) := by
  simp only [annNorm, consumeAnn_annNorm_consumeAnn]

theorem annNorm_lam_consumeAnn (t b : VExpr) :
    annNorm (.lam (consumeAnn t) b) = annNorm (.lam t b) := by
  simp only [annNorm, consumeAnn_annNorm_consumeAnn]

def recPinG (m : KMode) (tr : List Name → Expr → Option VExpr) (b : SBlock) (recs : List KRec) (uv : Nat) (f : VExpr → VExpr)
    (n : Name) : Bool :=
  recs.length == b.ntypes && (List.range b.ntypes).all (fun d => recs.any (·.name == b.recName d)) &&
  recs.all fun r =>
    match (List.range b.ntypes).find? (fun d => r.name == b.recName d) with
    | none => false
    | some d =>
      let cs := (b.types[d]!).ctors
      r.name == b.recName d && r.lps.length == uv &&
        pinEq ((tr r.lps r.type).map annNorm) (annNorm (f (b.recType m.prof d))) &&
        r.rules.length == (if m.ruled n then cs.length else 0) && (List.range (if m.ruled n then cs.length else 0)).all fun q =>
          match r.rules[q]? with
          | none => false
          | some (cn, nf, rhs) =>
            cn == (cs[q]!).name && nf == (cs[q]!).fields.length &&
              pinEq ((tr r.lps rhs).map annNorm) (annNorm (f (b.ruleRhs m.prof d q)))

def recPinB (m : KMode) (tr : List Name → Expr → Option VExpr) (tys : List InductiveType) (nps : Nat) (b : SBlock)
    (recs : List KRec) : Bool :=
  let n := (tys.head?.map (·.name)).getD .anonymous
  if b.largeK m.prof && kSmall m b tys nps then
    recPinG m tr b recs b.uvars (·.instL (.zero :: ownLevels b.uvars)) n
  else recPinG m tr b recs (b.recUvars m.prof) id n

def coreRecPinB (m : KMode) (tr : List Name → Expr → Option VExpr) (base : VEnv) (d : Declaration) (recs : List KRec) :
    Bool :=
  match d with
  | .inductDecl _ _ [t] _ =>
    match recs, base.constants (.str t.name "rec"), coreRecRule t.name with
    | [r], some ci, some (cn, nf, rhsV) =>
      r.name == .str t.name "rec" && r.lps.length == ci.uvars &&
      pinEq (tr r.lps r.type) ci.type &&
      match r.rules with
      | [(rcn, rnf, rhs)] => m.ruled t.name && rcn == cn && rnf == nf && pinEq (tr r.lps rhs) rhsV
      | _ => !m.ruled t.name && r.rules.isEmpty
    | _, _, _ => false
  | _ => recs.isEmpty

def trClosed (kp : Soulgem.Spec.KProfile) (n : Nat) (E : List KDecl) (kv : RecView) (env : VEnv) (rec : List RBlock) (Us : List Name) (e : Expr) :
    Option VExpr :=
  trF kp (defValOf E) kv (typeOfEnvV kv.small env) rec Us n [] e

def KDecl.build (m : KMode) (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock) (k : KDecl) :
    Option SBlock :=
  match k.decl with
  | .inductDecl lps nps tys _ => buildE m core n E env rec lps nps tys
  | _ => none

def plainPin (m : KMode) (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) (b : SBlock) : Bool :=
  recPinB m (trClosed m.prof n E (recViewG m core (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (rec ++ [RBlock.plain b])) env
    rec)
    tys nps b recs

def plainEnvK (kp : Soulgem.Spec.KProfile) (tys : List InductiveType) (b : SBlock) (env' : VEnv) : VEnv :=
  if isRecTys tys then env' else b.addEta kp env'

def piEnvK (kp : Soulgem.Spec.KProfile) (tys : List InductiveType) (r : RBlock) (env : VEnv) : Option VEnv :=
  (List.range r.nuser).foldlM (fun env j => match r.b.piCtor? kp j with
    | none => some env
    | some c => do
      if (List.range c.fields.length).any fun i => decide (piNames r j i ∈ r.restoredNames) then none else
      let env ← r.addPiProj (piNames r j) j c env
      if !isRecTys tys && r.b.nonRec && (r.b.types[j]!).indices.isEmpty then
        some (env.addDefEq (r.b.etaRulePM (piNames r j) j c))
      else some env) env

/-! ## The nested step's record, computed

A nested declaration's user declaration, translation, certified block and families are functions of the kernel
declaration and the admitted prefix, as `buildK` is for a plain block. `udOfK` translates the stated types with the
block's own kernel types visible (the kernel's `check_constructors` reads constructor types after the kernel's
`declare_inductive_types`);
`elimK` is the kernel's `elim_nested_inductive_fn` on the kernel's terms (lets kept, containers from the log through
`indKOf`); the certified block is `buildK` on `elimK`'s translated declaration; `trOfK` is the translation Spec's
`Admits.nested` receives, which `TrExtends` ties to the user declaration; `familiesForK` reads the families off the
heads of the auxiliary keys of the kernel's translation and relates slots to auxiliary types by key alone (`keyRelB`).
`nestedPin` checks the restored recursors against the kernel's and is never a source. -/

def udOfK (kp : Soulgem.Spec.KProfile) (n : Nat) (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr))
    (rec : List RBlock) (lps : List Name) (nps : Nat) (tys : List InductiveType) : Option UDecl := do
  let typeOf' : Name → Option (List Name × Expr) := fun c =>
    match tys.find? (·.name == c) with
    | some t => some (lps, t.type)
    | none => typeOf c
  let tr := trF kp look kv typeOf' rec lps n []
  let types ← tys.mapM fun t => do
    let ty ← tr t.type
    let cs ← t.ctors.mapM fun c => do return (c.name, ← tr c.type)
    return ({ name := t.name, type := ty, ctors := cs } : UType)
  return { uvars := lps.length, nparams := nps, types }

/-! ### `familiesForK`: the families of the kernel's translation

The level test `leN` is v0.1's (Examples/Checker/LevelDec.lean 9-210, definitions only: Spec cannot import
`Examples`). Its soundness is not needed here: `familiesForK` only proposes, and `NestedWF`'s `FamsOK` decides. -/

def mkMaxL (a b : VLevel) : VLevel :=
  if a = .zero then b else if b = .zero then a else if a = b then a else .max a b

def imaxGenL (a b : VLevel) : VLevel := if a = .zero then b else if a = b then b else .imax a b

def imaxNL (a : VLevel) : VLevel → VLevel
  | .zero => .zero
  | b => if b.isNeverZero then mkMaxL a b else imaxGenL a b

def succNL : VLevel → VLevel
  | .max a b => mkMaxL (succNL a) (succNL b)
  | l => .succ l

def lnormL : VLevel → VLevel
  | .zero => .zero
  | .param i => .param i
  | .succ l => succNL (lnormL l)
  | .max a b => mkMaxL (lnormL a) (lnormL b)
  | .imax a b => imaxNL (lnormL a) (lnormL b)

def leBfL : Nat → VLevel → VLevel → Bool
  | 0, a, b => decide (a = b) || decide (a = .zero)
  | n + 1, a, b =>
    decide (a = b) || decide (a = .zero) ||
    (match a, b with
     | .succ a', .succ b' => leBfL n a' b'
     | .max x y, b => leBfL n x b && leBfL n y b
     | .imax x y, b => leBfL n x b && leBfL n y b
     | _, _ => false) ||
    (match b with
     | .succ b' => leBfL n a b'
     | .max x y => leBfL n a x || leBfL n a y
     | .imax _ y => leBfL n a y
     | _ => false)

def lsizeL : VLevel → Nat
  | .zero | .param _ => 1
  | .succ l => lsizeL l + 1
  | .max a b | .imax a b => lsizeL a + lsizeL b + 1

def lparamsL : VLevel → List Nat
  | .zero => []
  | .param i => [i]
  | .succ l => lparamsL l
  | .max a b | .imax a b => lparamsL a ++ lparamsL b

def substPL (p : Nat) (v : VLevel) : VLevel → VLevel
  | .zero => .zero
  | .param i => if i = p then v else .param i
  | .succ l => .succ (substPL p v l)
  | .max a b => .max (substPL p v a) (substPL p v b)
  | .imax a b => .imax (substPL p v a) (substPL p v b)

def leSplitL : List Nat → VLevel → VLevel → Bool
  | [], a, b => let a := lnormL a; let b := lnormL b; leBfL (lsizeL a + lsizeL b) a b
  | p :: ps, a, b =>
    leSplitL ps (substPL p .zero a) (substPL p .zero b) &&
    leSplitL ps (substPL p (.succ (.param p)) a) (substPL p (.succ (.param p)) b)

def leNL (a b : VLevel) : Bool := leSplitL (lparamsL a ++ lparamsL b).eraseDups a b

def equivB (a b : VLevel) : Bool := leNL a b && leNL b a

def all₂ (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all₂ p as bs
  | _, _ => false

def eqLB : VExpr → VExpr → Bool
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => equivB u v
  | .const c us, .const d vs => c == d && all₂ equivB us vs
  | .app f a, .app g b => eqLB f g && eqLB a b
  | .lam A b, .lam B c => eqLB A B && eqLB b c
  | .forallE A b, .forallE B c => eqLB A B && eqLB b c
  | _, _ => false

def eqLTelB (lv : List VLevel) (Ds : List VExpr) : Nat → List VExpr → List VExpr → Bool
  | _, [], [] => true
  | k, a :: as, b :: bs => eqLB a (atKey lv Ds k b) && eqLTelB lv Ds (k + 1) as bs
  | _, _, _ => false

def keyDiffB (ls : List Nat) : VExpr → VExpr → Bool
  | .bvar i, .bvar j => i != j
  | .sort u, .sort v => u.eval ls != v.eval ls
  | .const c us, .const d vs => c != d || levelsDiffB us vs
  | .app f a, .app g b | .lam f a, .lam g b | .forallE f a, .forallE g b =>
    keyDiffB ls f g || keyDiffB ls a b
  | _, _ => true
where
  levelsDiffB : List VLevel → List VLevel → Bool
    | [], [] => false
    | u :: us, v :: vs => u.eval ls != v.eval ls || levelsDiffB us vs
    | _, _ => true

def levelSizeK : VLevel → Nat
  | .zero | .param _ => 1
  | .succ l => levelSizeK l + 1
  | .max a b | .imax a b => levelSizeK a + levelSizeK b + 1

def keyLevelSize : VExpr → Nat
  | .sort u => levelSizeK u
  | .const _ us => us.foldl (fun s u => s + levelSizeK u) 0
  | .app f a | .lam f a | .forallE f a => keyLevelSize f + keyLevelSize a
  | _ => 0

def refuteAssignments (n N : Nat) : List (List Nat) :=
  (List.range (2 ^ n)).flatMap fun z =>
    let base := (List.range n).map fun p => if z.testBit p then 0 else 1
    base :: ((List.range n).filter (fun i => !z.testBit i)).map fun i => base.set i N

section
variable (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat)

def keyRelB (F : Fam) (r : RBlock) (g σ : Nat) : Bool :=
  match tr.aux[g]?, r.slotKey σ with
  | some a, some key => eqLB a.key (atKey F.lv F.Ds 0 key)
  | _, _ => false

def keyRefB (F : Fam) (r : RBlock) (g σ : Nat) : Bool :=
  match tr.aux[g]?, r.slotKey σ with
  | some a, some key =>
    let k := atKey F.lv F.Ds 0 key
    (refuteAssignments b.uvars (keyLevelSize a.key + keyLevelSize k + 2)).any fun ls => keyDiffB ls a.key k
  | _, _ => true

def fieldCorrB (F : Fam) (earlier : Nat → Bool) (r : RBlock) (k : Nat) (fb fJ : SField) : Bool :=
  match fJ.cert, fb.cert with
  | .recursive xs m idx, .recursive xs' s idx' =>
    (decide (nuser ≤ s) && keyRelB tr F r (s - nuser) m) &&
    eqLTelB F.lv F.Ds k xs' xs &&
    all₂ (fun e e' => eqLB e (atKey F.lv F.Ds (k + xs.length) e')) idx' idx
  | .recursive .., .plain _ => false
  | .plain _, _ =>
    (eqLB (tr.restoreBody [] b.nparams fb.ty (b.nparams + k)) (atKey F.lv F.Ds k fJ.ty) &&
      !mentions r.b.names fJ.ty &&
      (List.range tr.aux.length).all fun g => match tr.aux[g]? with
      | some a => !mentions [a.name] fb.ty || earlier g
      | none => true) ||
    (eqLB (tr.restoreBody [] b.nparams fb.ty (b.nparams + k))
        (atKey F.lv F.Ds k (r.tr.restoreBody [] r.b.nparams fJ.ty (r.b.nparams + k))) &&
      RestoreSafe kp r.tr r.b r.nuser &&
      uniformOcc ((r.b.types.take r.nuser).map (·.name)) (ownLevels r.b.uvars) r.b.nparams fJ.ty
        (r.b.nparams + k) &&
      (match fb.cert with
      | .recursive _ s _ => !decide (nuser ≤ s) || earlier (s - nuser)
      | .plain _ => true) &&
      (List.range tr.aux.length).all fun g => match tr.aux[g]? with
      | some a => !mentions [a.name] fb.ty || earlier g || (List.range r.b.ntypes).any (keyRelB tr F r g ·)
      | none => true)

def ctorCorrB (F : Fam) (earlier : Nat → Bool) (r : RBlock) (a : Aux) (tJ : SType)
    (cb cJ : SCtor) : Bool :=
  cb.name == cJ.name.replacePrefix tJ.name a.name &&
  cb.name.replacePrefix a.name tJ.name == cJ.name &&
  cb.fields.length == cJ.fields.length &&
  all₂ (fun e e' => eqLB e (atKey F.lv F.Ds cb.fields.length e')) cb.idx cJ.idx &&
  (List.range cb.fields.length).all fun k => match cb.fields[k]?, cJ.fields[k]? with
    | some fb, some fJ => fieldCorrB kp tr b nuser F earlier r k fb fJ
    | _, _ => false

def slotCorrB (earlier : Nat → Bool) (F : Fam) (r : RBlock) (g σ : Nat) : Bool :=
  match tr.aux[g]?, b.types[nuser + g]?, r.b.types[σ]? with
  | some a, some t, some tJ =>
    eqLTelB F.lv F.Ds 0 t.indices tJ.indices && t.ctors.length == tJ.ctors.length &&
    (List.range t.ctors.length).all fun q => match t.ctors[q]?, tJ.ctors[q]? with
      | some cb, some cJ => ctorCorrB kp tr b nuser F earlier r a tJ cb cJ
      | _, _ => false
  | _, _, _ => false

def famAtB (earlier : Nat → Bool) (F : Fam) (r : RBlock) : Bool :=
  F.Ds.length == r.b.nparams && F.lv.length == r.b.uvars &&
  equivB b.level (r.b.level.inst F.lv) &&
  F.Ds.all (fun D => !mentions (keyHidden tr b nuser) D) &&
  (List.range r.b.ntypes).all fun σ =>
    (List.range tr.aux.length).any (keyRelB tr F r · σ) &&
    (List.range tr.aux.length).all fun g => keyRefB tr b F r g σ || slotCorrB kp tr b nuser earlier F r g σ

def coveredB (rec : List RBlock) (fams : List Fam) (g : Nat) : Bool :=
  (List.range fams.length).any fun j => match fams[j]? with
    | some F => match rec[F.ri]? with
      | some r => (List.range r.b.ntypes).any (keyRelB tr F r g ·)
      | none => false
    | none => false

def ctorReadyB (earlier : Nat → Bool) (c : SCtor) : Bool :=
  (List.range tr.aux.length).all fun g => match tr.aux[g]? with
    | some a => !mentions [a.name] c.type || earlier g
    | none => true

end

def recIdx (rec : List RBlock) (J : Name) : Option Nat :=
  (List.range rec.length).find? fun i =>
    (List.range rec[i]!.nuser).any fun d => (rec[i]!.b.types[d]!).name == J

/-! ### `elimK`: the kernel's nested elimination on its own terms (O-H2c) -/

structure IndK where
  lps : List Name
  nparams : Nat
  all : List Name
  type : Expr
  ctors : List (Name × Expr)

def indKOf (ds : List Declaration) (I : Name) : Option IndK :=
  ds.foldl (fun acc d => match d with
    | .inductDecl lps nps tys _ => match tys.find? (·.name == I) with
      | some t => some { lps, nparams := nps, all := tys.map (·.name), type := t.type,
                         ctors := t.ctors.map fun c => (c.name, c.type) }
      | none => acc
    | _ => acc) none

def eqK : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar a, .fvar b => a.name == b.name
  | .mvar a, .mvar b => a.name == b.name
  | .sort u, .sort v => levelEqK u v
  | .const c us, .const d vs => c == d && levelsEqK us vs
  | .app f a, .app g b => eqK f g && eqK a b
  | .lam _ t b _, .lam _ t' b' _ => eqK t t' && eqK b b'
  | .forallE _ t b _, .forallE _ t' b' _ => eqK t t' && eqK b b'
  | .letE _ t v b nd, .letE _ t' v' b' nd' => eqK t t' && eqK v v' && eqK b b' && nd == nd'
  | .lit l, .lit l' => l == l'
  | .mdata m e, .mdata m' e' => m.entries == m'.entries && eqK e e'
  | .proj s i e, .proj s' i' e' => s == s' && i == i' && eqK e e'
  | _, _ => false

def hasLocalE (d : Nat) : Expr → (k : Nat := 0) → Bool
  | .bvar i, k => decide (k ≤ i) && decide (i < k + d)
  | .app f a, k => hasLocalE d f k || hasLocalE d a k
  | .lam _ t b _, k => hasLocalE d t k || hasLocalE d b (k + 1)
  | .forallE _ t b _, k => hasLocalE d t k || hasLocalE d b (k + 1)
  | .letE _ t v b _, k => hasLocalE d t k || hasLocalE d v k || hasLocalE d b (k + 1)
  | .mdata _ e, k => hasLocalE d e k
  | .proj _ _ e, k => hasLocalE d e k
  | _, _ => false

def lowerE (d : Nat) : Expr → (k : Nat := 0) → Expr
  | .bvar i, k => .bvar (if i < k then i else i - d)
  | .app f a, k => .app (lowerE d f k) (lowerE d a k)
  | .lam x t b bi, k => .lam x (lowerE d t k) (lowerE d b (k + 1)) bi
  | .forallE x t b bi, k => .forallE x (lowerE d t k) (lowerE d b (k + 1)) bi
  | .letE x t v b nd, k => .letE x (lowerE d t k) (lowerE d v k) (lowerE d b (k + 1)) nd
  | .mdata m e, k => .mdata m (lowerE d e k)
  | .proj s i e, k => .proj s i (lowerE d e k)
  | e, _ => e

def appsK (f : Expr) (as : List Expr) : Expr := as.foldl .app f

def paramsK : Nat → Expr → Option (List (Name × Expr × BinderInfo) × Expr)
  | 0, e => some ([], e)
  | n + 1, .forallE x t b bi => (paramsK n b).map fun (Ps, e) => ((x, t, bi) :: Ps, e)
  | _, _ => none

def forallTelK (Ps : List (Name × Expr × BinderInfo)) (e : Expr) : Expr :=
  Ps.foldr (fun (x, t, bi) b => .forallE x t b bi) e

def instPisK : Expr → List Expr → Option Expr
  | e, [] => some e
  | .forallE _ _ b _, D :: Ds => instPisK (instE b D) Ds
  | _, _ => none

/-! #### The kernel's levels on the auxiliary types

The kernel builds an auxiliary type's constructors by instantiating a container's constructor types at the occurrence's
levels (`instantiate_lparams`), and `instantiate` rebuilds a `max` or `imax` with `mk_max`/`mk_imax` when a child
changed by pointer (level.cpp 268-275), so the levels it produces depend on which level objects it allocated. Which
later occurrences share an auxiliary type is decided by `is_equal` on those levels. Spec_K does not recompute them:
the kernel's recursor carries them. `restore_nested` gives every recursor of the block its motives (one per type of
the translation, auxiliary ones included, in order) and minor premises (one per constructor, in order) with each
auxiliary constructor's fields and result indices as the kernel instantiated them, nested occurrences restored to
their keys. Spec_K computes each auxiliary type's shape as before and takes every level from the kernel's term at the
same position (`ovK`); where the two differ in shape it keeps its own term, which can cost admission and never
soundness (`NestedWF` and the pins check the result, and Spec compares levels up to equivalence). -/

def ovNone : Expr := .bvar 0
def kFn : Expr → Expr | .app f _ => f | _ => ovNone
def kArg : Expr → Expr | .app _ a => a | _ => ovNone
def kDom : Expr → Expr | .forallE _ t _ _ => t | .lam _ t _ _ => t | _ => ovNone
def kBody : Expr → Expr | .forallE _ _ b _ => b | .lam _ _ b _ => b | _ => ovNone
def kLetT : Expr → Expr | .letE _ t _ _ _ => t | _ => ovNone
def kLetV : Expr → Expr | .letE _ _ v _ _ => v | _ => ovNone
def kLetB : Expr → Expr | .letE _ _ _ b _ => b | _ => ovNone
def kMd : Expr → Expr | .mdata _ e => e | k => k
def kProj : Expr → Expr | .proj _ _ e => e | _ => ovNone

def ovLvls (c : Name) (ls : List Level) : Expr → List Level
  | .const c' ls' => if c == c' && ls.length == ls'.length then ls' else ls
  | _ => ls

def ovSort (l : Level) : Expr → Level
  | .sort l' => l'
  | _ => l

def ovK : Expr → Expr → Expr
  | .const c ls, k => .const c (ovLvls c ls k)
  | .sort l, k => .sort (ovSort l k)
  | .app f a, k => .app (ovK f (kFn k)) (ovK a (kArg k))
  | .lam x t b bi, k => .lam x (ovK t (kDom k)) (ovK b (kBody k)) bi
  | .forallE x t b bi, k => .forallE x (ovK t (kDom k)) (ovK b (kBody k)) bi
  | .letE x t v b nd, k => .letE x (ovK t (kLetT k)) (ovK v (kLetV k)) (ovK b (kLetB k)) nd
  | .mdata m e, k => .mdata m (ovK e (kMd k))
  | .proj s i e, k => .proj s i (ovK e (kProj k))
  | e, _ => e

def ovArgsK : Expr → List Expr → Expr
  | .app f a, ks => .app (ovArgsK f ks.tail) (ovK a (ks.headD ovNone))
  | e, _ => e

def stripPisK : Expr → Expr
  | .forallE _ _ b _ => stripPisK b
  | e => e

def ovCtorK : Expr → Expr → Expr
  | .forallE x t b bi, k => .forallE x (ovK t (kDom k)) (ovCtorK b (kBody k)) bi
  | .letE x t v b nd, k => match k with
    | .letE _ t' v' b' _ => .letE x (ovK t t') (ovK v v') (ovCtorK b b') nd
    | _ => .letE x t v (ovCtorK b k) nd
  | .mdata m e, k => .mdata m (ovCtorK e k)
  | e, k => ovArgsK e (spine (stripPisK k)).2.dropLast.reverse

def ovSkipK (f : Expr → Expr) : Nat → Expr → Expr
  | 0, e => f e
  | n + 1, .forallE x t b bi => .forallE x t (ovSkipK f n b) bi
  | _, e => e

def ovCtorsK (nps : Nat) : List Expr → List Constructor → List Constructor
  | ms, c :: cs => { c with type := ovSkipK (ovCtorK · (ms.headD ovNone)) nps c.type } :: ovCtorsK nps ms.tail cs
  | _, [] => []

def ovTypeK (ov : List Expr × List Expr) (nps : Nat) (ts : Array InductiveType) (t : InductiveType) : InductiveType :=
  { t with
    type := ovSkipK (ovK · (ov.1.getD ts.size ovNone)) nps t.type,
    ctors := ovCtorsK nps (ov.2.drop (ts.toList.map (·.ctors.length)).sum) t.ctors }

def pisDomsK : Nat → Expr → List Expr
  | n + 1, .forallE _ t b _ => t :: pisDomsK n b
  | _, _ => []

def recOvK (recs : List KRec) (tys : List InductiveType) (nps : Nat) : List Expr × List Expr :=
  match tys.head?.bind fun t => recs.find? (·.name == t.name.str "rec") with
  | none => ([], [])
  | some r =>
    let nmot := recs.length
    let ds := pisDomsK (nps + nmot + (recs.map (·.rules.length)).sum) r.type
    ((ds.drop nps).take nmot, ds.drop (nps + nmot))

structure ElimStK where
  types : Array InductiveType
  aux : Array (Expr × Name) := #[]
  nextIdx : Nat := 1
  ov : List Expr × List Expr := ([], [])

abbrev EMK := StateT ElimStK (Except String)

def uniqueNameK (contains : Name → Bool) (base : Name) : EMK Name := do
  let s ← get
  let rec loop : Nat → Nat → Except String (Name × Nat)
    | 0, _ => .error "no fresh name"
    | fuel + 1, i =>
      let r := appendIdx base i
      if contains r then loop fuel (i + 1) else .ok (r, i)
  match loop 10000 s.nextIdx with
  | .ok (r, i) => do set { s with nextIdx := i + 1 }; return r
  | .error e => throw e

variable (indK : Name → Option IndK) (contains : Name → Bool) (lvls : List Level) in
def replaceIfNestedK (Ps : List (Name × Expr × BinderInfo)) (d : Nat) (e : Expr) : EMK (Option Expr) := do
  let (h, args) := spine e
  if args.isEmpty then return none
  let .const I I_lvls := h | return none
  let some info := indK I | return none
  if info.nparams > args.length then return none
  let Ds := args.take info.nparams
  let names := (← get).types.toList.map (·.name)
  unless Ds.any (mentionsE names) do return none
  if Ds.any (hasLocalE d) then
    throw s!"invalid nested inductive datatype '{I}', nested inductive datatypes parameters \
      cannot contain local variables."
  let rest := args.drop info.nparams
  let vars := (List.range Ps.length).reverse.map fun j => Expr.bvar (d + j)
  let DsN := Ds.map (lowerE d)
  let key := appsK (.const I I_lvls) DsN
  if let some (_, a) := (← get).aux.toList.find? (eqK ·.1 key) then
    return some (appsK (.const a lvls) (vars ++ rest))
  let mut result := none
  for J in info.all do
    let some Jinfo := indK J | throw "unknown block member"
    let auxJ ← uniqueNameK contains (`_nested ++ J)
    let some Jty := instPisK (instLE Jinfo.lps I_lvls Jinfo.type) DsN | throw "ill-formed"
    modify fun s => { s with aux := s.aux.push (appsK (.const J I_lvls) DsN, auxJ) }
    if J == I then result := some (appsK (.const auxJ lvls) (vars ++ rest))
    let ctors ← Jinfo.ctors.mapM fun (c, cty) => do
      let some body := instPisK (instLE Jinfo.lps I_lvls cty) DsN | throw "ill-formed"
      return ({ name := c.replacePrefix J auxJ, type := forallTelK Ps body } : Constructor)
    modify fun s => { s with
      types := s.types.push (ovTypeK s.ov Ps.length s.types
        { (default : InductiveType) with name := auxJ, type := forallTelK Ps Jty, ctors }) }
  return result

variable (indK : Name → Option IndK) (contains : Name → Bool) (lvls : List Level) in
def replaceAllK (Ps : List (Name × Expr × BinderInfo)) : Expr → Nat → EMK Expr
  | e, d => do
    if let some r ← replaceIfNestedK indK contains lvls Ps d e then return r
    match e with
    | .app f a => return .app (← replaceAllK Ps f d) (← replaceAllK Ps a d)
    | .lam x t b bi => return .lam x (← replaceAllK Ps t d) (← replaceAllK Ps b (d + 1)) bi
    | .forallE x t b bi => return .forallE x (← replaceAllK Ps t d) (← replaceAllK Ps b (d + 1)) bi
    | .letE x t v b nd =>
      return .letE x (← replaceAllK Ps t d) (← replaceAllK Ps v d) (← replaceAllK Ps b (d + 1)) nd
    | .mdata m e => return .mdata m (← replaceAllK Ps e d)
    | .proj s i e => return .proj s i (← replaceAllK Ps e d)
    | e => return e

variable (indK : Name → Option IndK) (contains : Name → Bool) (lvls : List Level) (nps : Nat) in
def elimLoopK : Nat → Nat → EMK Unit
  | 0, _ => throw "deep recursion: ElimNestedInductive.run.loop"
  | fuel + 1, i => do
    let s ← get
    if h : i < s.types.size then
      let t := s.types[i]
      let ctors ← t.ctors.mapM fun c => do
        let some (Ps, body) := paramsK nps c.type |
          throw "invalid inductive datatype declaration, incorrect number of parameters"
        return { c with type := forallTelK Ps (← replaceAllK indK contains lvls Ps body 0) }
      modify fun s => { s with types := s.types.set! i { t with ctors } }
      elimLoopK fuel (i + 1)
    else return

structure ElimK where
  types : List InductiveType
  aux : List (Expr × Name)

def elimK (indK : Name → Option IndK) (contains : Name → Bool) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (ov : List Expr × List Expr) (fuel : Nat := 100000) : Except String ElimK := do
  let (_, s) ← (elimLoopK indK contains (lps.map .param) nps fuel 0).run { types := tys.toArray, ov }
  return { types := s.types.toList, aux := s.aux.toList }

def elimE (E : List KDecl) (env : VEnv) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Option ElimK :=
  (elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps)).toOption

/-! ### Certificates

The kernel types a nested occurrence's arguments once, after restoration, in `new_env` (inductive.cpp 1301-1312 at
v4.36.0), where a constructor's type may contain the very argument being checked (`T.a : Ph1 T D → T` with `D`
naming `T.a`). No derivation of Lean's declarative judgment types such a `D` there; Spec reads it through a
certificate instead (`kernelDs`, `CertsOK`, Spec/Cert.lean): an acyclic `D♭` with `D ≡ D♭` in `certEnv`. Spec_K
proposes the certificate here. Nothing below is trusted: `NestedWF` decides it, and a wrong or missing proposal costs
admission, never soundness. -/

def cyclicNamesK (tr : Translated) (b : SBlock) (nuser : Nat) (recNs : List Name) : List Name :=
  let ctors := (b.types.take nuser).flatMap (·.ctors)
  let names := ctors.map (·.name) ++ recNs
  let step (x : Name) : List Name := match ctors.find? (·.name == x) with
    | some c => names.filter fun y =>
        tr.aux.any fun a => mentions [a.name] c.type && (headArgs a.key).2.any (mentions [y])
    | none => []
  let reach (x : Name) : List Name :=
    (List.range ctors.length).foldl (fun S _ => (S ++ S.flatMap step).eraseDups) (step x)
  recNs ++ (ctors.filter fun c => let R := reach c.name; R.contains c.name || R.any recNs.contains).map (·.name)

def firstK {α : Type} : List (Option (Option α)) → Option (Option α)
  | [] => some none
  | none :: _ => none
  | some none :: cs => firstK cs
  | some (some c) :: _ => some (some c)

def subtermsK : Expr → Nat → List (Expr × Nat)
  | e@(.app f a), d => (e, d) :: (subtermsK f d ++ subtermsK a d)
  | e@(.lam _ t b _), d => (e, d) :: (subtermsK t d ++ subtermsK b (d + 1))
  | e@(.forallE _ t b _), d => (e, d) :: (subtermsK t d ++ subtermsK b (d + 1))
  | e@(.letE _ t v b _), d => (e, d) :: (subtermsK t d ++ subtermsK v d ++ subtermsK b (d + 1))
  | e@(.mdata _ x), d => (e, d) :: subtermsK x d
  | e@(.proj _ _ x), d => (e, d) :: subtermsK x d
  | e, d => [(e, d)]

def writtenArgsK (heads : List Name) (i : Nat) (e : Expr) : List Expr :=
  (subtermsK e 0).filterMap fun (s, d) => match spine s with
    | (.const h _, as) =>
      if heads.contains h then (as[i]?).bind fun X => if hasLocalE d X then none else some (lowerE d X) else none
    | _ => none

def fixArgsK (w : List Expr → Expr → Option Expr) (fx : Nat → Expr → Expr → Option (Option Expr)) (Γ : List Expr) :
    Nat → Expr → List Expr → Option (Option (List Expr))
  | _, _, [] => some (some [])
  | i, T, a :: as => do
    let .forallE _ d c _ ← w Γ T | some none
    let some a' ← fx i d a | some none
    let some as' ← fixArgsK w fx Γ (i + 1) (instE c a') as | some none
    return some (a' :: as')

def acycSubsK (bad : Expr → Bool) (e : Expr) : List Expr :=
  (subtermsK e 0).filterMap fun (s, d) => if bad s || hasLocalE d s then none else some (lowerE d s)

def typedK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool) (Γ : List Expr) (τ e : Expr) :
    Option (Option Expr) :=
  firstK ((acycSubsK bad e).map fun s => do
    let T ← w Γ (← inf Γ s)
    return if eqK T τ then some s else none)

def fixAppK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool)
    (fx : List Expr → Option Expr → Expr → Option (Option Expr)) (Γ : List Expr) (e' : Expr) :
    Option (Option Expr) :=
  if !bad (spine e').1 then do
    let some as' ← fixArgsK w (fun _ d a => fx Γ (some d) a) Γ 0 (← inf Γ (spine e').1) (spine e').2 | some none
    return some (appsK (spine e').1 as')
  else some none

def fixInK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool)
    (fx : List Expr → Option Expr → Expr → Option (Option Expr)) (Γ : List Expr) : Expr → Option (Option Expr)
  | .lam x t b bi => do
    let some t' ← fx Γ none t | some none
    let some b' ← fx (t' :: Γ) none b | some none
    return some (.lam x t' b' bi)
  | .forallE x t b bi => do
    let some t' ← fx Γ none t | some none
    let some b' ← fx (t' :: Γ) none b | some none
    return some (.forallE x t' b' bi)
  | e' => fixAppK w inf bad fx Γ e'

def etaBodyK : Expr → Expr
  | .lam _ _ b _ => b
  | e' => .app (liftE 1 e') (.bvar 0)

def fixHeadK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool)
    (fx : List Expr → Option Expr → Expr → Option (Option Expr)) (Γ : List Expr) (τ? : Option Expr) (e' : Expr) :
    Option (Option Expr) :=
  match τ? with
  | some (.forallE x dom cod bi) => do
    return (← fx (dom :: Γ) (some cod) (etaBodyK e')).map (.lam x dom · bi)
  | _ => fixInK w inf bad fx Γ e'

def whnfOptK (w : List Expr → Expr → Option Expr) (Γ : List Expr) : Option Expr → Option (Option Expr)
  | some τ => (w Γ τ).map some
  | none => some none

def proofCertK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool) (Γ : List Expr) (e : Expr) :
    Option Expr → Option (Option Expr)
  | some τ => do
    let .sort l ← w Γ (← inf Γ τ) | some none
    if levelAlwaysZero l then typedK w inf bad Γ τ e else some none
  | none => some none

def fixStepK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool)
    (fx : List Expr → Option Expr → Expr → Option (Option Expr)) (Γ : List Expr) (τ? : Option Expr) (e : Expr) :
    Option (Option Expr) := do
  let τ? ← whnfOptK w Γ τ?
  match ← proofCertK w inf bad Γ e τ? with
  | some p => return some p
  | none =>
    let e' ← w Γ e
    if !bad e' then return some e' else
    match ← fixHeadK w inf bad fx Γ τ? e' with
    | some r => return some r
    | none => match τ? with
      | some τ => typedK w inf bad Γ τ e
      | none => some none

def fixK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool) :
    Nat → List Expr → Option Expr → Expr → Option (Option Expr)
  | 0, _, _, _ => none
  | n + 1, Γ, τ?, e => if !bad e then some (some e) else fixStepK w inf bad (fixK w inf bad n) Γ τ? e

def certArgK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool)
    (heads : List Name) (n : Nat) (Γ : List Expr) (i : Nat) (τ D : Expr) : Option (Option Expr) :=
  firstK ((D :: writtenArgsK heads i D).map (fixK w inf bad n Γ (some τ)))

def ctorTypeOfK (tys : List InductiveType) (lps : List Name) (typeOf : Name → Option (List Name × Expr)) :
    Name → Option (List Name × Expr) := fun c =>
  match (tys.flatMap (·.ctors)).find? (·.name == c) with
  | some ct => some (lps, ct.type)
  | none => typeOf c

def certK (kp : Soulgem.Spec.KProfile) (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr))
    (rec : List RBlock) (lps : List Name) (n : Nat) (Γ : List Expr) (tys : List InductiveType)
    (tr : Translated) (b : SBlock) (nuser : Nat) (k : Expr) : Option (Option (List VExpr)) :=
  let bad := mentionsE (cyclicNamesK tr b nuser
    ((List.range b.ntypes).map b.recName ++ (auxRecTable b nuser).map (·.2)))
  let (J, Ks) := spine k
  if !Ks.any bad then some none else
  match J with
  | .const Jn _ => do
    let w := whnfK look kv (ctorTypeOfK tys lps typeOf) (siteInfo kp kv.core rec) n
    let inf := inferK look kv (ctorTypeOfK tys lps typeOf) (siteInfo kp kv.core rec) n
    let heads := Jn :: ((indOf rec Jn).map (·.ctors.map (·.1))).getD []
    let some Ds ← fixArgsK w (fun i d D => certArgK w inf bad heads n Γ i d D) Γ 0 (← inf Γ J) Ks
      | some none
    let key ← trF kp look kv typeOf rec lps n Γ (appsK J Ds)
    return some (headArgs key).2
  | _ => some none

def familiesForK (kp : Soulgem.Spec.KProfile) (rec : List RBlock) (tr : Translated) (b : SBlock) (nuser : Nat)
    (certs : Nat → Option (List VExpr)) : List Fam :=
  let n := tr.aux.length
  let runs := (List.range n).foldl (init := ([] : List Fam)) fun fams g => match tr.aux[g]? with
    | some a => match headArgs a.key with
      | (.const J lv, Ds) => match recIdx rec J with
        | some ri => if fams.any (fun F => F.ri == ri && F.lv == lv && F.Ds == Ds) then fams
          else fams ++ [{ ri, lv, Ds }]
        | none => fams
      | _ => fams
    | none => fams
  let rel (F : Fam) : List Nat := match rec[F.ri]? with
    | some r => (List.range n).filter fun g => (List.range r.b.ntypes).any (keyRelB tr F r g ·)
    | none => []
  let covered (i j : Nat) : Bool := match runs[i]?, runs[j]? with
    | some F, some F' => (rel F).all (rel F').contains
    | _, _ => false
  let groups := ((List.range runs.length).filter fun i =>
    !((List.range runs.length).any fun j => j != i && covered i j && (!covered j i || decide (j < i)))).filterMap
      (runs[·]?)
  let certify (F : Fam) : Fam := match rec[F.ri]? with
    | some r =>
      let slots := (List.range n).flatMap fun g =>
        ((List.range r.b.ntypes).filter (keyRelB tr F r g ·)).map (g, ·)
      match slots.findSome? (certs ·.1) with
      | some Ds => { F with Ds, kernelDs := some F.Ds, certSlots := slots }
      | none => F
    | none => F
  let fams := groups.map certify
  let trC := certTr tr rec fams
  let userCtors := (b.types.take nuser).flatMap (·.ctors)
  let passes (done : List Fam) (F : Fam) : Bool := match rec[F.ri]? with
    | some r => famAtB kp trC b nuser (coveredB trC rec done) F r &&
      userCtors.all fun c => !F.Ds.any (mentions [c.name]) || ctorReadyB trC (coveredB trC rec done) c
    | none => false
  let rec order : Nat → List Fam → List Fam → List Fam
    | 0, done, rest => done ++ rest
    | n + 1, done, rest => match rest.findIdx? (passes done) with
      | some i => order n (done ++ [rest[i]!]) (rest.eraseIdx i)
      | none => done ++ rest
  order fams.length [] fams

def trOfK (ud : UDecl) (b : SBlock) (aux : List Aux) : Translated :=
  let ctorsOf (t : SType) : List (Name × VExpr) := t.ctors.map fun c => (c.name, c.type)
  { types := (ud.types.zip b.types).map (fun (u, t) => { u with ctors := ctorsOf t }) ++
      (b.types.drop ud.types.length).map fun t => { name := t.name, type := t.type, ctors := ctorsOf t },
    aux }

def nestedE (m : KMode) (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock)
    (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) :
    Option (UDecl × Translated × SBlock × List Fam) := do
  let kv := recViewG m core E rec
  let typeOf := typeOfEnvV kv.small env
  let ud ← udOfK m.prof n (defValOf E) kv typeOf rec lps nps tys
  let et ← elimE E env lps nps tys recs
  let b ← buildK m.prof n (defValOf E) kv typeOf rec lps nps et.types
  guard (ud.types.length ≤ b.types.length)
  let (Ps, _) ← tys.head?.bind fun t => paramsK nps t.type
  let typeOf' : Name → Option (List Name × Expr) := fun c =>
    match et.types.find? (·.name == c) with
    | some t => some (lps, t.type)
    | none => typeOf c
  let aux ← et.aux.mapM fun (k, a) => do
    return ({ key := ← trF m.prof (defValOf E) kv typeOf' rec lps n (Ps.map (·.2.1)).reverse k, name := a } : Aux)
  guard (aux.all fun a => match (headArgs a.key).1 with
    | .const C _ => (RBlock.find rec C).isSome
    | _ => false)
  let tr := trOfK ud b aux
  let certs ← et.aux.mapM fun (k, _) =>
    certK m.prof (defValOf E) kv typeOf' rec lps n (Ps.map (·.2.1)).reverse tys tr b ud.types.length k
  return (ud, tr, b, familiesForK m.prof rec tr b ud.types.length fun g => (certs[g]?).bind id)

def indParamsOf (ds : List Declaration) (c : Name) : Option Nat :=
  ds.foldl (fun acc d => match d with
    | .inductDecl _ nps tys _ => if tys.any (·.name == c) then some nps else acc
    | _ => acc) none

def nestedAppK (np : Name → Option Nat) (ns : List Name) (e : Expr) : Bool :=
  match spine e with
  | (.const c _, as) => match np c with
    | some np => decide (np ≤ as.length) && (as.take np).any (mentionsE ns)
    | none => false
  | _ => false

def hasNestedK (np : Name → Option Nat) (ns : List Name) : Expr → Bool
  | e@(.app f a) => nestedAppK np ns e || hasNestedK np ns f || hasNestedK np ns a
  | .lam _ t b _ => hasNestedK np ns t || hasNestedK np ns b
  | .forallE _ t b _ => hasNestedK np ns t || hasNestedK np ns b
  | .letE _ t v b _ => hasNestedK np ns t || hasNestedK np ns v || hasNestedK np ns b
  | .mdata _ e => hasNestedK np ns e
  | .proj _ _ e => hasNestedK np ns e
  | _ => false

def notNestedP (np : Name → Option Nat) (nps : Nat) (tys : List InductiveType) : Bool :=
  tys.all fun t => t.ctors.all fun c => match dropPis nps c.type with
    | some e => !hasNestedK np (tys.map (·.name)) e
    | none => false

def notNested (E : List KDecl) (nps : Nat) (tys : List InductiveType) : Bool :=
  notNestedP (indParamsOf (E.map KDecl.decl)) nps tys

def nestedPinB (m : KMode) (tk : List Name → Expr → Option VExpr) (recs : List KRec) (tr : Translated) (b : SBlock)
    (nuser : Nat) (n : Name) : Bool :=
  let outs := nestedRecs m.prof tr b nuser
  let sm := nestedSmall m b n
  recs.length == outs.length && outs.all (fun o => recs.any (·.name == o.name)) &&
  recs.all fun r =>
    match (List.range outs.length).find? (fun d => (outs[d]?.map (·.name)) == some r.name) with
    | none => false
    | some d =>
      match outs[d]? with
      | none => false
      | some o =>
        let cs := (b.types[d]!).ctors
        r.name == o.name && r.lps.length == (if sm then b.uvars else b.recUvars m.prof) &&
          pinEq ((tk r.lps r.type).map annNorm)
            (annNorm (if sm then o.type.instL (.zero :: ownLevels b.uvars) else o.type)) &&
          r.rules.length == (if m.ruled n then o.rules.length else 0) &&
          r.rules.length == (if m.ruled n then cs.length else 0) &&
          (List.range (if m.ruled n then cs.length else 0)).all fun q => match r.rules[q]?, o.rules[q]? with
            | some (cn, nf, rhs), some (cn', rhs') =>
              cn == cn' && nf == (cs[q]!).fields.length && pinEq ((tk r.lps rhs).map annNorm) (annNorm rhs')
            | _, _ => false

def nestedPin (m : KMode) (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) (tr : Translated) (b : SBlock) (nuser : Nat) : Bool :=
  let rb : RBlock := { b, nuser, tr }
  nestedPinB m (trClosed m.prof n E (recViewG m core (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (rec ++ [rb])) env rec) recs
    tr b nuser ((tys.head?.map (·.name)).getD .anonymous)

theorem recPinG_k436 (tr : List Name → Expr → Option VExpr) (b : SBlock) (recs : List KRec) (uv : Nat)
    (f : VExpr → VExpr) (n : Name) : recPinG .k436 tr b recs uv f n =
    (recs.length == b.ntypes && (List.range b.ntypes).all (fun d => recs.any (·.name == b.recName d)) &&
    recs.all fun r =>
      match (List.range b.ntypes).find? (fun d => r.name == b.recName d) with
      | none => false
      | some d =>
        let cs := (b.types[d]!).ctors
        r.name == b.recName d && r.lps.length == uv &&
          pinEq ((tr r.lps r.type).map annNorm) (annNorm (f (b.recType .k436 d))) &&
          r.rules.length == cs.length && (List.range cs.length).all fun q =>
            match r.rules[q]? with
            | none => false
            | some (cn, nf, rhs) =>
              cn == (cs[q]!).name && nf == (cs[q]!).fields.length &&
                pinEq ((tr r.lps rhs).map annNorm) (annNorm (f (b.ruleRhs .k436 d q)))) := rfl

theorem recPinB_k436 (tr : List Name → Expr → Option VExpr) (tys : List InductiveType) (nps : Nat) (b : SBlock)
    (recs : List KRec) : recPinB .k436 tr tys nps b recs =
    if b.large && rawSmall b tys nps then
      recPinG .k436 tr b recs b.uvars (·.instL (.zero :: ownLevels b.uvars)) ((tys.head?.map (·.name)).getD .anonymous)
    else recPinG .k436 tr b recs (b.recUvars .k436) id ((tys.head?.map (·.name)).getD .anonymous) := rfl

theorem coreRecPinB_k436 (tr : List Name → Expr → Option VExpr) (base : VEnv) (d : Declaration) (recs : List KRec) :
    coreRecPinB .k436 tr base d recs =
    match d with
    | .inductDecl _ _ [t] _ =>
      match recs, base.constants (.str t.name "rec"), coreRecRule t.name with
      | [r], some ci, some (cn, nf, rhsV) =>
        r.name == .str t.name "rec" && r.lps.length == ci.uvars &&
        pinEq (tr r.lps r.type) ci.type &&
        match r.rules with
        | [(rcn, rnf, rhs)] => rcn == cn && rnf == nf && pinEq (tr r.lps rhs) rhsV
        | _ => false
      | _, _, _ => false
    | _ => recs.isEmpty := rfl

theorem nestedPinB_k436 (tk : List Name → Expr → Option VExpr) (recs : List KRec) (tr : Translated) (b : SBlock)
    (nuser : Nat) (n : Name) : nestedPinB .k436 tk recs tr b nuser n =
    let outs := nestedRecs .k436 tr b nuser
    recs.length == outs.length && outs.all (fun o => recs.any (·.name == o.name)) &&
    recs.all fun r =>
      match (List.range outs.length).find? (fun d => (outs[d]?.map (·.name)) == some r.name) with
      | none => false
      | some d =>
        match outs[d]? with
        | none => false
        | some o =>
          let cs := (b.types[d]!).ctors
          r.name == o.name && r.lps.length == b.recUvars .k436 &&
            pinEq ((tk r.lps r.type).map annNorm) (annNorm o.type) &&
            r.rules.length == o.rules.length && r.rules.length == cs.length &&
            (List.range cs.length).all fun q => match r.rules[q]?, o.rules[q]? with
              | some (cn, nf, rhs), some (cn', rhs') =>
                cn == cn' && nf == (cs[q]!).fields.length && pinEq ((tk r.lps rhs).map annNorm) (annNorm rhs')
              | _, _ => false := rfl

theorem nestedPin_k436 (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock)
    (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) (tr : Translated) (b : SBlock)
    (nuser : Nat) : nestedPin .k436 core n E env rec lps nps tys recs tr b nuser =
    nestedPinB .k436 (trClosed .k436 n E (recViewG .k436 core (E ++ [⟨.inductDecl lps nps tys false, recs⟩])
      (rec ++ [({ b, nuser, tr } : RBlock)])) env rec) recs tr b nuser ((tys.head?.map (·.name)).getD .anonymous) := rfl

/-! ## The log's reads

The kernel checks entry `i` of the log against the environment entries `0..i-1` built from empty; Spec_K's
environment starts at `base`. These `Bool`s read the stated declaration and the log `E` where the kernel reads them.
No proof reads them (`AdmitsK.toAdmits` drops them); they only refuse. -/

def uniformOccK (ns : List Name) (lvls : List Level) (np : Nat) : Expr → Nat → Bool
  | e@(.app f a), off =>
    match e.getAppFn with
    | .const c ls =>
      if ns.contains c && e.getAppNumArgs ≤ np then
        e.getAppNumArgs == np && np ≤ off && levelsEqK ls lvls &&
          (List.range np).all fun i => match e.getAppArgs[i]! with
            | .bvar j => j == off - 1 - i
            | _ => false
      else uniformOccK ns lvls np f off && uniformOccK ns lvls np a off
    | _ => uniformOccK ns lvls np f off && uniformOccK ns lvls np a off
  | .const c ls, _ => !ns.contains c || (np == 0 && levelsEqK ls lvls)
  | .lam _ t b _, off => uniformOccK ns lvls np t off && uniformOccK ns lvls np b (off + 1)
  | .forallE _ t b _, off => uniformOccK ns lvls np t off && uniformOccK ns lvls np b (off + 1)
  | .letE _ t v b _, off =>
    uniformOccK ns lvls np t off && uniformOccK ns lvls np v off && uniformOccK ns lvls np b (off + 1)
  | .mdata _ x, off => uniformOccK ns lvls np x off
  | .proj _ _ x, off => uniformOccK ns lvls np x off
  | _, _ => true

def uniformK (lps : List Name) (nps : Nat) (tys : List InductiveType) : Bool :=
  tys.all fun t => t.ctors.all fun c => uniformOccK (tys.map (·.name)) (lps.map .param) nps c.type 0

def declNamesK (k : KDecl) : List Name :=
  match k.decl with
  | .axiomDecl v => [v.name]
  | .defnDecl v => [v.name]
  | .thmDecl v => [v.name]
  | .opaqueDecl v => [v.name]
  | .quotDecl => quotNamesK
  | .inductDecl _ _ tys _ => tys.flatMap (fun t => t.name :: t.ctors.map (·.name)) ++ k.recs.map (·.name)
  | .mutualDefnDecl vs => vs.map (·.name)

def declaredK (E : List KDecl) (c : Name) : Bool := E.any fun k => (declNamesK k).contains c

/-! The log-reading Bools below take the set of declared names as a predicate `ok` (the `…P` forms) so that
this text can be evaluated with a hash set; Spec_K's premises are the forms at `declaredK E`. -/

def scopeKP (ok : Name → Bool) (own : List Name) : Expr → Bool
  | .const c _ => ok c || own.contains c
  | .app f a => scopeKP ok own f && scopeKP ok own a
  | .lam _ t b _ => scopeKP ok own t && scopeKP ok own b
  | .forallE _ t b _ => scopeKP ok own t && scopeKP ok own b
  | .letE _ t v b _ => scopeKP ok own t && scopeKP ok own v && scopeKP ok own b
  | .mdata _ e => scopeKP ok own e
  | .proj S _ e => ok S && scopeKP ok own e
  | _ => true

def scopeK (E : List KDecl) (own : List Name) : Expr → Bool := scopeKP (declaredK E) own

def stagesKP (ok : Name → Bool) : Declaration → Bool
  | .axiomDecl v => scopeKP ok [] v.type
  | .defnDecl v => scopeKP ok [] v.type && scopeKP ok [] v.value
  | .thmDecl v => scopeKP ok [] v.type && scopeKP ok [] v.value
  | .opaqueDecl v => scopeKP ok [] v.type && scopeKP ok [] v.value
  | .inductDecl _ _ tys _ =>
    tys.all (fun t => scopeKP ok [] t.type) &&
      tys.all fun t => t.ctors.all fun c => scopeKP ok (tys.map (·.name)) c.type
  | .quotDecl => true
  | .mutualDefnDecl vs => vs.all fun v => scopeKP ok [] v.type && scopeKP ok [] v.value

def stagesK (E : List KDecl) : Declaration → Bool := stagesKP (declaredK E)

def stagesNestedKP (ok : Name → Bool) (et : ElimK) : Bool :=
  et.types.all (fun t => scopeKP ok [] t.type) &&
    et.types.all fun t => t.ctors.all fun c => scopeKP ok (et.types.map (·.name)) c.type

def stagesNestedK (E : List KDecl) (env : VEnv) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Bool :=
  match elimE E env lps nps tys recs with
  | some et => stagesNestedKP (declaredK E) et
  | none => false

def freshKP (ok : Name → Bool) (k : KDecl) : Bool := (declNamesK k).all fun c => !ok c

def freshK (E : List KDecl) (k : KDecl) : Bool := freshKP (declaredK E) k

def eqShapeOf : Option Declaration → Bool
  | some (.inductDecl [u] _ tys _) =>
    match tys.find? (·.name == `Eq) with
    | some t =>
      match t.ctors with
      | [c] =>
        let U : Level := .param u
        eqK t.type (.forallE `α (.sort U) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (.sort .zero) .default)
          .default) .implicit) &&
        eqK c.type (.forallE `α (.sort U) (.forallE `a (.bvar 0)
          (mkApp3 (.const `Eq [U]) (.bvar 1) (.bvar 0) (.bvar 0)) .default) .implicit)
      | _ => false
    | none => false
  | _ => false

def eqShapeK (E : List KDecl) : Bool := eqShapeOf ((E.find? fun k => (declNamesK k).contains `Eq).map KDecl.decl)

def quotK (E : List KDecl) : Bool :=
  quotInK E || (eqShapeK E && quotNamesK.all fun c => !declaredK E c)

def coreLogK (E : List KDecl) (k : KDecl) : Bool :=
  match k.decl with
  | .quotDecl => quotK E
  | .inductDecl lps nps tys _ =>
    freshK E k && stagesK E k.decl && notNested E nps tys && uniformK lps nps tys
  | .axiomDecl _ => freshK E k && stagesK E k.decl
  | _ => false

/-! ### String literals inside the consuming steps

Every `AdmitsK` step consumes one kernel declaration, which keeps `specK_env_unique` true, so a string literal's
introduction and its equation are functions of the log inside the step that reads the declaration. Before the step
computes its image, each literal of the declaration's terms that is not yet a constant is introduced (`LitsIntro`:
`Admits.opaque` at `litVal s`). After it, each literal of the log that has just become ready, the literal and every
constant of `strC s` declared, is equated (`LitsEq`: `Admits.litEq`); the declaration's own new literals that are
ready already are equated before the check (`LitsPre`). Which literals are introduced and equated is a function of
the log (`declLits`, `litsNew`), read from the declarations and never from the kernel's recursors;
`LitsIntro.functional` and `LitsEq.functional` make the environment one as well. -/

def exprLits : Expr → List String
  | .lit (.strVal s) => [s]
  | .app f a => exprLits f ++ exprLits a
  | .lam _ t b _ => exprLits t ++ exprLits b
  | .forallE _ t b _ => exprLits t ++ exprLits b
  | .letE _ t v b _ => exprLits t ++ exprLits v ++ exprLits b
  | .mdata _ e => exprLits e
  | .proj _ _ e => exprLits e
  | _ => []

def declTerms : Declaration → List Expr
  | .axiomDecl v => [v.type]
  | .defnDecl v => [v.type, v.value]
  | .thmDecl v => [v.type, v.value]
  | .opaqueDecl v => [v.type, v.value]
  | .mutualDefnDecl vs => vs.flatMap fun v => [v.type, v.value]
  | .inductDecl _ _ tys _ => declTypes tys
  | .quotDecl => []

def declLits (d : Declaration) : List String := ((declTerms d).flatMap exprLits).eraseDups

def vconstNames : VExpr → List Name
  | .const c _ => [c]
  | .app f a => vconstNames f ++ vconstNames a
  | .lam t b => vconstNames t ++ vconstNames b
  | .forallE t b => vconstNames t ++ vconstNames b
  | _ => []

def litReady (env : VEnv) (s : String) : Bool :=
  (env.constants (litName s)).isSome && (vconstNames (strC s)).all fun c => (env.constants c).isSome

def litReadyQ (env : VEnv) (s : String) : Bool :=
  (env.constants (litNameQ s)).isSome && (vconstNames (strCQ s)).all fun c => (env.constants c).isSome

def litReadyG (env : VEnv) (s : String) : Bool := litReady env s || litReadyQ env s

/-! #### The literal's three roots

A literal is introduced under `_lit` where the template types, else under `_litq` where the template with its proof
positions replaced by slot constants types, else under `_litv`, opaque at no template, where `String` has a closed
inhabitant. The kernel reads only `String` to type a literal, so a log whose `Eq.refl`, `Fin.mk` proofs or `String`
closure are not Prelude's still has its literals accepted. A slot is an opaque constant at its type, the next binder
domain of the log's own `Fin.mk`, `Char.mk` or `String.ofByteArray`, a proposition with a proof; `_litp.bnd` is a
definition at the bound the log's `BitVec.ofFin` states. -/

def domAt : VExpr → List VExpr → Option VExpr
  | .forallE A _, [] => some A
  | .forallE _ B, a :: as => domAt (B.inst a) as
  | _, _ => none

def ctorDom (env : VEnv) (c : Name) (args : List VExpr) : Option VExpr :=
  match env.constants c with
  | some ⟨0, t⟩ => domAt t args
  | _ => none

def slotTy (env : VEnv) : Slot → Option VExpr
  | .fin n => ctorDom env ``Fin.mk [slotPf.bnd, natB n]
  | .chr n => ctorDom env ``Char.mk [templValWith slotPf n]
  | .utf s => ctorDom env ``String.ofByteArray [utf8Of (templCharsWith slotPf s)]

def slotsOf (s : String) : List Slot :=
  s.toList.flatMap (fun c => [.fin c.toNat, .chr c.toNat]) ++ [.utf s]

def bndOf (env : VEnv) : Option VExpr :=
  match ctorDom env ``BitVec.ofFin [natB 32] with
  | some (.app _ X) => some X
  | _ => none

def bndVal (X : VExpr) : VDefVal := { name := bndName, uvars := 0, type := natTy, value := X }

inductive BndIntro : VEnv → VEnv → Prop where
  | old {env : VEnv} : (env.constants bndName).isSome = true → BndIntro env env
  | new {env env₁ : VEnv} {X : VExpr} : env.constants bndName = none → bndOf env = some X →
      DefWF env (bndVal X) → env.addConst bndName (bndVal X).toVConstant = some env₁ →
      BndIntro env (env₁.addDefEq (bndVal X).toDefEq)

inductive SlotsIntro : VEnv → List Slot → VEnv → Prop where
  | nil {env : VEnv} : SlotsIntro env [] env
  | old {env env' : VEnv} {k : Slot} {ks : List Slot} : (env.constants k.name).isSome = true →
      SlotsIntro env ks env' → SlotsIntro env (k :: ks) env'
  | new {env env₁ env' : VEnv} {k : Slot} {ks : List Slot} {T : VExpr} : env.constants k.name = none →
      slotTy env k = some T → env.HasType 0 [] T (.sort .zero) → (∃ p, env.HasType 0 [] p T) →
      env.addConst k.name ⟨0, T⟩ = some env₁ → SlotsIntro env₁ ks env' → SlotsIntro env (k :: ks) env'

def LitAbsent (env : VEnv) (s : String) : Prop :=
  env.constants (litName s) = none ∧ env.constants (litNameQ s) = none ∧ env.constants (litNameV s) = none

def QOk (env : VEnv) (s : String) : Prop :=
  ∃ envB envS, BndIntro env envB ∧ SlotsIntro envB (slotsOf s) envS ∧ DefWF envS (litValQ s)

def litsNew (E : List KDecl) (d : Declaration) (envA envB : VEnv) : List String :=
  ((E.map KDecl.decl).flatMap declLits ++ declLits d).eraseDups.filter fun s => litReadyG envB s && !litReadyG envA s

inductive LitsIntro : VEnv → List String → VEnv → Prop where
  | nil {env : VEnv} : LitsIntro env [] env
  | old {env env' : VEnv} {s : String} {ss : List String} : ¬ LitAbsent env s →
      LitsIntro env ss env' → LitsIntro env (s :: ss) env'
  | new {env env₁ env' : VEnv} {s : String} {ss : List String} : LitAbsent env s →
      DefWF env (litVal s) → env.addConst (litVal s).name (litVal s).toVConstant = some env₁ →
      LitsIntro env₁ ss env' → LitsIntro env (s :: ss) env'
  | newQ {env envB envS env₁ env' : VEnv} {s : String} {ss : List String} : LitAbsent env s →
      ¬ DefWF env (litVal s) → BndIntro env envB → SlotsIntro envB (slotsOf s) envS → DefWF envS (litValQ s) →
      envS.addConst (litValQ s).name (litValQ s).toVConstant = some env₁ →
      LitsIntro env₁ ss env' → LitsIntro env (s :: ss) env'
  | newV {env env₁ env' : VEnv} {s : String} {ss : List String} : LitAbsent env s →
      ¬ DefWF env (litVal s) → ¬ QOk env s → (∃ v, env.HasType 0 [] v strTy) →
      env.addConst (litNameV s) ⟨0, strTy⟩ = some env₁ →
      LitsIntro env₁ ss env' → LitsIntro env (s :: ss) env'

inductive LitsEq : VEnv → List String → VEnv → Prop where
  | nil {env : VEnv} : LitsEq env [] env
  | cons {env env' : VEnv} {s : String} {ss : List String} : env.constants (litName s) = some ⟨0, strTy⟩ →
      env.IsDefEq 0 [] (strC s) (templ s) strTy → LitsEq (env.addDefEq (litRule s)) ss env' →
      LitsEq env (s :: ss) env'
  | consQ {env env' : VEnv} {s : String} {ss : List String} : env.constants (litName s) = none →
      env.constants (litNameQ s) = some ⟨0, strTy⟩ →
      env.IsDefEq 0 [] (strCQ s) (templQ s) strTy → LitsEq (env.addDefEq (litRuleQ s)) ss env' →
      LitsEq env (s :: ss) env'

def LitsPre (E : List KDecl) (d : Declaration) (envP env : VEnv) : Prop :=
  ∃ envI, LitsIntro envP (declLits d) envI ∧ LitsEq envI (litsNew E d envP envI) env

/-! ### The literal relations for the K side

Where every literal's `_lit` template types and no constant has a new root (`NoNewRoots`), the relations are those of
the `_lit` case (`LitsPre.toP_templ`, K438/Templ.lean: `LitsPre` gives `LitsPreP`), so a derivation built in an
environment holding the template is the one built without the `_litq` and `_litv` roots. -/

def NoNewRoots (env : VEnv) : Prop :=
  ∀ s, env.constants (litNameQ s) = none ∧ env.constants (litNameV s) = none

inductive LitsIntroP : VEnv → List String → VEnv → Prop where
  | nil {env : VEnv} : LitsIntroP env [] env
  | old {env env' : VEnv} {s : String} {ss : List String} : (env.constants (litName s)).isSome = true →
      LitsIntroP env ss env' → LitsIntroP env (s :: ss) env'
  | new {env env₁ env' : VEnv} {s : String} {ss : List String} : env.constants (litName s) = none →
      DefWF env (litVal s) → env.addConst (litVal s).name (litVal s).toVConstant = some env₁ →
      LitsIntroP env₁ ss env' → LitsIntroP env (s :: ss) env'

inductive LitsEqP : VEnv → List String → VEnv → Prop where
  | nil {env : VEnv} : LitsEqP env [] env
  | cons {env env' : VEnv} {s : String} {ss : List String} : env.constants (litName s) = some ⟨0, strTy⟩ →
      env.IsDefEq 0 [] (strC s) (templ s) strTy → LitsEqP (env.addDefEq (litRule s)) ss env' →
      LitsEqP env (s :: ss) env'

def litsNewP (E : List KDecl) (d : Declaration) (envA envB : VEnv) : List String :=
  ((E.map KDecl.decl).flatMap declLits ++ declLits d).eraseDups.filter fun s => litReady envB s && !litReady envA s

def LitsPreP (E : List KDecl) (d : Declaration) (envP env : VEnv) : Prop :=
  ∃ envI, LitsIntroP envP (declLits d) envI ∧ LitsEqP envI (litsNewP E d envP envI) env

/-! ## Spec_K -/

def LevelPin (m : KMode) (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (tys : List InductiveType) (level : VLevel) : Prop :=
  ∃ t ∈ tys.head?, ∃ Γ l, teleK (whnfK (defValOf E) (recViewG m core E rec) (typeOfEnvV (recViewG m core E rec).small env)
    (siteInfo m.prof core rec) n) n [] t.type = some (Γ, l) ∧ VLevel.ofLevel lps l = some level

inductive AdmitsK (m : KMode) (base : VEnv) : List KDecl → VEnv → List RBlock → Prop where
  | base : AdmitsK m base [] base []
  | core {E env rec k n} : AdmitsK m base E env rec → CoreMatches m.prof (defValOf E) (recViewG m (coreAt base) E rec) env rec base k.decl →
      coreRecPinB m (trClosed m.prof n E (recViewG m (coreAt base) E rec) env rec) base k.decl k.recs = true → coreLogK E k = true →
      (isNonemptyDecl k.decl = true → Core.NonemptyIn m.prof base ∧ recNamedK rec `Nonempty = false) →
      AdmitsK m base (E ++ [k]) env (coreRecK k.decl rec)
  | defn {E envP env env' envQ rec} {dv : DefinitionVal} {ci : VDefVal} : AdmitsK m base E envP rec →
      dv.safety = .safe → DefImage m.prof (defValOf E) (recViewG m (coreAt base) E rec) env rec dv.name dv.levelParams dv.type dv.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.defnDecl dv) = true →
      LitsPre E (.defnDecl dv) envP env → IsLitNameG dv.name = false →
      LitsEq (env'.addDefEq ci.toDefEq) (litsNew E (.defnDecl dv) env (env'.addDefEq ci.toDefEq)) envQ →
      AdmitsK m base (E ++ [⟨.defnDecl dv, []⟩]) envQ rec
  | thm {E envP env env' envQ rec} {tv : TheoremVal} {ci : VDefVal} : AdmitsK m base E envP rec →
      DefImage m.prof (defValOf E) (recViewG m (coreAt base) E rec) env rec tv.name tv.levelParams tv.type tv.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.thmDecl tv) = true →
      LitsPre E (.thmDecl tv) envP env → IsLitNameG tv.name = false →
      LitsEq (env'.addDefEq ci.toDefEq) (litsNew E (.thmDecl tv) env (env'.addDefEq ci.toDefEq)) envQ →
      AdmitsK m base (E ++ [⟨.thmDecl tv, []⟩]) envQ rec
  | opaq {E envP env env' envQ rec} {ov : OpaqueVal} {ci : VDefVal} : AdmitsK m base E envP rec → ov.isUnsafe = false →
      DefImage m.prof (defValOf E) (recViewG m (coreAt base) E rec) env rec ov.name ov.levelParams ov.type ov.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.opaqueDecl ov) = true →
      LitsPre E (.opaqueDecl ov) envP env → IsLitNameG ov.name = false →
      LitsEq env' (litsNew E (.opaqueDecl ov) env env') envQ →
      AdmitsK m base (E ++ [⟨.opaqueDecl ov, []⟩]) envQ rec
  | plain {E envP env env' envπ envQ rec lps nps tys recs n} {b : SBlock} : AdmitsK m base E envP rec →
      buildE m (coreAt base) n E env rec lps nps tys = some b → notNested E nps tys = true → b.WF env →
      b.add m.prof env = some env' →
      plainPin m (coreAt base) n E env rec lps nps tys recs b = true →
      LetTyped m.prof (defValOf E) (recViewG m (coreAt base) E rec) env rec lps b tys →
      uniformK lps nps tys = true → stagesK E (.inductDecl lps nps tys false) = true →
      LitsPre E (.inductDecl lps nps tys false) envP env →
      (∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts m.prof b).map (·.1), IsLitNameG x = false) →
      piEnvK m.prof tys (RBlock.plain b) (plainEnvK m.prof tys b env') = some envπ →
      LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envQ →
      AdmitsK m base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envQ (rec ++ [RBlock.plain b])
  | nested {E envP env env' envπ envQ rec lps nps tys recs n} {ud : UDecl} {b : SBlock} {tr : Translated}
      {fams : List Fam} : AdmitsK m base E envP rec →
      nestedE m (coreAt base) n E env rec lps nps tys recs = some (ud, tr, b, fams) → tr.aux ≠ [] →
      notNested E nps tys = false →
      NestedWF m.prof tr b ud.types.length rec env ud fams → addNested m.prof tr b ud.types.length env = some env' →
      UDeclImage m.prof (defValOf E) (recViewG m (coreAt base) E rec) (addCertified m.prof tr b ud.types.length rec fams env') rec lps
        nps tys ud →
      LevelPin m (coreAt base) n E env rec lps tys b.level →
      (∀ et ∈ elimE E env lps nps tys recs, LetTyped m.prof (defValOf E) (recViewG m (coreAt base) E rec) env rec lps b et.types) →
      nestedPin m (coreAt base) n E env rec lps nps tys recs tr b ud.types.length = true →
      uniformK lps nps tys = true → stagesNestedK E env lps nps tys recs = true →
      LitsPre E (.inductDecl lps nps tys false) envP env →
      (∀ x ∈ (nTypeConsts b ud.types.length ++ nCtorConsts tr b ud.types.length ++
        nRecConsts m.prof tr b ud.types.length).map (·.1), IsLitNameG x = false) →
      piEnvK m.prof tys { b, nuser := ud.types.length, tr } (addCertified m.prof tr b ud.types.length rec fams env') = some envπ →
      LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envQ →
      AdmitsK m base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envQ (rec ++ [{ b, nuser := ud.types.length, tr }])
  | quotU {E env env' rec} : AdmitsK m base E env rec → (∀ c ∈ quotNamesK, base.constants c = none) →
      base.constants `Eq = none → quotInK E = false → quotK E = true →
      env.QuotReady → Spec.addQuotK m.prof env = some env' → AdmitsK m base (E ++ [⟨.quotDecl, []⟩]) env' rec
  | quotAgain {E env rec} : AdmitsK m base E env rec → (∀ c ∈ quotNamesK, base.constants c = none) →
      quotInK E = true → AdmitsK m base (E ++ [⟨.quotDecl, []⟩]) env rec

def AcceptsK (m : KMode) (E : List KDecl) : Prop :=
  ∃ S, Core.Closed S ∧ ∃ env rec, AdmitsK m (Core.coreEnvOfK m.prof S) E env rec

/-! ## Helpers for the meaning theorems -/

def instTel : List VExpr → VExpr → Nat → List VExpr
  | [], _, _ => []
  | A :: As, x, k => A.inst x k :: instTel As x (k + 1)

def ConstsL (P : Name → List VLevel → Prop) : VExpr → Prop
  | .bvar _ => True
  | .sort _ => True
  | .const c us => P c us
  | .app f a => ConstsL P f ∧ ConstsL P a
  | .lam A b => ConstsL P A ∧ ConstsL P b
  | .forallE A b => ConstsL P A ∧ ConstsL P b

def SiteConst (envJ : VEnv) (b : SBlock) (c : Name) (us : List VLevel) : Prop :=
  Dom envJ c ∨ c = b.recName 0 ∨ (c = (b.types[0]!).name ∧ us = ownLevels b.uvars)

def trCore (small : Name → Bool) (has : Name → Bool) (Us : List Name) : Expr → Option VExpr
  | .lit (.byteArrayVal _) => none
  | .lit l => some (litImage has l)
  | .bvar i => some (.bvar i)
  | .sort u => (VLevel.ofLevel Us u).map .sort
  | .const c us => (us.mapM (VLevel.ofLevel Us)).map fun us' => .const c (padL small c .zero us')
  | .app f a => return .app (← trCore small has Us f) (← trCore small has Us a)
  | .lam _ t b _ => return .lam (← trCore small has Us t) (← trCore small has Us b)
  | .forallE _ t b _ => return .forallE (← trCore small has Us t) (← trCore small has Us b)
  | .mdata _ e => trCore small has Us e
  | .letE _ t v b _ => do let _ ← trCore small has Us t; return (← trCore small has Us b).inst (← trCore small has Us v)
  | _ => none

def noProj : Expr → Bool
  | .proj .. => false
  | .app f a => noProj f && noProj a
  | .lam _ t b _ => noProj t && noProj b
  | .forallE _ t b _ => noProj t && noProj b
  | .letE _ t v b _ => noProj t && noProj v && noProj b
  | .mdata _ e => noProj e
  | _ => true

end Soulgem.SpecK
