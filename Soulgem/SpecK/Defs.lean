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

@[expose] public section

/-! # Spec_K: the translation front end (a file that this repository does not hold 7.R)

Spec_K admits a log of the Lean kernel's own declarations by translating each into Spec's term language and
admitting the image with the matching `Admits` step. "The kernel" below is v4.36.0's (leanprover/lean4 611c117b),
and every file range into it cites its sources (src/kernel).

* `TrK look kv env rec Us U Γk Γ e e'`: `e'` is an image of the kernel term `e` (lean4lean's TrExprS shape): typing
  premises on applications, binders and lets; `let` by substitution; literals through `litImage` (a natural number as `natB`, binary through Nat's own recursor; a string as the constant of the root it was introduced under, `litRoot`: `_lit`, `_litq` or `_litv`);
  `mdata` erased; `proj` at the site `siteOf kv.core rec S` (a structure with its eta constructor, a structure whose level
  may be zero, `Iff`, `Nonempty`), at the levels and parameters of the image of the major's kernel type after
  `inferK` and `whnfK`, with image `projImage`. Every image is a function of the term and the inputs
  (`trK_functional` in Sound.lean). `kv : RecView` is the view of the blocks admitted so far (`recView E rec`, built
  from the kernel declarations and Spec's own records): `kv.small c` marks a recursor that the kernel has with no motive level
  (it eliminates into `Prop` only, `rawSmall`), which takes Spec's motive level `0` in front of its levels (`padL`), and
  `kv.iota` gives `whnfK` the recursor's rules, read from Spec's record and never from the kernel's `KRec.rules`, so a
  constructor or literal major of a plain block's recursor reduces. `whnfK` also takes, as the kernel's `whnf` does, structure eta, K, the `Core.coreEnv` recursors, the quotient rule, a projection of a constructor, a theorem's unfolding and a `let` applied to arguments, with the inference they read at the same fuel. `trCore` computes the image of a projection-free term; there a `let`'s image is
  its body's image with the value's substituted (`trK_letE_inst`, `trK_letE_val` in Sound.lean).
* `buildK`: a plain block's record, computed from the kernel declaration, the definitions before it and Spec's own
  constant types. `recPinB` checks Spec's generated recursors against the kernel's, through `annNorm` on binder domains
  (the kernel strips the annotations of the raw stated type, Spec those of the image) and, when `rawSmall` reads the
  stated declaration as eliminating into `Prop` only, at motive level zero; Spec never takes the kernel's
  recursors as its record. `LetTyped`: every stated type with a `let` has a `TrK` image, a member type's in the
  environment before the block and a constructor type's in `b.withTypes env` (the block's types declared), both
  with the records before the block.
* `AdmitsK base E env rec`: the kernel log `E` is admitted, giving `env` and the block records `rec`. Every step's
  output is a function of `base` and the kernel's declarations (`specK_env_unique`). Spec_K's verdict on a
  log is `AcceptsK`: `AdmitsK` over some closed sub-base `coreEnvOf S`. Two sub-bases can accept one log, so a
  count of Spec-only rules over `AcceptsK` fixes `S` first; the statements about `AcceptsK` fix `S` = all, where
  `coreEnvOf CoreGroup.all = Core.coreEnv` (`coreEnvOf_all`). The bounded functions (`whnfK`,
  `inferK`, `trGo`, the builders) take a fuel `n`, which `TrK.proj`, `TrK.projM` and every step bind existentially;
  once one returns a result, more fuel returns the same result (`whnfK_mono`, `inferK_mono`, `buildE_mono`,
  `nestedE_mono` and their `_eq` forms in Sound.lean), so images and records stay functions of the input.
  The plain step requires the kernel's route test (the kernel's `is_nested_inductive_app` holds of no
  subterm of a constructor type below its parameters, read on the kernel's terms with no fuel); the nested step requires it false and
  auxiliary types (`aux ≠ []`). The nested step computes its
  record (`nestedE`): the user declaration read from the kernel's (`udOfK`), the kernel's own replacement
  (`elimK`, containers from the log through `indKOf`, lets kept), the translated block by `buildK` on that
  declaration, the translation handed to Spec (`trOfK`), and the families by `familiesForK`; `UDeclImage` is read over
  `addNested`'s output, where the kernel types the restored constructor types; `nestedPin` checks the
  restored recursors against the kernel's, types and rules, while the auxiliary types' levels are read off those
  recursors (`recOvK`). A projection out of a nested record reads its user
  member's site in the translated block and restores the projection function (`restoreR`, the identity on a plain
  record); `iotaOf` gives `whnfK` a nested record's restored recursors' rules (`iotaOfNested`).

## Agreement with the kernel

Spec_K's verdict is a theorem on a set of kernel inputs. Admissions are `lsp_eta_admitted`, `lsq_eta_admitted` (the eta rules and the admissions of the eta theorems), `ppd_eta_admitted`, `SpecK.EtaM.*_admitted` (`ma_eta`, `mb_eta`, `ua_eta`, `ua_pair`, `pa_eta`), `wi_admitted`, `wm_admitted`, `wa2_admitted` and `wc_admitted`; `d1_admitted` is an admission the kernel refuses. Refusals are `wiLarge_refused` (the large recursor has no image) and `wa2_twin_refused` (the twin of `wa2_admitted`'s input with the binder replaced by `Prop`). The plain
step's refusal of a block is a theorem (`buildK` gives no record); the nested step's is argued (`nestedE` is computed).

## String literals

A string literal's image is the kernel's own expansion, `String.ofList (List.cons.{0} Char (Char.ofNat (lit c)) ...)` with each `lit c`
through `natB` (`strB`, `TrK.litStr`), so every rule that reads a literal only through its expansion holds for the image by
congruence: `strB_defeq_strU` says the image is definitionally the kernel's chain at every environment with `StrCore` and the Nat
block, and `strB_hasType` that it has type `String` (the standard three axioms).

## Axioms over the log's own groups

A log may state an axiom named as a core axiom (`propext`, `Quot.sound`, `Classical.choice`) whose type reads a group the
log bound itself: the kernel checks only that its type is a sort (environment.cpp 151-156), so a log binding `Iff a b := True`
and stating `propext` is accepted and has no set model. Spec_K refuses such an axiom whether it is true or false: where the log
builds `Iff` with `Iff.mk`, its `propext` holds.
Coupling: `Admits.quot` over the log's own `Eq` (the identity model) is sound because Spec has no
axiom step over a quotient a step added; a sub-base `coreEnvOf S` holds `Quot.sound` only with its quotient
(`Closed`), and then `addQuot` fails. Any change that admits an axiom over a quotient `Admits.quot` added must first
move the quotient's model to the canonical one.

## Where Spec_K admits more than the kernel

The nested step is mapped to Spec's `Admits.nested` without `LetTyped`
(`AdmitsK.toAdmits`); a plain step is mapped to `Admits.plain` (or `Admits.plainNoEta`) on Spec_K's own record in the same way. Spec_K states
each typing premise as Spec's declarative relation (`HasType`, `DefEqTy`, `≈`, `LevelLE`), where the kernel decides it by a
sound and incomplete algorithm, so wherever the kernel infers or compares, Spec_K can admit more (argued, not proved; the level
witnesses are built). The inputs where the two can differ are listed in `Checks/SpecKGaps.lean`.
-/

namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.Nested Soulgem.BlockSem Soulgem.BlockModel ConLeche
  ConLeche.SetTheory

universe u

/-! ## Substitution on kernel terms (for `let`; Lean's `Expr.instantiate1` is an extern, so Spec_K has its own) -/

-- BEGIN SUBST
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
-- END SUBST

/-! ## Projection sites and images -/

/-- Where `Expr.proj S i _` has an image. `block b c`: a plain record whose one type `S` has no indices and one
constructor `c` whose fields are plain and name no member. It is an eta site when `c` is the block's eta
constructor (`etaCtor?`: the block is large), else a proof site (not large, so its level may be zero),
where `TrK.proj` admits an image only when its type is a proposition. The kernel's `infer_proj` admits more there: a data
field at a `Type` instance of a block that is not large (`Box.{u} (α : Sort u) : Sort u` at
`u = 1`). Such a block is a π site (`siteOfBlock` excludes a `piCtor?` member, and `TrK.projPi`
reads the field). `iff` and `nonempty`: `Core.coreEnv`'s `Iff` and `Nonempty` (`Nonempty.{0}`'s field is a
proof). `Eq` has an index. -/
inductive PSite where
  | block (b : SBlock) (c : SCtor)
  | iff
  | nonempty

/-- The π site test (PiSite.lean): Spec's `smallCtor?` with a field whose
sort is not always zero. On such a member the kernel's `infer_proj` types every field at a non-`Prop` instance, so
every projection on it goes through the hidden constants (`TrK.projPi`), and the member has no `PSite` or `MSite`.
A member whose fields are all proofs keeps its recursor route. -/
def _root_.Soulgem.Spec.SBlock.piCtor? (b : SBlock) (j : Nat) : Option SCtor :=
  (b.smallCtor? j).filter fun c => c.fields.any fun f => !f.sort.isAlwaysZero

/-- `S`'s site in one record: a plain record (empty translation) whose only type is `S`, with no indices and one
constructor whose fields are plain and name no member (`etaCtor?`'s shape without its `large` test), unless the
member is a π site (`piCtor?`). -/
def siteOfBlock (S : Name) (r : RBlock) : Option PSite :=
  if r.tr.types.isEmpty && r.tr.aux.isEmpty && (r.b.piCtor? 0).isNone then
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

/-- `S`'s site: `Iff`, `Nonempty` when `core` says the name is `base`'s (a log may declare its own `Iff` or
`Nonempty`, whose sites are then its records'), else the first record that has one. -/
def siteOf (core : Name → Bool) (rec : List RBlock) (S : Name) : Option PSite :=
  if core `Iff && S == `Iff then some .iff
  else if core `Nonempty && S == `Nonempty then some .nonempty
  else rec.findSome? (siteOfBlock S)

/-- A site whose images are admitted only as proofs: a block without an eta constructor, `Iff`, `Nonempty`. -/
def PSite.needsProof : PSite → Bool
  | .block b _ => b.etaCtor?.isNone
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

/-- Field `i` of the major under `tel`. For a block, `projV`: the term the block's eta rule (`etaRule`, added by
`addEta`) reads field `i` with; at a proof site the same recursor term, which `projV` builds at the block's own
levels when the block is not large. For `Iff`, `Iff.rec.{0} a b (fun _ => a → b) (fun mp mpr => mp) h` and its
`mpr` twin. For `Nonempty`, `Nonempty.rec.{u} α (fun _ => α) (fun a => a) x`, typed when `u` is zero. -/
def PSite.body : PSite → Nat → VExpr
  | .block b c, i => b.projV c (b.nparams + 1) (var (b.nparams + 1) b.nparams) i
  | .iff, i =>
    let iffAB : VExpr := .app (.app (.const `Iff []) (.bvar 2)) (.bvar 1)
    let motive : VExpr := .lam iffAB (if i = 0 then .forallE (.bvar 3) (.bvar 3) else .forallE (.bvar 2) (.bvar 4))
    let minor : VExpr := .lam (.forallE (.bvar 2) (.bvar 2)) (.lam (.forallE (.bvar 2) (.bvar 4)) (.bvar (1 - i)))
    appN (.const `Iff.rec [.zero]) [.bvar 2, .bvar 1, motive, minor, .bvar 0]
  | .nonempty, _ =>
    appN (.const `Nonempty.rec [.param 0])
      [.bvar 1, .lam (.app (.const `Nonempty [.param 0]) (.bvar 1)) (.bvar 2), .lam (.bvar 1) (.bvar 0), .bvar 0]

/-- The projection function: `body` closed over `tel`. -/
def PSite.fn (st : PSite) (i : Nat) : VExpr := Spec.lamTel st.tel (st.body i)

/-- `f as` with its leading lambdas contracted by substitution. -/
def appBeta : VExpr → List VExpr → VExpr
  | .lam _ b, a :: as => appBeta (b.inst a) as
  | f, as => appN f as

/-- The image of field `i` of a major with image `e`, at the structure's levels `ls` and parameters `ps`: the
projection function applied, contracted. -/
def projImage (st : PSite) (i : Nat) (ls : List VLevel) (ps : List VExpr) (e : VExpr) : VExpr :=
  appBeta ((st.fn i).instL ls) (ps ++ [e])

/-! ## Member sites

A projection on member `j` of a plain record that `siteOf` gives no site (a recursive field, an index, a mutual
member) is read through member `j`'s recursor, as `projV` does, with the induction-hypothesis binders of the
recursive minors and the major read at its indices. The kernel's `infer_proj` (type_checker.cpp 247-292) has no `is_rec`
or index test. -/

/-- The induction-hypothesis binders of constructor `c`'s minor premise, with the parameters at levels
`0 ≤ L < nparams` and the fields at levels `d …` (the minor's own binders): one per recursive field `(a, xs, k,
idx)`, its domain the motive of member `k` (`motive k`, a term under `d` binders) at the field's indices applied to
the field at its `xs`. `SBlock.minorTy`'s binders (Spec/Induct.lean 165-185) with the motive a term in place of a
variable; no `sh`, as `etaFields` (the term lives at the block's own levels). -/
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

/-- `y`'s field `i` (a term under `d` binders, the parameters outermost) for user member `j`'s constructor `c`,
`y : I_j params is`, through `I_j.rec`. `projVM` with the recursive minors' IH binders (`ihTel`) and member `j`'s
motive over its indices: `λ is' z, F`, `F` field `i`'s type over `z`, the earlier fields read through `projVR` of `z`
at `is'`; every other member `k`'s motive is `λ is' z, T → T` and its minors `λ fs ihs t, t`, `T` field `i`'s type at
`y`. Equal to `projVM` where that applies (`projVR_eq_projVM`). -/
def _root_.Soulgem.Spec.SBlock.projVR (b : SBlock) (j : Nat) (c : SCtor) (d : Nat) (is : List VExpr) (y : VExpr)
    (i : Nat) : VExpr :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let f := c.fields[i]!
  let Ij := b.types[j]!
  let m := Ij.indices.length
  let T := if !c.fieldDep i then b.place' (n + i) d d f.ty
    else Spec.subst (fun k => if h : k < i then
        have : i - 1 - k < i := by omega
        projVR b j c d is y (i - 1 - k)
      else var d (n - 1 - (k - i))) f.ty
  let F := if !c.fieldDep i then b.place' (n + i) d (d + m + 1) f.ty
    else Spec.subst (fun k => if h : k < i then
        have : i - 1 - k < i := by omega
        projVR b j c (d + m + 1) (vars (d + m + 1) d m) (var (d + m + 1) (d + m)) (i - 1 - k)
      else var (d + m + 1) (n - 1 - (k - i))) f.ty
  let idxJ := (List.range m).map fun a => b.place' (n + a) d (d + a) Ij.indices[a]!
  let majJ := appN (.const Ij.name own) (vars (d + m) 0 n ++ vars (d + m) d m)
  let motive (k : Nat) : VExpr := if k = j then Spec.lamTel (idxJ ++ [majJ]) F else b.dummyMotive k d T
  let minor (k : Nat) (c' : SCtor) : VExpr :=
    let ihs := b.ihTel motive c' d
    if k = j then Spec.lamTel (b.etaFields c d ++ b.ihTel motive c d)
      (var (d + c.fields.length + (b.ihTel motive c d).length) (d + i))
    else Spec.lamTel (b.etaFields c' d ++ ihs) (.lam (T.liftN (c'.fields.length + ihs.length)) (.bvar 0))
  appN (.const (b.recName j) (if b.large then f.sort :: own else own))
    (vars d 0 n ++ (List.range b.ntypes).map motive ++
      (List.range b.ntypes).flatMap (fun k => (b.types[k]!).ctors.map (minor k)) ++ is ++ [y])
termination_by i

/-- User member `j` of the record `r` (for a nested record, of its certified translated block), `c` its only
constructor. -/
structure MSite where
  r : RBlock
  j : Nat
  c : SCtor

/-- `S`'s member site in `r`: a record, plain or nested, whose user member `j` is `S` with exactly one
constructor, where `siteOfBlock` gives no site (its sites keep `projV`, which the eta rule reads).
A nested record's site reads its certified translated block; `MSite.fn` restores the result. -/
def msiteOfBlock (S : Name) (r : RBlock) : Option MSite :=
  if (siteOfBlock S r).isSome then none else
  match (List.range r.nuser).find? (fun j => (r.b.types[j]?.map (·.name)) == some S) with
  | some j => match r.b.types[j]? with
    | some t => match t.ctors with
      | [c] => if (r.b.piCtor? j).isSome then none else some ⟨r, j, c⟩
      | _ => none
    | none => none
  | none => none

/-- `S`'s π site in `r`: user member `j` of `r` is `S` and `piCtor? j = some c` (user members only; the kernel never projects out of an auxiliary type). The site reuses `MSite`'s fields. -/
def piSiteOfBlock (S : Name) (r : RBlock) : Option MSite :=
  match (List.range r.nuser).find? (fun j => (r.b.types[j]?.map (·.name)) == some S) with
  | some j => (r.b.piCtor? j).map fun c => ⟨r, j, c⟩
  | none => none

/-- `S`'s site: `siteOf` first, else the first record with a member site. -/
def siteOfAll (core : Name → Bool) (rec : List RBlock) (S : Name) : Option (PSite ⊕ MSite) :=
  match siteOf core rec S with
  | some st => some (.inl st)
  | none => (rec.findSome? (msiteOfBlock S)).map .inr

def MSite.nparams (s : MSite) : Nat := s.r.b.nparams
def MSite.nidx (s : MSite) : Nat := (s.r.b.types[s.j]!).indices.length
def MSite.nfields (s : MSite) : Nat := s.c.fields.length
def MSite.uvars (s : MSite) : Nat := s.r.b.uvars

/-- `S`'s π site, where `siteOfAll` gives none (the three site kinds are exclusive by construction): the first
record with one. -/
def piSiteOf (core : Name → Bool) (rec : List RBlock) (S : Name) : Option MSite :=
  if (siteOfAll core rec S).isSome then none else rec.findSome? (piSiteOfBlock S)

/-- A proof site: the block's recursor eliminates only into `Prop`, so `TrK.projM` asks the image's type to be a
proposition. A small member with a data field is a π site instead (`piCtor?`, which
`msiteOfBlock` excludes), whose data projections `TrK.projPi` reads. -/
def MSite.needsProof (s : MSite) : Bool := !s.r.b.large

/-- The binders a member projection is read under: the parameters, member `j`'s indices, the major
`x : I_j params indices`. -/
def MSite.tel (s : MSite) : List VExpr :=
  let b := s.r.b
  let n := b.nparams
  let Ij := b.types[s.j]!
  let m := Ij.indices.length
  b.params ++ (List.range m).map (fun a => b.place' (n + a) n (n + a) Ij.indices[a]!) ++
    [appN (.const Ij.name (ownLevels b.uvars)) (vars (n + m) 0 n ++ vars (n + m) n m)]

/-- Field `i` of the major under `tel`. -/
def MSite.body (s : MSite) (i : Nat) : VExpr :=
  let D := s.nparams + s.nidx + 1
  s.r.b.projVR s.j s.c D (vars D s.nparams s.nidx) (var D (s.nparams + s.nidx)) i

/-- A nested record's restoration (`nestedRecs`' map: auxiliary types to their keys, auxiliary recursors to
`T.rec_i`), on a term at the record's own universe parameters; the identity on a record with no auxiliary type.
The keys are not shifted: `nestedRecs` shifts them by `SBlock.sh` because a large recursor's type has the motive
level as parameter 0, and a projection function has no motive level of its own (with the shift, an image whose key
names its levels, as `Lean.Doc.Part`'s does, sits at levels one off and is refused). -/
def restoreR (r : RBlock) (e : VExpr) : VExpr :=
  if r.tr.aux.isEmpty then e else r.tr.restore (auxRecTable r.b r.nuser) r.b.nparams e

/-- The projection function: `body` closed over `tel`, then restored (`Translated.restore` reads a closed term whose
first `nparams` binders are the parameters, as `nestedRecs` restores `recType`, so restoration acts on the closed
function and not on `body`). -/
def MSite.fn (s : MSite) (i : Nat) : VExpr := restoreR s.r (Spec.lamTel s.tel (s.body i))

theorem MSite.fn_plain (s : MSite) (i : Nat) (hpl : s.r.tr.aux = []) :
    s.fn i = Spec.lamTel s.tel (s.body i) := by
  simp [MSite.fn, restoreR, hpl]

/-- The image of field `i` of a major with image `e` of type `I_j ls ps is`. -/
def mImage (s : MSite) (i : Nat) (ls : List VLevel) (ps is : List VExpr) (e : VExpr) : VExpr :=
  appBeta ((s.fn i).instL ls) (ps ++ is ++ [e])

/-- What `inferK` reads of a site: the constructor, the parameter count and the index count of the major's type.
The kernel requires `args.size() == nparams + nindices` (type_checker.cpp 263) and instantiates the constructor type at the
`nparams` parameters only (268-273); the fields follow the parameters in the constructor type, so an index is never
substituted into it (with all the arguments, an indexed member's field `i` read field
`i + nidx`'s binder). -/
def siteInfo (core : Name → Bool) (rec : List RBlock) (S : Name) : Option (Name × Nat × Nat) :=
  match siteOfAll core rec S with
  | some (.inl st) => some (st.ctorName, st.nparams, 0)
  | some (.inr s) => some (s.c.name, s.nparams, s.nidx)
  | none => (piSiteOf core rec S).map fun s => (s.c.name, s.nparams, s.nidx)

/-- Head and arguments of a Spec application, arguments in order. -/
def spineV : VExpr → VExpr × List VExpr
  | .app f a => let p := spineV f; (p.1, p.2 ++ [a])
  | e => (e, [])

-- BEGIN PIN
-- `instL` below is the kernel's
-- `instantiate`
/-- The kernel's level equality (`is_equivalent` is not used by `check_uniform_ind_occs` or `is_equal`, which compare
levels as trees), written by structural recursion so that `decide +kernel` evaluates it: core's `Level.beq` is
`opaque` (an `extern`), which the kernel cannot unfold. -/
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

/-- The kernel's universe instantiation (level.cpp `instantiate` 277-300 through `replace_level_fn::apply` 231-246): a
named parameter takes its level, others stay; `update_max` (268-275) rebuilds a `max` or `imax` with `mk_max` or `mk_imax`
only when a child changed, and `update_succ` (261-266) rebuilds a successor only then. The kernel tests "changed" by
pointer. On an export every distinct subterm is one object (lean4export keys levels by value, Export.lean:37), so a
parameter replaced by the same-named parameter is the same object and a child changed exactly when its instantiated
tree differs: `max u 0` at `u := u` stays, at `u := w` or `u := 0` folds (`T.{u}` nesting
`CGY.{u}` gets three auxiliary types, `T.{w}` two). A `succ` rebuilt or kept is the same tree. Spec's `VLevel.instK`
cannot say this: its parameters are positions. -/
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

/-- A fuel the controls evaluate Spec_K's bounded functions at; not a bound of Spec_K. Every bounded function here
(`whnfK`, `inferK`, `teleK`, `certWalk`, `trF` and the builders over them) takes its fuel as an argument,
and the relations take that fuel existentially, one per `TrK.proj`/`TrK.projM` and one per `AdmitsK` step.
Too little fuel gives `none`, and a result at one fuel is the result at every larger
one (the `_mono` theorems), so the existential costs no determinism. -/
def pinFuel : Nat := 256
-- END PIN

/-! ## The kernel's input (7.R): declarations with the recursors the kernel generated -/

/-- A kernel recursor as the export's inductive record carries it: name, level names, type, and per constructor
the rule's constructor, field count and right-hand side. -/
structure KRec where
  name : Name
  lps : List Name
  type : Expr
  rules : List (Name × Nat × Expr)

/-- One entry of the kernel's environment log: a declaration and, for an inductive declaration, the recursors the
kernel generated for it. `recPinB` checks Spec's generated recursors against them; Spec never adds them. -/
structure KDecl where
  decl : Declaration
  recs : List KRec := []

/-! ### The reserved-name escape

Spec reserves the names `litName s` (root component `_lit`, Spec/Lit.lean) for string literals. Spec_K reads a kernel
log `E` as `escE E`: `escLit` gives a name whose root component is a string starting with `_lit` one more `_` after
those four characters (`_lit.x` to `_lit_.x`, `_lit_.x` to `_lit__.x`, `_litx` to `_lit_x`) and fixes every other name
(`escLit_of_root`). `escK` applies it to every name a kernel declaration carries: its own, its types', constructors'
and recursors' names, the recursor rules' constructor names, `DefinitionVal.all`, and every `Expr.const` name and
`Expr.proj` structure name in its terms and recursors. Every Spec_K function then compares escaped names with escaped
names (`TrK.const`'s and `typeOfEnvV`'s lookups, `recView`'s keys, `siteOf`, `recPinG`, `nestedPinB`, `defValOf`,
`elimK`'s container reads through `indKOf`), and `CoreMatches`/`coreRecPinB` see their names unchanged
(`escLit` fixes every core name). No escaped name is reserved (`isLitName_escLit`), so `AdmitsK`'s reservation
premises hold on `escE E`. Applied once: `escLit` is not idempotent, no Spec_K function unescapes, and T's Gen
`fromV` applies `unescLit`, its left inverse (`unescLit_escLit`). -/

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
      { name := escLit t.name, type := escExpr t.type,
        ctors := t.ctors.map fun c => { name := escLit c.name, type := escExpr c.type } }) u

def escK (k : KDecl) : KDecl :=
  { decl := escDecl k.decl,
    recs := k.recs.map fun r => { name := escLit r.name, lps := r.lps, type := escExpr r.type,
                                  rules := r.rules.map fun (c, nf, rhs) => (escLit c, nf, escExpr rhs) } }

/-- The log Spec_K reads: the export with every name escaped, once. -/
def escE (E : List KDecl) : List KDecl := E.map escK

/-- A definition's or theorem's level names and value, from the kernel declarations admitted so far (the last one wins):
the kernel's `unfold_definition` unfolds both (type_checker.cpp 551-598). Opaque constants have no unfolding. -/
def defValOf (E : List KDecl) (c : Name) : Option (List Name × Expr) :=
  (E.map KDecl.decl).foldl (fun acc d => match d with
    | .defnDecl v => if v.name = c then some (v.levelParams, v.value) else acc
    | .thmDecl v => if v.name = c then some (v.levelParams, v.value) else acc
    | _ => acc) none

/-- The quotient's four constants with their kernel types (quot.cpp; Lean's `Quot`, `Quot.mk`, `Quot.lift`,
`Quot.ind`). `.quotDecl` carries no types, so they are written out here. No `AdmitsK` step reads this list
(`typeOfEnvV` takes the quotient's types from `base`). -/
def quotTypes : List (Name × List Name × Expr) :=
  let u : Level := .param `u
  let v : Level := .param `v
  let pi (n : Name) (t b : Expr) (bi : BinderInfo := .default) : Expr := .forallE n t b bi
  let rel (k : Nat) : Expr := pi `a (.bvar k) (pi `a (.bvar (k + 1)) (.sort .zero))  -- α → α → Prop, α at k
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

/-- A recursor's levels in Spec's term as Spec states them, from the kernel's: the kernel gives a recursor that
eliminates into `Prop` only (`small`) one level fewer than Spec's, which is large and has the motive level first;
the image puts `z`, level `0`, in front. -/
def padL {α : Type} (small : Name → Bool) (c : Name) (z : α) (us : List α) : List α :=
  if small c && isRecName c then z :: us else us

theorem padL_of_not_rec {α : Type} (small : Name → Bool) {c : Name} (h : isRecName c = false) (z : α)
    (us : List α) : padL small c z us = us := by simp [padL, h]

/-- The inverse of `padL` on a Spec term read back into the kernel's language: the leading motive level `0` of a
`small` recursor is dropped. -/
def unpadV (small : Name → Bool) (c : Name) : List VLevel → List VLevel
  | .zero :: us => if small c && isRecName c then us else .zero :: us
  | us => us

/-! ## Stand-in constants

A stand-in is a constant under a reserved root that stands for a kernel form: a string literal, a
literal's proof slot, a small member's hidden projection. One table lists the families; the
read-back (`litC?`, `piDecode?`, `toExprK`), `Transfer.IsLitStep` and the escape lemmas (Escape.lean) are derived from
it, so a new family is a new row with its read-back kind, and `ReadBack`'s matches are exhaustive. -/

/-- What a stand-in constant reads back as. -/
inductive ReadBack where
  /-- `.const (root.s) []` is the string literal `s`. -/
  | strLit
  /-- a full application of `piName I k i` to `k` arguments and a major `e` is `.proj I i e`. -/
  | proj
  /-- never read back: a proof (a literal's slots and bound) that no type reduces through. -/
  | none
  deriving DecidableEq

structure StandIn where
  root : String
  readBack : ReadBack
  /-- added by a literal step (`LitsIntro`), else by a block step -/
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

/-- The name under root `r`: `r` becomes the first component (structural, so injective). -/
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

/-- Hidden projection `i` of member `I` (escaped), whose type takes `k` parameters and indices before the major:
the arity is in the name, so the read-back needs no environment. -/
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

/-- A Spec term as a kernel term (for `typeOfEnvV` and the iota rules; `inferK` ignores binder names and infos). A
`small` recursor is stated at the kernel's levels (`unpadV`), so everything read from Spec's records is in the
kernel's language, where `TrK` pads it again. A stand-in reads back by its family (`standIns`): a literal constant
as the literal, so `whnfS`'s literal expansions apply where a type reduces through a literal's value;
a full π application as the kernel's projection. -/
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

/-- The names of user member `j`'s hidden projections in record `r`: `piName` of the member's (escaped) name, with
its parameter and index count. -/
def piNames (r : RBlock) (j : Nat) (i : Nat) : Name :=
  piName (r.b.types[j]!).name (r.b.nparams + (r.b.types[j]!).indices.length) i

/-- The image of field `i` of a major with image `e` of type `I_j ls ps is` at a π site: `πᵢ ps is e`. -/
def piImage (s : MSite) (i : Nat) (ls : List VLevel) (args : List VExpr) (e : VExpr) : VExpr :=
  appN (.const (piNames s.r s.j i) ls) (args ++ [e])

/-- A constant's level names and type, read from Spec's own environment `env` and nothing else:
under `AdmitsK`, `base`'s constants (for `Core.coreEnv`: the quotient, `Eq`, `Iff`, `Nonempty` and their
recursors, the axioms) and everything admitted since, with Spec's generated recursors. It takes no `KDecl`, so
kernel recursors (`k.recs`) cannot enter it. -/
def typeOfEnvV (small : Name → Bool) (env : VEnv) (c : Name) : Option (List Name × Expr) :=
  (env.constants c).map fun ci => ((List.range ci.uvars).map (.num `_u ·), toExprK small ci.type)

/-- One recursor's iota rules, read from Spec's own record of its block (never from the kernel's `KRec.rules`;
`recPinB` pins those equal): the rule's right-hand side as a kernel term at the level names `lps`, the number of
parameters, of parameters, motives and minor premises (`npre`) and of indices, and per constructor its name, field
count and right-hand side. -/
structure IotaK where
  lps : List Name
  nparams : Nat
  npre : Nat
  nidx : Nat
  rules : List (Name × Nat × Expr)
  /-- The major's inductive: the head `to_cnstr_when_K` and `to_cnstr_when_structure` test the inferred type against. -/
  indName : Name
  /-- The kernel's `init_K_target`, read from Spec's record of the block (one type, result level zero up to normalization, one
  constructor, no fields), or from `coreShape` for `Eq`; never from `KRec`. -/
  isK : Bool
  /-- The kernel's `is_non_rec_structure` (inductive.cpp 28-33: one constructor, no indices, not recursive), read from Spec's record. -/
  structLike : Bool

/-- What the translation reads of the blocks admitted so far besides definitions: which recursors `padL` pads
(`small`), their iota rules (`iota`) and the parameter count of each constructor (`ctor`, for `reduce_proj_core`).
`AdmitsK` supplies `recView E rec`. -/
structure RecView where
  small : Name → Bool
  iota : Name → Option IotaK
  ctor : Name → Option Nat
  /-- Whether a name Spec_K answers by name (`Eq`, `Iff`, `Nonempty`, `Quot.lift`) is `base`'s. -/
  core : Name → Bool
  /-- The quotient is initialized (the kernel's `is_quot_initialized`, type_checker.cpp 390). -/
  quotOn : Bool

/-- No block read: nothing padded, no iota, no constructor. -/
def RecView.empty : RecView := ⟨fun _ => false, fun _ => none, fun _ => none, fun _ => true, true⟩

variable {kv : RecView} {small : Name → Bool}

/-! ## The canonical record: `buildK`, a function of the declaration -/

/-! ### The literal image: binary through Nat's own recursor, so Spec_K's
functions stay small at 2^64 and the meaning lemma `natB_defeq_unary` needs only the Nat block's iota rules. -/

-- `natTy`, `natZeroV`, `natSuccV`, `natUnaryBelow`, `dblV`, `natBGo`, `natB` and `strTy` are Spec text (Spec/Lit.lean).
-- `Admits.opaque`'s reservation premise names the template, whose numerals are `natB` images.

/-- The translation of a string literal's constructor form (`Expr.strLitToConstructor`, its characters through
`natB`). No step reads it (the image is the literal constant). -/
def strB (s : String) : VExpr :=
  let char : VExpr := .const ``Char []
  .app (.const ``String.ofList []) <| s.toList.foldr (init := .app (.const ``List.nil [.zero]) char) fun c e =>
    .app (.app (.app (.const ``List.cons [.zero]) char) (.app (.const ``Char.ofNat []) (natB c.toNat))) e

/-- The root `_litv`: a literal opaque at a closed `String` and no template, where
neither `_lit`'s template nor `_litq`'s types. Spec_K-only: Spec reserves `_lit` and `_litq` (`IsLitNameG`), and no
user name has a root starting with `_lit` (`escLit`, `escLit_ne_newRoots`). -/
def litNameV (s : String) : Name := .str (.str .anonymous "_litv") s

/-- The root a string literal's constant has in an environment, read through `has` (`_lit`, else `_litq`, else
`_litv`). With none present it is `_lit`, which names no constant, so the image is not typed. -/
def litRoot (has : Name → Bool) (s : String) : Name :=
  if has (litName s) then litName s
  else if has (litNameQ s) then litNameQ s
  else if has (litNameV s) then litNameV s
  else litName s

/-- The one function every computed literal image goes through (`trGo` and `trCore` call it); `has` says which names
the environment holds (`TrK.litStr`, `litStrQ`, `litStrV`). -/
def litImage (has : Name → Bool) : Literal → VExpr
  | .natVal n => natB n
  | .strVal s => .const (litRoot has s) []

/-- The names of an environment, as `litImage` reads them. -/
def envHas (env : VEnv) (c : Name) : Bool := (env.constants c).isSome

/-- The structure of `strB` with the character image `f`: `strB s = strG natB s` (`strB_eq_strG`, `rfl`). The kernel's own
chain reads each `lit c` as `succ^c zero` (`strU`); `strB_defeq_strU` says the image equals it. -/
def strG (f : Nat → VExpr) (s : String) : VExpr :=
  let char : VExpr := .const ``Char []
  .app (.const ``String.ofList []) <| s.toList.foldr (init := .app (.const ``List.nil [.zero]) char) fun c e =>
    .app (.app (.app (.const ``List.cons [.zero]) char) (.app (.const ``Char.ofNat []) (f c.toNat))) e
theorem strB_eq_strG (s : String) : strB s = strG natB s := rfl
/-- `Expr.strLitToConstructor`, each character `lit c` read as the unary chain `succ^c zero`. -/
def strU (s : String) : VExpr := strG (fun n => Nat.repeat natSuccV n natZeroV) s
/-- The seven Prelude constants a string literal's expansion names, at the types `Init.Prelude` gives them
(a generator file that this repository does not hold computes them with Spec_K's own functions over Init: 7 of 7 equal). -/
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

-- decidable through derived instances (a file that this repository does not hold: three records in 0.73 s)
deriving instance DecidableEq for FieldCert, SField, SCtor, SType, SBlock, UType, Aux, Translated, RBlock
instance (rec : List RBlock) : Decidable (NatRec rec) := inferInstanceAs (Decidable (_ ∈ rec))

/-- `env` holds the Nat block as `SBlock.add` adds it (its constants and both iota rules). -/
def NatIn (env : VEnv) : Prop := ∃ env₀ env₁, natBlock.add env₀ = some env₁ ∧ env₁ ≤ env

/-- Closure form of one environment level: the structure `VEnv.addConst`
returns for a fresh name. `(e.addConst c ci).getD e` makes every later evaluation re-run each level's freshness check
(an O(N^2) per-decide cost); a decide that evaluates an environment written with `addClo` does not. -/
def _root_.Lean4Lean.VEnv.addClo (e : VEnv) (n : Name) (ci : VConstant) : VEnv :=
  { e with constants := fun m => if n = m then some ci else e.constants m }

/-- Route (c)'s table environment: only the constants a check names, over a base (checker reach's cost rung). -/
def tableEnv (base : VEnv) (tbl : List (Name × VConstant)) : VEnv :=
  ⟨fun n => match tbl.lookup n with | some c => some c | none => base.constants n, base.defeqs⟩

/-- A block's constants in `SBlock.add`'s order: types, constructors, recursors. -/
def _root_.Soulgem.Spec.SBlock.addedConsts (b : SBlock) : List (Name × VConstant) :=
  b.types.map (fun t => (t.name, { uvars := b.uvars, type := t.type })) ++
  b.ctors.map (fun c => (c.name, { uvars := b.uvars, type := c.type })) ++
  (List.range b.ntypes).map (fun d => (b.recName d, { uvars := b.recUvars, type := b.recType d }))

/-- `SBlock.add`'s result written out: one `addClo` level per constant, then the iota rules. -/
def _root_.Soulgem.Spec.SBlock.addClo (b : SBlock) (env : VEnv) : VEnv :=
  (List.range b.ntypes).foldl (fun e d =>
    (List.range (b.types[d]!).ctors.length).foldl (fun e q => e.addDefEq (b.iota d q)) e)
    (b.addedConsts.foldl (fun e p => e.addClo p.1 p.2) env)

/-! Terms of the Nat block's recursor type and of the doubling step, named for the meaning proofs below. -/
def motTy (u : VLevel) : VExpr := .forallE natTy (.sort u)
def zeroMinorTy : VExpr := .app (.bvar 0) natZeroV
def succMinorTy : VExpr :=
  .forallE natTy (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (natSuccV (.bvar 1))))

def dblC : VExpr := .lam natTy natTy
def dblS : VExpr := .lam natTy (.lam natTy (natSuccV (natSuccV (.bvar 0))))

/-- Level `l` is zero under every assignment of its parameters: the kernel's `normalizes_to_zero` (level.cpp 163-176), case for
case. The kernel's structure eta tests the major's sort with it (`is_prop`, type_checker.cpp 379-384; inductive.h 68-69), and
its K target tests the block's result level with it (`init_K_target`, inductive.cpp 582-589). -/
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

/-- The position of the `Quot.mk` argument of `Quot.lift` (5) and `Quot.ind` (4) (quot.h 39-70 `quot_reduce_rec`);
the function is argument 3 of both. -/
def quotMkPos (on : Bool) (c : Name) : Option Nat :=
  if on && c == ``Quot.lift then some 5 else if on && c == ``Quot.ind then some 4 else none

/-- The kernel's `to_cnstr_when_K` (inductive.h 28-48, called at 88-89) without its `is_def_eq` check: when the
major's inferred type heads at the recursor's inductive, the nullary constructor at the type's levels and
parameters. Where the indices are not defeq the result is a wrong reduct, and every use of an image checks it:
`TrK.proj`'s premise `HasType e' Timg` has no derivation (Spec has no `Eq.refl` at a non-defeq index), and in
`buildK` the reduct only steers decisions that `WF` and `recPinB` check again. `some none`: no K step; `none`: the
major's type has no result (inference or its `whnf` ran out of fuel, or inference failed, where the kernel throws), so
`whnfS` has none either and a larger fuel can only add results, never change one (`kMajor_mono`). -/
def kMajor (inf : List Expr → Expr → Option Expr) (w : Expr → Option Expr) (I : IotaK) (Γ : List Expr)
    (m : Expr) : Option (Option Expr) := do
  let T ← w (← inf Γ m)
  return match spine T with
  | (.const S ls, targs) =>
    if S == I.indName then I.rules.head?.map fun r => (targs.take I.nparams).foldl .app (.const r.1 ls) else none
  | _ => none

/-- The kernel's `to_cnstr_when_structure` + `expand_eta_struct`, on a major that is already whnf'd: a structure-like
recursor's major that is not an application of the constructor, whose inferred type heads at the inductive and whose
sort is not `Prop`, becomes `ctor ls ps (proj S 0 m) ... (proj S (nf-1) m)`. `some none`: no eta; `none`: a type
it reads has no result (as `kMajor`). -/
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

/-- Head reduction by the kernel's `whnf`, step for step (type_checker.cpp `whnf_core` 464-547, with `reduce_recursor` 389-403 and `reduce_proj` 416-451; `whnf` 702-739, with
`unfold_definition` 551-598):
mdata at the head or under applications; zeta of a `let` at the head, applied to arguments or not; delta of a
constant `look` returns (callers pass `defValOf E`: definitions and theorems); beta; projection of a constructor
(`reduce_proj_core`; a string literal through its constructor form `String.ofList ..`, whnf'd as the kernel does:
type_checker.cpp 417-418); the quotient rule (`Quot.lift`,
`Quot.ind` on `Quot.mk`); and iota of a recursor `kv.iota` has rules for (a plain block's from Spec's record,
a nested block's from its restored recursors (`iotaOfNested`), `Eq`, `Iff`, `Nonempty` from `coreIota`)
on a major that reduces to a constructor or a literal (a string literal's constructor form whnf'd, inductive.h
95), after K
(`kMajor`) and structure eta (`etaMajor`) on the major, which read the major's type through `inf`,
the inference oracle of the caller's depth (`whnfAt`). Not here: literal arithmetic. Any
other head is returned as it is, so the result can still stop
short of the kernel's `whnf` (the callers then refuse or fail a later check). `none` when the fuel runs out or a K or
eta read of the major's type has no result (`kMajor`, `etaMajor`). `Γ` is
the kernel context of `e`; `whnfS` never goes under a binder. -/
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

/-- The kernel's infer_proj, the fields: the domain of binder `j + k`, the binders `j, …` before it instantiated with the
projections `.proj S j e`, `w` before each. -/
def fieldTypeK (w : List Expr → Expr → Option Expr) (Γ : List Expr) (S : Name) (e : Expr) :
    Expr → Nat → Nat → Option Expr
  | ty, _, 0 => match w Γ ty with
    | some (.forallE _ d _ _) => some d
    | _ => none
  | ty, j, k + 1 => match w Γ ty with
    | some (.forallE _ _ b _) => fieldTypeK w Γ S e (instE b (.proj S j e)) (j + 1) k
    | _ => none

/-- Type inference in the style of the kernel's `infer_type` in its inference-only mode (arguments are not
checked), on a context of kernel types (innermost first, each under the ones after it), with `w` as its `whnf`.
Cases: bound variables, sorts, constants, applications, lambdas, Pis, `let`, `mdata`, literals (`Nat`, `String`) and
projections at the structures `site` lists (type_checker.cpp 247-292: whnf the major's type, check its head,
instantiate the constructor's type at the parameters and the earlier fields' projections); anything else gives
`none`. -/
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

/-- `whnfS` at fuel `n` with its inference oracle built `d` levels deep: K and structure eta read the major's type,
which `inferW` (fuel `n`) computes with the `whnf` one level down. At depth 0 the oracle has no result, so a K or eta
read there gives `none` (out of fuel, as `n = 0` does), never "no step". -/
def whnfAt (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr))
    (site : Name → Option (Name × Nat × Nat)) : Nat → Nat → List Expr → Expr → Option Expr
  | 0, n => whnfS look kv (fun _ _ => none) n
  | d + 1, n => whnfS look kv (inferW (whnfAt look kv typeOf site d n) kv.small typeOf site n) n

/-- The `whnf` Spec_K uses at fuel `n`: `whnfAt` with depth and fuel both `n` (taken existentially by the relations; `whnfK_mono`: more fuel gives the same result). `Γ` is the kernel
context of `e`. -/
def whnfK (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr))
    (site : Name → Option (Name × Nat × Nat)) (n : Nat) : List Expr → Expr → Option Expr :=
  whnfAt look kv typeOf site n n

/-- Type inference at fuel `n` with Spec_K's `whnfK` at fuel `n`. -/
def inferK (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr))
    (site : Name → Option (Name × Nat × Nat)) (n : Nat) : List Expr → Expr → Option Expr :=
  inferW (whnfK look kv typeOf site n) kv.small typeOf site n

/-! ## The term translation -/

/-- `e'` is an image of the kernel term `e` under the level names `Us`, in the kernel context `Γk` and the Spec
context `Γ` (innermost first). `look` unfolds the kernel's definitions; constant types are Spec's (`typeOfEnvV
env`). The term's head picks the case; typing premises on applications, binders and lets (TrExprS's shape, lean4lean
Verify/Typing/Expr.lean 70-104). `let` by substitution on the kernel side, its value typed; a Nat literal's image is `natB n` (`litNat`), a string's
constructor form's; `mdata` erased. `proj`: the levels and parameters are the image of the major's
inferred type after whnf (`inferK`, `whnfK`, at any fuel `n`: a result at one fuel is the result at every larger one,
`inferK_mono`, `whnfK_mono`), the site is `siteOf rec`, and the image is `projImage`, so every image is fixed by the
term and the inputs (`trK_functional`). -/
inductive TrK (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock) (Us : List Name)
    (U : Nat) : List Expr → List VExpr → Expr → VExpr → Prop where
  | bvar {Γk Γ i A} : Γ[i]? = some A → TrK look kv env rec Us U Γk Γ (.bvar i) (.bvar i)
  | sort {Γk Γ u u'} : VLevel.ofLevel Us u = some u' → TrK look kv env rec Us U Γk Γ (.sort u) (.sort u')
  | const {Γk Γ c us us'} : (env.constants c).isSome → us.mapM (VLevel.ofLevel Us) = some us' →
      (kv.small c = true → ∃ ci, env.constants c = some ci ∧ ci.uvars = us.length + 1) →
      TrK look kv env rec Us U Γk Γ (.const c us) (.const c (padL kv.small c .zero us'))
  | app {Γk Γ f a f' a' A B} : env.HasType U Γ f' (.forallE A B) → env.HasType U Γ a' A →
      TrK look kv env rec Us U Γk Γ f f' → TrK look kv env rec Us U Γk Γ a a' →
      TrK look kv env rec Us U Γk Γ (.app f a) (.app f' a')
  | lam {Γk Γ x t b bi t' b'} : env.IsType U Γ t' → TrK look kv env rec Us U Γk Γ t t' →
      TrK look kv env rec Us U (t :: Γk) (t' :: Γ) b b' → TrK look kv env rec Us U Γk Γ (.lam x t b bi) (.lam t' b')
  | forallE {Γk Γ x t b bi t' b'} : env.IsType U Γ t' → env.IsType U (t' :: Γ) b' →
      TrK look kv env rec Us U Γk Γ t t' → TrK look kv env rec Us U (t :: Γk) (t' :: Γ) b b' →
      TrK look kv env rec Us U Γk Γ (.forallE x t b bi) (.forallE t' b')
  /-- `let`: the value is translated and typed at the translated type, dead or not; the image is the body's with
  the value substituted, so zeta is syntactic. The kernel's `infer_let` (type_checker.cpp 208-231) checks the value outside
  infer-only mode, as when checking a declaration; rows: a dead and a live let with a mistyped value, refused by the kernel
  (controls-let's `kernelVerdict` loop) and with no image (`let_twins_refused`). -/
  | letE {Γk Γ x t v b nd t' v' e'} : env.IsType U Γ t' → env.HasType U Γ v' t' →
      TrK look kv env rec Us U Γk Γ t t' → TrK look kv env rec Us U Γk Γ v v' →
      TrK look kv env rec Us U Γk Γ (instE b v) e' → TrK look kv env rec Us U Γk Γ (.letE x t v b nd) e'
  /-- A natural-number literal's image is `natB n`; the Nat block must be admitted, so the image means
  the kernel's `nat_lit_to_constructor` chain (`natB_defeq_unary`). -/
  | litNat {Γk Γ n} : NatRec rec → TrK look kv env rec Us U Γk Γ (.lit (.natVal n)) (natB n)
  /-- A string literal is its reserved constant, introduced before the step that reads it (`LitsIntro`);
  it equals its expansion once the log declares the expansion's names (`LitsEq`, `Admits.litEq`). -/
  | litStr {Γk Γ s} : env.constants (litName s) = some ⟨0, strTy⟩ →
      TrK look kv env rec Us U Γk Γ (.lit (.strVal s)) (.const (litName s) [])
  /-- A literal introduced under `_litq` (its template at proof slots) or `_litv` (opaque, no template) is that
  constant; `litRoot`'s order makes the three cases exclusive. -/
  | litStrQ {Γk Γ s} : env.constants (litName s) = none → env.constants (litNameQ s) = some ⟨0, strTy⟩ →
      TrK look kv env rec Us U Γk Γ (.lit (.strVal s)) (.const (litNameQ s) [])
  | litStrV {Γk Γ s} : env.constants (litName s) = none → env.constants (litNameQ s) = none →
      env.constants (litNameV s) = some ⟨0, strTy⟩ →
      TrK look kv env rec Us U Γk Γ (.lit (.strVal s)) (.const (litNameV s) [])
  | mdata {Γk Γ d e e'} : TrK look kv env rec Us U Γk Γ e e' → TrK look kv env rec Us U Γk Γ (.mdata d e) e'
  /-- `proj`: field `i` of the major `e` at the site `siteOf kv.core rec S`, read by `projImage` at the levels and
  parameters of the image of the major's whnf'd kernel type; the major and the image typed, and at a proof site
  (`needsProof`) the image's type a proposition. -/
  | proj {Γk Γ S i e e' Tk T Timg ls ps A n} {st : PSite} : TrK look kv env rec Us U Γk Γ e e' →
      inferK look kv (typeOfEnvV kv.small env) (siteInfo kv.core rec) n Γk e = some Tk →
      whnfK look kv (typeOfEnvV kv.small env) (siteInfo kv.core rec) n Γk Tk = some T →
      TrK look kv env rec Us U Γk Γ T Timg → spineV Timg = (.const S ls, ps) → siteOf kv.core rec S = some st →
      i < st.nfields → ls.length = st.uvars → ps.length = st.nparams → env.HasType U Γ e' Timg →
      env.HasType U Γ (projImage st i ls ps e') A → (st.needsProof = true → env.HasType U Γ A (.sort .zero)) →
      TrK look kv env rec Us U Γk Γ (.proj S i e) (projImage st i ls ps e')
  /-- `proj` at a member site: as `proj` where `siteOf` has no site (`siteOfAll` gives the record's member);
  the major's type has `nparams` parameters then `nidx` indices, and the image is `mImage`. -/
  | projM {Γk Γ S i e e' Tk T Timg ls args A n} {s : MSite} : TrK look kv env rec Us U Γk Γ e e' →
      inferK look kv (typeOfEnvV kv.small env) (siteInfo kv.core rec) n Γk e = some Tk →
      whnfK look kv (typeOfEnvV kv.small env) (siteInfo kv.core rec) n Γk Tk = some T →
      TrK look kv env rec Us U Γk Γ T Timg → spineV Timg = (.const S ls, args) → siteOfAll kv.core rec S = some (.inr s) →
      i < s.nfields → ls.length = s.uvars → args.length = s.nparams + s.nidx → env.HasType U Γ e' Timg →
      env.HasType U Γ (mImage s i ls (args.take s.nparams) (args.drop s.nparams) e') A →
      (s.needsProof = true → env.HasType U Γ A (.sort .zero)) →
      TrK look kv env rec Us U Γk Γ (.proj S i e) (mImage s i ls (args.take s.nparams) (args.drop s.nparams) e')
  /-- `proj` at a π site: as `projM`, the image the hidden constant applied to the major's
  parameters, indices and image, for every field, data or proof (`piCtor?`: the kernel's `infer_proj` types each). -/
  | projPi {Γk Γ S i e e' Tk T Timg ls args A n} {s : MSite} : TrK look kv env rec Us U Γk Γ e e' →
      inferK look kv (typeOfEnvV kv.small env) (siteInfo kv.core rec) n Γk e = some Tk →
      whnfK look kv (typeOfEnvV kv.small env) (siteInfo kv.core rec) n Γk Tk = some T →
      TrK look kv env rec Us U Γk Γ T Timg → spineV Timg = (.const S ls, args) → piSiteOf kv.core rec S = some s →
      i < s.nfields → ls.length = s.uvars → args.length = s.nparams + s.nidx → env.HasType U Γ e' Timg →
      env.HasType U Γ (piImage s i ls args e') A →
      TrK look kv env rec Us U Γk Γ (.proj S i e) (piImage s i ls args e')

/-- `TrK`'s image as a function, without its typing premises, for the records `buildK` computes and the recursor
pins. Each case is `TrK`'s; a `let` body (after substitution) and a projection's major type go to `tr`, which
`trF` gives one fuel less; a projection's `inferK` and `whnfK` run at fuel `n`. -/
def trGo (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr)) (rec : List RBlock) (Us : List Name)
    (n : Nat) (tr : List Expr → Expr → Option VExpr) : List Expr → Expr → Option VExpr
  | _, .lit l => some (litImage (fun c => (typeOf c).isSome) l)
  | _, .bvar i => some (.bvar i)
  | _, .sort u => (VLevel.ofLevel Us u).map .sort
  | _, .const c us => (us.mapM (VLevel.ofLevel Us)).map fun us' => .const c (padL kv.small c .zero us')
  | Γk, .app f a => return .app (← trGo look kv typeOf rec Us n tr Γk f) (← trGo look kv typeOf rec Us n tr Γk a)
  | Γk, .lam _ t b _ =>
    return .lam (← trGo look kv typeOf rec Us n tr Γk t) (← trGo look kv typeOf rec Us n tr (t :: Γk) b)
  | Γk, .forallE _ t b _ =>
    return .forallE (← trGo look kv typeOf rec Us n tr Γk t) (← trGo look kv typeOf rec Us n tr (t :: Γk) b)
  | Γk, .mdata _ e => trGo look kv typeOf rec Us n tr Γk e
  | Γk, .letE _ t v b _ => do
    let _ ← trGo look kv typeOf rec Us n tr Γk t
    let _ ← trGo look kv typeOf rec Us n tr Γk v
    tr Γk (instE b v)
  | Γk, .proj S i e => do
    let e' ← trGo look kv typeOf rec Us n tr Γk e
    let T ← whnfK look kv typeOf (siteInfo kv.core rec) n Γk (← inferK look kv typeOf (siteInfo kv.core rec) n Γk e)
    match spineV (← tr Γk T) with
    | (.const S' ls, ps) => do
      match siteOfAll kv.core rec S with
      | some (.inl st) =>
        guard (S' == S && decide (i < st.nfields) && ls.length == st.uvars && ps.length == st.nparams)
        some (projImage st i ls ps e')
      | some (.inr s) =>
        guard (S' == S && decide (i < s.nfields) && ls.length == s.uvars && ps.length == s.nparams + s.nidx)
        some (mImage s i ls (ps.take s.nparams) (ps.drop s.nparams) e')
      | none => match piSiteOf kv.core rec S with
        | some s =>
          guard (S' == S && decide (i < s.nfields) && ls.length == s.uvars && ps.length == s.nparams + s.nidx)
          some (piImage s i ls ps e')
        | none => none
    | _ => none
  | _, _ => none

/-- `trGo` with `n` levels of fuel for its `let` bodies and projection types, and fuel `n` for its projections'
`inferK` and `whnfK`. -/
def trF (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr)) (rec : List RBlock) (Us : List Name) :
    Nat → List Expr → Expr → Option VExpr
  | 0 => fun _ _ => none
  | n + 1 => trGo look kv typeOf rec Us n (trF look kv typeOf rec Us n)

/-- A telescope's domains translated, each in the context of the ones before it. -/
def trTel (tr : List Expr → Expr → Option VExpr) : List Expr → List Expr → Option (List VExpr)
  | _, [] => some []
  | Γk, d :: ds => do return (← tr Γk d) :: (← trTel tr (d :: Γk) ds)

/-! ## Declarations -/

/-- A definition, theorem or opaque constant whose type and value have `ci`'s as images. -/
def DefImage (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock) (n : Name)
    (lps : List Name) (ty val : Expr) (ci : VDefVal) : Prop :=
  ci.name = n ∧ ci.uvars = lps.length ∧ TrK look kv env rec lps lps.length [] [] ty ci.type ∧
    TrK look kv env rec lps lps.length [] [] val ci.value

/-- The constants an axiom or inductive declaration states, with their types: an inductive's types and
constructors, not its recursors (Spec generates its own recursors; for a nested block the kernel's supply the
auxiliary types' levels through `recOvK` and are otherwise checked, see `AdmitsK.nested`). Other declarations give
`[]`. -/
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

/-- An inductive declaration's stated types: each member's type and its constructors' types. -/
def declTypes (tys : List InductiveType) : List Expr :=
  tys.flatMap fun t => t.type :: t.ctors.map (·.type)

/-- Every stated type of the declaration that contains a `let` has an image: a
member type in `env`, the environment before the block, and a constructor type in `b.withTypes env`, the block's
types declared and nothing else of the block (the environment `SBlock.WF` checks constructors in), both with `rec`,
the records before the block.
`WF` checks the records `buildK` reads off the types, where a let is already
substituted; `TrK.letE` types each let's value at its type, dead or not. So a let naming the block's own
constructor or recursor, or a member type's let naming the block's own type, has no image. `b.withTypes env` is some
wherever the premise is used (`SBlock.withTypes_isSome_of_add`; `NestedWF` holds `b.WF env`). The two environments
are taken from the kernel's order in inductive.cpp 858-860 (`check_inductive_types`, `declare_inductive_types`,
`check_constructors`). -/
def LetTyped (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (b : SBlock) (tys : List InductiveType) : Prop :=
  (∀ t ∈ tys, hasLet t.type = true → ∃ e', TrK look kv env rec lps lps.length [] [] t.type e') ∧
  ∀ envC, b.withTypes env = some envC → ∀ t ∈ tys, ∀ c ∈ t.ctors, hasLet c.type = true →
    ∃ e', TrK look kv envC rec lps lps.length [] [] c.type e'

/-- The constructor clause of `LetTyped` is not vacuous in `AdmitsK.plain`: `SBlock.add` starts with
`withTypes`. -/
theorem SBlock.withTypes_isSome_of_add {b : SBlock} {env env' : VEnv} (h : b.add env = some env') :
    (b.withTypes env).isSome = true := by
  unfold SBlock.add at h
  cases hw : b.withTypes env with
  | none => simp [hw] at h
  | some _ => rfl

/-- The inductive declarations of `Core.coreEnv` (CoreModel.lean `coreConsts`): name, parameter count and the full
constructor list. The test that each row matches the kernel's environment is in soulgem,
a file that this repository does not hold; nothing here proves it. -/
def coreShape : List (Name × Nat × List Name) :=
  [(`Eq, 2, [`Eq.refl]), (`Iff, 2, [`Iff.intro]), (`Nonempty, 1, [`Nonempty.intro])]

/-- The quotient's four constants, which `.quotDecl` adds (quot.cpp 47-56). -/
def quotNamesK : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

/-- The log holds a `.quotDecl`: once one is admitted, the kernel's quotient is initialized (quot.cpp 48-49). -/
def quotInK (E : List KDecl) : Bool := (E.map KDecl.decl).any fun d => d matches .quotDecl

/-- A kernel declaration that `base` already holds: the quotient declaration, or a safe axiom or a safe
single-type inductive of `coreShape` (parameter count and every constructor) whose stated constants are constants of
`base` whose types are images of the stated types. The images are read in the step's state (`look`, `kv`, `env`,
`rec`: the log's definitions and Spec's environment and records before the entry), where the kernel reads the stated terms:
a dead let naming an earlier user definition translates. -/
def CoreMatches (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock)
    (base : VEnv) (d : Declaration) : Prop :=
  (d = .quotDecl ∧ ∀ c ∈ quotNamesK, base.constants c ≠ none) ∨
    (declConsts d ≠ [] ∧ (∀ c ∈ declConsts d, ∃ ci, base.constants c.1 = some ci ∧
      ci.uvars = c.2.1.length ∧ TrK look kv env rec c.2.1 c.2.1.length [] [] c.2.2 ci.type) ∧
      match d with
      | .inductDecl _ nps tys u => u = false ∧ ∃ t, tys = [t] ∧ (t.name, nps, t.ctors.map (·.name)) ∈ coreShape
      | .axiomDecl v => v.isUnsafe = false
      | _ => False)

/-- The core entry of `Nonempty`: the kernel accepts a later block nested through `Nonempty` and, read from its
source, through no other core inductive (`Eq` puts the
occurrence in an index, inductive.cpp 383-386; `Iff` in a binding domain, 429-431). -/
def isNonemptyDecl : Declaration → Bool
  | .inductDecl _ _ [t] _ => t.name == `Nonempty
  | _ => false

/-- Some record declares a user type named `n`. -/
def recNamedK (rec : List RBlock) (n : Name) : Bool :=
  rec.any fun r => (r.b.types.take r.nuser).any (·.name == n)

/-- The record after a core entry: `Nonempty`'s entry records Core's literal block (`Admits.coreRecord`), every
other core entry leaves the record unchanged. -/
def coreRecK (d : Declaration) (rec : List RBlock) : List RBlock :=
  if isNonemptyDecl d then rec ++ [RBlock.plain Core.nonemptyBlock] else rec

theorem recNamedK_false {rec : List RBlock} {n : Name} (h : recNamedK rec n = false) :
    ∀ r ∈ rec, ∀ t ∈ r.b.types.take r.nuser, t.name ≠ n := by
  intro r hr t ht he
  have h2 : recNamedK rec n = true :=
    List.any_eq_true.mpr ⟨r, hr, List.any_eq_true.mpr ⟨t, ht, by simp [he]⟩⟩
  rw [h] at h2
  cases h2

/-- A user declaration of Spec's nested form whose types and constructors are images of the kernel's. -/
def UDeclImage (look : Name → Option (List Name × Expr)) (kv : RecView) (env : VEnv) (rec : List RBlock) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (ud : UDecl) : Prop :=
  ud.uvars = lps.length ∧ ud.nparams = nps ∧ ud.types.length = tys.length ∧
    ∀ k < tys.length, ∃ t ∈ tys[k]?, ∃ v ∈ ud.types[k]?, v.name = t.name ∧
      TrK look kv env rec lps lps.length [] [] t.type v.type ∧ v.ctors.length = t.ctors.length ∧
      ∀ m < t.ctors.length, ∃ c ∈ t.ctors[m]?, ∃ vc ∈ v.ctors[m]?, vc.1 = c.name ∧
        TrK look kv env rec lps lps.length [] [] c.type vc.2

/-- A field's sort at fuel `n`: its type inferred, then weak-head normalized to a `Sort` (inductive.cpp
check_constructors). -/
def sortOfK (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr)) (site : Name → Option (Name × Nat × Nat))
    (n : Nat) (Γ : List Expr) (e : Expr) : Option Level := do
  asSort (whnfK look kv typeOf site n) Γ (← inferK look kv typeOf site n Γ e)

/-- A type's Pi telescope with `whnfK` before each binder (as `check_inductive_types` whnfs): the binder domains
as written, and the sort at the end. -/
def teleK (w : List Expr → Expr → Option Expr) : Nat → List Expr → Expr → Option (List Expr × Level)
  | 0, _, _ => none
  | n + 1, Γ, e => match w Γ e with
    | some (.forallE _ d b _) => (teleK w n (d :: Γ) b).map fun p => (d :: p.1, p.2)
    | some (.sort u) => some ([], u)
    | _ => none

/-- Strip `n` Pi binders syntactically (the kernel strips a constructor's parameters without whnf). -/
def dropPis : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .forallE _ _ b _ => dropPis n b
  | _, _ => none

/-- Does `e` name one of `ns` as a constant (`has_ind_occ`)? -/
def mentionsE (ns : List Name) : Expr → Bool
  | .const c _ => ns.contains c
  | .app f a => mentionsE ns f || mentionsE ns a
  | .lam _ t b _ => mentionsE ns t || mentionsE ns b
  | .forallE _ t b _ => mentionsE ns t || mentionsE ns b
  | .letE _ t v b _ => mentionsE ns t || mentionsE ns v || mentionsE ns b
  | .mdata _ e => mentionsE ns e
  | .proj _ _ e => mentionsE ns e
  | _ => false

/-- The levels are the block's level parameters, in order. -/
def isParamsL : List Name → List Level → Bool
  | [], [] => true
  | n :: ns, .param m :: us => n == m && isParamsL ns us
  | _, _ => false

def isBVar (j : Nat) : Expr → Bool
  | .bvar i => i == j
  | _ => false

/-- `is_valid_ind_app` at depth `D` below the parameters: the head is member `k` at the block's levels, the first
`nps` arguments are the parameters, then `nidx[k]` index arguments that do not mention the block. -/
def validIndApp (lps ns : List Name) (nidx : List Nat) (nps D : Nat) (t : Expr) : Option Nat :=
  match spine t with
  | (.const c us, as) => do
    let k ← ns.idxOf? c
    guard (isParamsL lps us && as.length == nps + nidx.getD k 0)
    guard ((List.range nps).all fun i => isBVar (nps + D - 1 - i) (as.getD i (.sort .zero)))
    guard ((as.drop nps).all fun a => !mentionsE ns a)
    some k
  | _ => none

/-- `is_rec_argument`'s walk: `whnfK`, then under each Pi, until a valid application of a member. `some none`: the
walk ends at a term that is not one (not a recursive field); `none`: a `whnf` or the fuel ran out. -/
def certWalk (w : List Expr → Expr → Option Expr) (lps ns : List Name) (nidx : List Nat) (nps : Nat)
    (Γ : List Expr) : Nat → Nat → List Expr → Expr → Option (Option (List Expr × Nat × List Expr))
  | 0, _, _, _ => none
  | n + 1, D, xs, t => match w (xs.reverse ++ Γ) t with
    | some (.forallE _ d b _) => certWalk w lps ns nidx nps Γ n (D + 1) (xs ++ [d]) b
    | some t' => some ((validIndApp lps ns nidx nps D t').map fun k => (xs, k, (spine t').2.drop nps))
    | none => none

/-- A field's certificate. A type that does not mention the block is certified by itself; one that does is
recursive when the walk ends at a valid application; otherwise its `whnfK` reduct, which must not mention the block (a
nested occurrence: `buildK` refuses, so only the nested step can admit the declaration). The walk has fuel `n`; a
walk that runs out gives no certificate. -/
def fieldCertK (w : List Expr → Expr → Option Expr) (tr : List Expr → Expr → Option VExpr)
    (lps ns : List Name) (nidx : List Nat) (nps : Nat) (n D : Nat) (Γ : List Expr) (dom : Expr) : Option FieldCert :=
  if !mentionsE ns dom then (tr Γ dom).map .plain
  else do
    -- a walk with no result (fuel) gives none; `none` here is a walk that ended at no valid application
    match ← certWalk w lps ns nidx nps Γ n D [] dom with
    | some (xs, k, idx) => do
      some (.recursive (← trTel tr Γ xs) k (← idx.mapM (tr (xs.reverse ++ Γ))))
    | none => do
      let w' ← w Γ dom
      guard (!mentionsE ns w')
      some (.plain (← tr Γ w'))

/-- A constructor's fields after its parameters (syntactic Pi binders), each with its type as written, its sort
and its certificate, and the result's index arguments, the result read by `validIndApp` as stated (the kernel's
`check_constructors` walks the spine with no whnf). `D` counts the fields so far; `Γ` holds their types and
the parameters', innermost first. -/
def ctorFields (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr)) (site : Name → Option (Name × Nat × Nat))
    (n : Nat) (tr : List Expr → Expr → Option VExpr) (lps ns : List Name) (nidx : List Nat) (nps : Nat) :
    Nat → List Expr → Expr → Option (List SField × List VExpr)
  | D, Γ, .forallE _ d b _ => do
    let s ← sortOfK look kv typeOf site n Γ d
    let f : SField := ⟨← tr Γ d, ← VLevel.ofLevel lps s, ← fieldCertK (whnfK look kv typeOf site n) tr lps ns nidx nps n D Γ d⟩
    let (fs, idx) ← ctorFields look kv typeOf site n tr lps ns nidx nps (D + 1) (d :: Γ) b
    some (f :: fs, idx)
  | D, Γ, t => do
    -- The kernel reads the result as stated, before any zeta: a `let` on the spine is refused there
    let _ ← validIndApp lps ns nidx nps D t
    some ([], ← ((spine t).2.drop nps).mapM (tr Γ))

/-- The canonical record of a kernel inductive declaration. `look` unfolds definitions, `typeOf` gives constant
types; the block's own types are added for its constructors' fields, as the kernel adds them before checking
constructors; `rec` gives the projection sites (`trF`, `siteInfo`). `none` when a step is not covered (stuck whnf,
fuel `n` runs out, a projection off the sites, a constant with no type in `typeOf`) or the block is nested. A wrong record costs admission, never soundness: `WF` still checks every certificate. -/
def buildK (n : Nat) (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr)) (rec : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) : Option SBlock := do
  let typeOf' : Name → Option (List Name × Expr) := fun c =>
    match tys.find? (·.name == c) with
    | some t => some (lps, t.type)
    | none => typeOf c
  let tr := trF look kv typeOf' rec lps n
  let teles ← tys.mapM fun t => teleK (whnfK look kv typeOf' (siteInfo kv.core rec) n) n [] t.type
  let (tele0, l0) ← teles.head?
  guard (teles.all fun p => nps ≤ p.1.length)
  let params := tele0.take nps
  let ns := tys.map (·.name)
  let nidx := teles.map fun p => p.1.length - nps
  let types ← (tys.zip teles).mapM fun (t, ds, _) => do
    let ctors ← t.ctors.mapM fun c => do
      let (fields, idx) ←
        ctorFields look kv typeOf' (siteInfo kv.core rec) n tr lps ns nidx nps 0 params.reverse (← dropPis nps c.type)
      some ({ name := c.name, type := ← tr [] c.type, fields, idx } : SCtor)
    some ({ name := t.name, type := ← tr [] t.type, indices := ← trTel tr params.reverse (ds.drop nps),
            ctors } : SType)
  some { uvars := lps.length, params := ← trTel tr [] params, level := ← VLevel.ofLevel lps l0, types }

/-- The kernel's `elim_only_at_universe_zero` (inductive.cpp 510-565) on the stated declaration `tys` and Spec's record `b`
of it: `true` when the kernel gives the recursors a motive in `Prop` only. The kernel reads five things; four are in `b` (the
result level's `isNeverZero`, the member and constructor counts, and each field's sort, the test `Spec.SBlock.large`
makes too), and the fifth is read from the stated text here: whether a field's variable is itself an argument of the
constructor's result as stated, not of its image (a `let` or `mdata` around the argument hides it from the kernel
and not from Spec, `SBlock.large` reading `c.idx`, the image). `dropPis` strips the parameters and the fields
without whnf, as the kernel does. A declaration that does not have that shape gives `false`: `buildK` has refused it. -/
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

/-- The recursors `padL` pads: `c` is the recursor of a member of a plain block of `E` whose record is large and whose
stated declaration the kernel reads as small (`rawSmall`). A function of the stated declarations (`.decl`; no `KRec`) and
Spec's records. -/
def smallRec (E : List KDecl) (rec : List RBlock) (c : Name) : Bool :=
  (E.map KDecl.decl).any fun d => match d with
    | .inductDecl _ nps tys _ => tys.any fun t => c == .str t.name "rec" && rec.any fun r =>
      r.tr.types.isEmpty && r.tr.aux.isEmpty && r.b.large && r.b.types.map (·.name) == tys.map (·.name) &&
        rawSmall r.b tys nps
    | _ => false

/-- The domains of a type's Pi spine, outermost first, read as written: the kernel's `while (is_pi(t)) { ...
binding_domain(t) ...; t = binding_body(t); }` in `is_rec` (inductive.cpp 296-317), which neither reduces nor
instantiates. -/
def piDomains : Expr → List Expr
  | .forallE _ t b _ => t :: piDomains b
  | _ => []

/-- The kernel's `is_rec` (inductive.cpp 296-317) on a stated inductive declaration: some Pi binder domain of some constructor
type, a parameter's or a field's, has a constant that names a type of the declaration (`mentionsE`: `find` enters let
types, values and bodies, mdata and a projection's structure argument; a literal and a projection's structure name
are not constants). The kernel computes the flag (inductive.cpp 1237, 1240, 348-349) on the auxiliary declaration
that `elim_nested_inductive_fn` builds, over the user and `_nested` names, and stores it unchanged on the user types
(1281-1288); on a
declaration the kernel accepts that is this function of the stated user declaration (a nested occurrence names a
user type and sits in a field domain, since `is_valid_ind_app` refuses one in
the result, inductive.cpp 369-387). Not Spec's image: `SBlock.nonRec` reads the fields only, after `TrK` has substituted lets, so it
misses a member named in a parameter domain or a dead let. -/
def isRecTys (tys : List InductiveType) : Bool :=
  let ns := tys.map (·.name)
  tys.any fun t => t.ctors.any fun c => (piDomains c.type).any (mentionsE ns)

/-- The kernel's `is_rec` of the block that declares `J`, from its stated declaration in the log `E` (`isRecTys`): the flag
`is_non_rec_structure` reads (inductive.cpp 28-33). `true`, so no structure-like iota, when no inductive declaration of
`E` declares `J`; every record's declaration is in `E` (`AdmitsK.plain`, `AdmitsK.nested`). -/
def isRecK (E : List KDecl) (J : Name) : Bool :=
  ((E.map KDecl.decl).findSome? fun d => match d with
    | .inductDecl _ _ tys _ => if tys.any (·.name == J) then some (isRecTys tys) else none
    | _ => none).getD true

/-- The iota rules of the recursor `c` of a plain block of `rec`, from Spec's record (`SBlock.ruleRhs`), in the
kernel's language (`toExprK small`): a `small` recursor's rules are Spec's at motive level `0`, over the block's own
levels, with its own recursors at the kernel's levels. `structLike` is the kernel's `is_non_rec_structure` (inductive.cpp
28-33), with the flag `isRec` gives (`isRecK`, the kernel's `is_rec` of the stated declaration). -/
def iotaOfPlain (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) : Option IotaK :=
  rec.findSome? fun r =>
    let b := r.b
    if !(r.tr.types.isEmpty && r.tr.aux.isEmpty) then none else
    (List.range b.ntypes).findSome? fun d =>
      if b.recName d == c then
        let uv := if small c then b.uvars else b.recUvars
        let rhs (q : Nat) : VExpr :=
          if small c then (b.ruleRhs d q).instL (.zero :: ownLevels b.uvars) else b.ruleRhs d q
        let t := b.types[d]!
        some { lps := (List.range uv).map (.num `_u ·), nparams := b.nparams, npre := b.pre,
               nidx := t.indices.length,
               rules := (List.range t.ctors.length).map fun q =>
                 ((t.ctors[q]!).name, (t.ctors[q]!).fields.length, toExprK small (rhs q)),
               indName := t.name,
               -- the kernel's `init_K_target` (inductive.cpp 582-589): one type, result level `normalizes_to_zero`, one constructor,
               -- no fields
               isK := b.ntypes == 1 && vlevelAlwaysZero b.level && t.ctors.length == 1 &&
                 ((t.ctors[0]?).map (·.fields.isEmpty)).getD false,
               structLike := t.ctors.length == 1 && t.indices.isEmpty && !isRec t.name }
      else none

/-- The facts of an inductive `C` that the kernel's `inductive_reduce_rec` (inductive.h 75-119) depends on when `C` heads a
major, from the record that declares `C` as a user type, plain or nested (`RBlock.find`): `is_non_rec_structure`
(inductive.cpp 28-33, read by `to_cnstr_when_structure`, inductive.h 59-72), as the expression `iotaOfPlain` and
`iotaOfNested`'s user branch give `structLike`, with `isRec` the kernel's block-wide `is_rec` of `C`'s stated declaration
(`isRecK`); and the
parameter count the kernel strips from a constructor major (`major_args.size() - nfields`, inductive.h 107-110) and from the
major's type in eta (the constructor's `get_nparams`, inductive.cpp 93-94). On a constructor of `C` applied to all
its arguments both are `C`'s parameter count, the number `whnfS` checks (`margs.length == I.nparams + nf`) and takes
(`targs.take I.nparams`). -/
def indFactsOf (isRec : Name → Bool) (rec : List RBlock) (C : Name) : Option (Nat × Bool) :=
  (RBlock.find rec C).bind fun (r, d) => (r.b.types[d]?).map fun t =>
    (r.b.nparams, t.ctors.length == 1 && t.indices.isEmpty && !isRec C)

/-- The iota rules of a nested record's recursor `c`: the restored recursors' (`nestedRecs`, the
ones `nestedPin` pins against the kernel's) rules, read as a plain block's are. A user type's recursor reads its own type.
An auxiliary recursor `T.rec_i` (`auxRecTable`) has a container constructor as its major, so, as the kernel's
`get_major_induct` gives: `indName` is the container (the head of the auxiliary type's key), and `nparams` and
`structLike` are the container's facts (`indFactsOf`, from a plain or a nested record): `structLike` is the kernel's
`is_non_rec_structure` of the container (inductive.cpp 28-33), and `nparams` is the count the kernel strips from a
constructor major of the container (inductive.h 107-110); no iota when no record declares the container. `isK` is false: a nested block has two types or more, and the kernel's `init_K_target` wants
one. -/
def iotaOfNested (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) : Option IotaK :=
  rec.findSome? fun r =>
    if r.tr.aux.isEmpty then none else
    let b := r.b
    -- the names first: `whnfS` asks `iota` at every constant head, and `nestedRecs` restores every recursor
    let names := (List.range r.nuser).map b.recName ++ (auxRecTable b r.nuser).map (·.2)
    if !names.contains c then none else
    let outs := nestedRecs r.tr b r.nuser
    (List.range outs.length).findSome? fun d => do
      let o ← outs[d]?
      guard (o.name == c)
      let t ← b.types[d]?
      let lps := (List.range b.recUvars).map (.num `_u ·)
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
               isK := false, structLike := sl }

/-- The iota rules of the recursor `c`: a plain record's, else a nested record's. -/
def iotaOf (small : Name → Bool) (isRec : Name → Bool) (rec : List RBlock) (c : Name) : Option IotaK :=
  (iotaOfPlain small isRec rec c).orElse fun _ => iotaOfNested small isRec rec c

/-- A constructor of a record's user type, with its parameter count (`reduce_proj_core` reads `nparams` of the
constructor). A nested record's auxiliary constructors are not constants (the kernel restores them to the containers'). -/
def ctorParamsOf (rec : List RBlock) (c : Name) : Option Nat :=
  rec.findSome? fun r =>
    if (r.b.types.take r.nuser).any (·.ctors.any (·.name == c)) then some r.b.nparams else none

/-- Recursor rule expected for each core inductive of `Core.coreEnv` (constructor name, field count, iota rhs). -/
def coreRecRule : Name → Option (Name × Nat × VExpr)
  | `Eq => some (`Eq.refl, 0, Core.Eq_rec_iota0.rhs)
  | `Iff => some (`Iff.intro, 2, Core.Iff_rec_iota0.rhs)
  | `Nonempty => some (`Nonempty.intro, 1, Core.Nonempty_rec_iota0.rhs)
  | _ => none

/-- The three core inductives' recursors as `Core.coreEnv` states them: for the inductive, the number of
recursor levels, constructor parameters, parameters, motives and minors (`npre`) and indices, the constructor, and
the flags `isK` and `structLike`. Pinned against `Core` by `coreIotaRows_ok`. `Eq` is K (`init_K_target`); `Iff` and
`Nonempty` are structure-like in `Prop`, so structure eta never fires on them. -/
def coreIotaRows : List (Name × Nat × Nat × Nat × Nat × Bool × Bool) :=
  [(`Eq, 2, 2, 4, 1, true, false), (`Iff, 1, 2, 4, 0, false, true), (`Nonempty, 1, 1, 3, 0, false, true)]

/-- The iota rule of a core recursor, from `Core` (`coreRecRule`: `Core.Eq_rec_iota0.rhs` etc., model-proved), as a
kernel term; no `KRec`. `none` for any other name. -/
def coreIotaOf (c : Name) : Option IotaK :=
  coreIotaRows.findSome? fun (n, uv, np, npre, nidx, k, sl) =>
    if c == .str n "rec" then (coreRecRule n).map fun (cn, nf, rhs) =>
      { lps := (List.range uv).map (.num `_u ·), nparams := np, npre := npre, nidx := nidx,
        rules := [(cn, nf, toExprK (fun _ => false) rhs)], indName := n, isK := k, structLike := sl }
    else none

/-- `E` holds the core declaration of `n` (`AdmitsK.core` took it; `CoreMatches` ties it to `base`). -/
def hasCoreDecl (E : List KDecl) (n : Name) : Bool :=
  (E.map KDecl.decl).any fun d => match d with
    | .inductDecl _ _ [t] _ => t.name == n
    | _ => false

/-- The core recursors' iota rules, present exactly when `E` holds the core declaration. -/
def coreIota (core : Name → Bool) (E : List KDecl) (c : Name) : Option IotaK :=
  match c with
  | .str n "rec" => if core n && hasCoreDecl E n then coreIotaOf c else none
  | _ => none

/-- A core constructor's parameter count, present exactly when `E` holds its inductive. -/
def coreCtorParams (core : Name → Bool) (E : List KDecl) (c : Name) : Option Nat :=
  coreIotaRows.findSome? fun (n, _, np, _, _, _, _) =>
    match coreRecRule n with
    | some (cn, _, _) => if core n && c == cn && hasCoreDecl E n then some np else none
    | none => none

/-- The view of the blocks admitted so far, from the kernel declarations `E` and Spec's records `rec`, under the
gate `core`. -/
def recViewG (core : Name → Bool) (E : List KDecl) (rec : List RBlock) : RecView :=
  { small := smallRec E rec,
    iota := fun c => (iotaOf (smallRec E rec) (isRecK E) rec c).orElse fun _ => coreIota core E c,
    ctor := fun c => (ctorParamsOf rec c).orElse fun _ => coreCtorParams core E c,
    core := core,
    quotOn := core `Quot.lift || quotInK E }

/-- The view with every name `base`'s: the view over `Core.coreEnv` (`coreAt_coreEnv`), which K1 and the chain read. -/
def recView (E : List KDecl) (rec : List RBlock) : RecView := recViewG (fun _ => true) E rec

/-- The names Spec_K answers by name: the core inductives' iota, constructor parameters and projection sites, and the
quotient's initialization, read at `Quot.lift` (a closed sub-base holds the quotient's four names together, and the
chain's `HBase` names `Quot.lift`). -/
def gateNames : List Name := [`Eq, `Iff, `Nonempty, `Quot.lift]

/-- `n`, if it is a gated name, is `base`'s. -/
def coreAt (base : VEnv) (n : Name) : Bool := !(gateNames.contains n) || (base.constants n).isSome

/-- `buildK` as the steps call it: over the entries `E` before the declaration and Spec's environment and records
after them. -/
def buildE (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) : Option SBlock :=
  buildK n (defValOf E) (recViewG core E rec) (typeOfEnvV (recViewG core E rec).small env) rec lps nps tys

/-- Levels pointwise up to `levelEqB`. -/
def levelsUpTo : List VLevel → List VLevel → Bool
  | [], [] => true
  | u :: us, v :: vs => Soulgem.SpecK.NatOps.levelEqB u v && levelsUpTo us vs
  | _, _ => false

/-- Structural equality of `VExpr` with every level compared by `levelEqB` (route U1). The kernel's level instantiation rebuilds a `max`/`imax` node through
`update_max`/`update_imax`, which simplify (`mk_max`, `mk_imax`) only when a child changed by pointer (level.cpp
231-300 at 4.36), while Spec's `instK` applies `mkMax` to every `max` with a parameter (Spec/Level.lean 68-73); so a kernel recursor and
Spec's can differ by level equivalence alone, and the pins compare up to it. Each simplification preserves the
level's value (`levelEqB_sound` gives `≈`), and the pins are no premise of soundness (`AdmitsK.toAdmits`). -/
def eqUpToLv : VExpr → VExpr → Bool
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => Soulgem.SpecK.NatOps.levelEqB u v
  | .const c us, .const d vs => c == d && levelsUpTo us vs
  | .app f a, .app g b => eqUpToLv f g && eqUpToLv a b
  | .lam t b, .lam s c => eqUpToLv t s && eqUpToLv b c
  | .forallE t b, .forallE s c => eqUpToLv t s && eqUpToLv b c
  | _, _ => false

/-- A pin's comparison of the kernel's side (translated; `none` when the translation fails) with Spec's. -/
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

/-- U1 is weaker than the structural `==` it replaces: no pin that `==` accepted is refused (U1's kill). -/
theorem pinEq_of_beq {a : Option VExpr} {y : VExpr} (h : (a == some y) = true) : pinEq a y = true := by
  have : a = some y := by simpa using h
  subst this
  exact eqUpToLv_refl y

/-- `consumeAnn` at every Pi and lambda domain, recursively. The kernel strips a recursor's binder with
`consume_type_annotations` of the raw stated type, which stops at a head `let` or `mdata`; Spec strips the image
(`SBlock.binder`). The two sides differ then by annotation heads on binder domains only, which `annNorm` removes on
both sides. -/
def annNorm : VExpr → VExpr
  | .app f a => .app (annNorm f) (annNorm a)
  | .lam t b => .lam (consumeAnn (annNorm t)) (annNorm b)
  | .forallE t b => .forallE (consumeAnn (annNorm t)) (annNorm b)
  | e => e

/-- `annNorm` only reads a binder domain through `consumeAnn`, so stripping annotations first changes nothing.
(The unqualified `annNorm (consumeAnn e) = annNorm e` is false for an `optParam` head: `annNorm` keeps the app.) -/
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

/-- RecPin at one instantiation: the kernel's recursors are Spec's generated ones, with `f` applied, translated, up
to `annNorm`. Every kernel recursor is pinned to Spec's recursor of its name (`uv` universes, `recType` and every stored
rule: `ruleRhs`, with the rule's constructor and field count), every Spec recursor has a kernel recursor of its name,
and the counts agree. The pin reads `recs` by name, never by position: lean4export writes a block's recursors in its
own order (Init's `Lean.Syntax` record lists `rec_2, rec, rec_1`; Mathlib fc4f59e5's 37 of 42 nested and 8 of 11
mutual records differ from Spec's order), and `recPinG_perm` shows the verdict is the same for every order. -/
def recPinG (tr : List Name → Expr → Option VExpr) (b : SBlock) (recs : List KRec) (uv : Nat) (f : VExpr → VExpr) :
    Bool :=
  recs.length == b.ntypes && (List.range b.ntypes).all (fun d => recs.any (·.name == b.recName d)) &&
  recs.all fun r =>
    match (List.range b.ntypes).find? (fun d => r.name == b.recName d) with
    | none => false
    | some d =>
      let cs := (b.types[d]!).ctors
      r.name == b.recName d && r.lps.length == uv &&
        pinEq ((tr r.lps r.type).map annNorm) (annNorm (f (b.recType d))) &&
        r.rules.length == cs.length && (List.range cs.length).all fun q =>
          match r.rules[q]? with
          | none => false
          | some (cn, nf, rhs) =>
            cn == (cs[q]!).name && nf == (cs[q]!).fields.length &&
              pinEq ((tr r.lps rhs).map annNorm) (annNorm (f (b.ruleRhs d q)))

/-- RecPin: Spec's generated recursors are the kernel's, translated. A check on the record `buildK` made; Spec's
environment is still `b.add`'s. `tr` translates a closed kernel term at the recursor's level names (`trClosed`).
When the kernel reads the declaration as small and Spec's record is large (`rawSmall`), the kernel's recursor is Spec's at
motive level `0` (`recPinG`'s `f`), with the block's own levels. -/
def recPinB (tr : List Name → Expr → Option VExpr) (tys : List InductiveType) (nps : Nat) (b : SBlock)
    (recs : List KRec) : Bool :=
  if b.large && rawSmall b tys nps then
    recPinG tr b recs b.uvars (·.instL (.zero :: ownLevels b.uvars))
  else recPinG tr b recs b.recUvars id

/-- CoreRecPin: a core inductive's kernel recursor matches `base`'s recursor constant (name, universe count, type)
and `Core.coreEnv`'s iota rule rhs; non-inductive core entries (`.quotDecl`, `.axiomDecl`) carry no recursors. -/
def coreRecPinB (tr : List Name → Expr → Option VExpr) (base : VEnv) (d : Declaration) (recs : List KRec) :
    Bool :=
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
  | _ => recs.isEmpty

/-- A closed kernel term's image as the pins read it, over the entries `E` before the declaration, the view `kv` and
Spec's `env` and records `rec` after them. -/
def trClosed (n : Nat) (E : List KDecl) (kv : RecView) (env : VEnv) (rec : List RBlock) (Us : List Name) (e : Expr) :
    Option VExpr :=
  trF (defValOf E) kv (typeOfEnvV kv.small env) rec Us n [] e

/-- `buildK` as `AdmitsK.plain` calls it: over the entries before an inductive declaration and Spec's environment
and records after them. -/
def KDecl.build (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock) (k : KDecl) :
    Option SBlock :=
  match k.decl with
  | .inductDecl lps nps tys _ => buildE core n E env rec lps nps tys
  | _ => none

/-- `recPinB` as `AdmitsK.plain` reads it: the kernel's recursors `recs` of the declaration, translated over the
view of `E` and `rec` with the block itself added, which is how its own recursors (a rule's recursive call) are
padded. -/
def plainPin (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) (b : SBlock) : Bool :=
  recPinB (trClosed n E (recViewG core (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (rec ++ [RBlock.plain b])) env
    rec)
    tys nps b recs

/-- The environment a plain block leaves. The kernel gives a block
structure eta (`try_eta_struct_core`, type_checker.cpp 852-868, the test at 859) and unit-like defeq
(`is_def_eq_unit_like`, 1116-1126) only when `is_non_rec_structure` holds (inductive.cpp 28-33), so never when `is_rec`
holds (`isRecTys`, read on the stated declaration). When `isRecTys` is false the image names no member, so `nonRec` holds and Spec's rules (`SBlock.etaRules`) are the kernel's: `Admits.plain`
adds them. When it is true Spec adds none (`Admits.plainNoEta`), as the kernel has none; Spec's `nonRec` reads the image's
fields only and would miss a member named in a parameter domain or a dead let. -/
def plainEnvK (tys : List InductiveType) (b : SBlock) (env' : VEnv) : VEnv :=
  if isRecTys tys then env' else b.addEta env'

/-- The hidden projections of a record, after its block step: for each user member `j` with
`piCtor? j = some c`, `Admits.smallProj` (constants and iota rules), then `Admits.smallEta` when the stated
declaration is not recursive (the kernel's `is_rec`, as `plainEnvK` gates eta) and the member has
no index, and Spec's `nonRec` holds (as `addEta` reads it; `isRecTys` false gives it). `none` when a π name is taken (never on an escaped log: `escLit_ne_piName`,
`piName_injective`) or is one the record restores (`Admits.smallProj`'s premise). The restored-name case
is argued, not proved: π names are under the root `_litj`; a restored name is an auxiliary
type or recursor name under `elimK`'s root `_nested`, or an escaped container constructor's name that `replacePrefix`
left unchanged, whose root `escRootStr` maps away from `_litj`. A lemma per source, `rootComp ≠ some "_litj"`, would
prove it. -/
def piEnvK (tys : List InductiveType) (r : RBlock) (env : VEnv) : Option VEnv :=
  (List.range r.nuser).foldlM (fun env j => match r.b.piCtor? j with
    | none => some env
    | some c => do
      if (List.range c.fields.length).any fun i => decide (piNames r j i ∈ r.restoredNames) then none else
      let env ← r.addPiProj (piNames r j) j c env
      if !isRecTys tys && r.b.nonRec && (r.b.types[j]!).indices.isEmpty then
        some (env.addDefEq (r.b.etaRulePM (piNames r j) j c))
      else some env) env

/-! ## The nested step's record, computed (determinism by construction)

A nested declaration's user declaration, translation, certified block and families are functions of the kernel
declaration and the admitted prefix, as `buildK` is for a plain block. `udOfK` translates the stated types with the
block's own kernel types visible (the kernel's `check_constructors` reads constructor types after `declare_inductive_types`);
`elimK` is the kernel's `elim_nested_inductive_fn` on the kernel's terms (lets kept, containers from the log through
`indKOf`); the certified block is `buildK` on `elimK`'s translated declaration; `trOfK` is the translation Spec's
`Admits.nested` receives, which `TrExtends` ties to the user declaration; `familiesForK` reads the families off the heads of the auxiliary keys of the kernel's translation and relates
slots to auxiliary types by key alone (`keyRelB`; Spec has no slot-to-auxiliary index, so the kernel's
grouping of auxiliary types is never predicted). `nestedPin` checks the restored recursors against
the kernel's and is never a source. -/

/-- The user declaration of a kernel declaration: every type and constructor type translated by `trF` with the
block's own kernel types visible to `typeOf` (as `buildK`'s `typeOf'`). A function of `E`'s prefix: no `env'`. -/
def udOfK (n : Nat) (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr))
    (rec : List RBlock) (lps : List Name) (nps : Nat) (tys : List InductiveType) : Option UDecl := do
  let typeOf' : Name → Option (List Name × Expr) := fun c =>
    match tys.find? (·.name == c) with
    | some t => some (lps, t.type)
    | none => typeOf c
  let tr := trF look kv typeOf' rec lps n []
  let types ← tys.mapM fun t => do
    let ty ← tr t.type
    let cs ← t.ctors.mapM fun c => do return (c.name, ← tr c.type)
    return ({ name := t.name, type := ty, ctors := cs } : UType)
  return { uvars := lps.length, nparams := nps, types }

/-! ### `familiesForK`: the families of the kernel's translation (with `famAtB` and the helpers it reads)

The level test `leN` repeats Examples/Checker/LevelDec.lean 9-210 (definitions only: Spec cannot import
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

/-- `leN`: case split on every parameter (zero, or a successor), then the syntactic test on normal forms. -/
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

/-- `a` and `b` differ in shape, or two corresponding levels differ at the assignment `ls`: a refutation of `EqL`. -/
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

/-- The size of every level in a key, summed: above every constant and offset the key's levels contain. -/
def keyLevelSize : VExpr → Nat
  | .sort u => levelSizeK u
  | .const _ us => us.foldl (fun s u => s + levelSizeK u) 0
  | .app f a | .lam f a | .forallE f a => keyLevelSize f + keyLevelSize a
  | _ => 0

/-- Assignments of `n` universe parameters that tell apart any two keys whose levels are not equivalent, for `N`
above every constant and offset in both. For each set `Z` of parameters at 0: the others at 1, and each other one
at `N` with the rest at 1. On such a region every level is 0 or `max c (max_i (u_i + k_i))` (an `imax` is 0 or a
`max` there, by induction), so its value with the others at 1 gives `c`'s effect and each `u_i = N` reading gives
whether `u_i` occurs and its `k_i`. Any list is sound for `keyRefB`; this one leaves no inequivalent pair unrefuted. -/
def refuteAssignments (n N : Nat) : List (List Nat) :=
  (List.range (2 ^ n)).flatMap fun z =>
    let base := (List.range n).map fun p => if z.testBit p then 0 else 1
    base :: ((List.range n).filter (fun i => !z.testBit i)).map fun i => base.set i N

section
variable (tr : Translated) (b : SBlock) (nuser : Nat)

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
      RestoreSafe r.tr r.b r.nuser &&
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
    | some fb, some fJ => fieldCorrB tr b nuser F earlier r k fb fJ
    | _, _ => false

def slotCorrB (earlier : Nat → Bool) (F : Fam) (r : RBlock) (g σ : Nat) : Bool :=
  match tr.aux[g]?, b.types[nuser + g]?, r.b.types[σ]? with
  | some a, some t, some tJ =>
    eqLTelB F.lv F.Ds 0 t.indices tJ.indices && t.ctors.length == tJ.ctors.length &&
    (List.range t.ctors.length).all fun q => match t.ctors[q]?, tJ.ctors[q]? with
      | some cb, some cJ => ctorCorrB tr b nuser F earlier r a tJ cb cJ
      | _, _ => false
  | _, _, _ => false

/-- Every slot has a key-related auxiliary type, and every auxiliary type passes against the slot or is refuted as
key-related to it (`keyRefB`): which of ours the kernel made for a slot is never asked. -/
def famAtB (earlier : Nat → Bool) (F : Fam) (r : RBlock) : Bool :=
  F.Ds.length == r.b.nparams && F.lv.length == r.b.uvars &&
  equivB b.level (r.b.level.inst F.lv) &&
  F.Ds.all (fun D => !mentions (keyHidden tr b nuser) D) &&
  (List.range r.b.ntypes).all fun σ =>
    (List.range tr.aux.length).any (keyRelB tr F r · σ) &&
    (List.range tr.aux.length).all fun g => keyRefB tr b F r g σ || slotCorrB tr b nuser earlier F r g σ

/-- Auxiliary type `g` is key-related to a slot of one of the families. -/
def coveredB (rec : List RBlock) (fams : List Fam) (g : Nat) : Bool :=
  (List.range fams.length).any fun j => match fams[j]? with
    | some F => match rec[F.ri]? with
      | some r => (List.range r.b.ntypes).any (keyRelB tr F r g ·)
      | none => false
    | none => false

/-- User constructor `c` names, in its translated type, only auxiliary types `earlier` holds (`CtorReady`). -/
def ctorReadyB (earlier : Nat → Bool) (c : SCtor) : Bool :=
  (List.range tr.aux.length).all fun g => match tr.aux[g]? with
    | some a => !mentions [a.name] c.type || earlier g
    | none => true

end

/-- The position in `rec` of the block declaring user type `J`. -/
def recIdx (rec : List RBlock) (J : Name) : Option Nat :=
  (List.range rec.length).find? fun i =>
    (List.range rec[i]!.nuser).any fun d => (rec[i]!.b.types[d]!).name == J

/-! ### `elimK`: the kernel's nested elimination on its own terms

The kernel translates a nested declaration before it checks it (`operator()` at inductive.cpp
1136-1166 of the struct `elim_nested_inductive_fn` at inductive.cpp 973): it visits every
subterm of each constructor type below its parameters in `replace`'s order (an
application's function then its argument, a binder's domain then its body, a let's type, value and body, under
`mdata` and `proj`), replaces a nested occurrence `I Ds is` by an auxiliary type applied to the parameters and `is`,
and appends one auxiliary type per member of `I`'s block, whose constructor types the same loop processes later.
`elimK` is that loop on `Expr` with the lets kept: an occurrence that only a let's value holds is nested (e.g.
`ULB.mk : (let X : Type := List ULB; Prop) → ULB`), the auxiliary types come in the kernel's order where a let is
used, and a container's type and constructor types are read from the log, lets kept, as the kernel's environment
holds them. The parameters stay bound variables: below `d` binders under them, a variable `< d` is local (the
kernel's loose bound variable) and a variable `≥ d` is a parameter. -/

/-- An inductive type as the kernel's environment holds it (`inductive_val` and its constructors' `constant_info`):
its declaration's level names and parameter count, its block's members, its type and its constructors as stated. -/
structure IndK where
  lps : List Name
  nparams : Nat
  all : List Name
  type : Expr
  ctors : List (Name × Expr)

/-- `I`'s entry among the declarations `ds` (the kernel's `m_env.find` for the log checked from empty; the last
declaration of `I`, as `indParamsOf`). -/
def indKOf (ds : List Declaration) (I : Name) : Option IndK :=
  ds.foldl (fun acc d => match d with
    | .inductDecl lps nps tys _ => match tys.find? (·.name == I) with
      | some t => some { lps, nparams := nps, all := tys.map (·.name), type := t.type,
                         ctors := t.ctors.map fun c => (c.name, c.type) }
      | none => acc
    | _ => acc) none

/-- The kernel's `is_equal` on every node kind (expr_eq_fn.cpp 23-123): binder names and infos ignored, `mdata`,
`let`, literal and projection nodes compared as nodes, a let's `nondep` flag compared (line 109; two keys that differ only there are two auxiliary types), an `mdata` payload compared as
the kernel's `list_ref` of entries, in order (line 75; util/kvmap.cpp 23-26 compares each value with
`lean_data_value_beq`, `DataValue`'s `==`), not by `KVMap`'s `==`, which is `eqv` and ignores order. `m_nested_aux`'s lookup (inductive.cpp 1071-1080) uses it. -/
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

/-- Some loose bound variable in `[k, k + d)`: a variable bound inside the constructor type, below its parameters
(the kernel's `has_loose_bvars`, whose parameters are free variables). -/
def hasLocalE (d : Nat) : Expr → (k : Nat := 0) → Bool
  | .bvar i, k => decide (k ≤ i) && decide (i < k + d)
  | .app f a, k => hasLocalE d f k || hasLocalE d a k
  | .lam _ t b _, k => hasLocalE d t k || hasLocalE d b (k + 1)
  | .forallE _ t b _, k => hasLocalE d t k || hasLocalE d b (k + 1)
  | .letE _ t v b _, k => hasLocalE d t k || hasLocalE d v k || hasLocalE d b (k + 1)
  | .mdata _ e, k => hasLocalE d e k
  | .proj _ _ e, k => hasLocalE d e k
  | _, _ => false

/-- Lower the loose bound variables at or above `k` by `d` (`e` has none in `[k, k + d)`): a term under `d` binders
read over the parameters alone (`replace_params`). -/
def lowerE (d : Nat) : Expr → (k : Nat := 0) → Expr
  | .bvar i, k => .bvar (if i < k then i else i - d)
  | .app f a, k => .app (lowerE d f k) (lowerE d a k)
  | .lam x t b bi, k => .lam x (lowerE d t k) (lowerE d b (k + 1)) bi
  | .forallE x t b bi, k => .forallE x (lowerE d t k) (lowerE d b (k + 1)) bi
  | .letE x t v b nd, k => .letE x (lowerE d t k) (lowerE d v k) (lowerE d b (k + 1)) nd
  | .mdata m e, k => .mdata m (lowerE d e k)
  | .proj s i e, k => .proj s i (lowerE d e k)
  | e, _ => e

/-- `f as`. -/
def appsK (f : Expr) (as : List Expr) : Expr := as.foldl .app f

/-- The first `n` Pi binders (name, domain, info), outermost first, and the rest: the kernel's `get_params`
(inductive.cpp 1126-1134), syntactic; `none` where it throws. -/
def paramsK : Nat → Expr → Option (List (Name × Expr × BinderInfo) × Expr)
  | 0, e => some ([], e)
  | n + 1, .forallE x t b bi => (paramsK n b).map fun (Ps, e) => ((x, t, bi) :: Ps, e)
  | _, _ => none

/-- `lctx.mk_pi(As, e)`: `e` closed over the parameter binders `Ps`. -/
def forallTelK (Ps : List (Name × Expr × BinderInfo)) (e : Expr) : Expr :=
  Ps.foldr (fun (x, t, bi) b => .forallE x t b bi) e

/-- `instantiate_pi_params` (inductive.cpp 1045-1051): strip one Pi binder per argument, each instantiated with
it; `none` where the kernel throws `ill-formed`. -/
def instPisK : Expr → List Expr → Option Expr
  | e, [] => some e
  | .forallE _ _ b _, D :: Ds => instPisK (instE b D) Ds
  | _, _ => none

/-! #### The kernel's levels on the auxiliary types

The kernel builds an auxiliary type's constructors by instantiating a container's constructor types at the occurrence's
levels (`instantiate_lparams`), and `instantiate` rebuilds a `max` or `imax` with `mk_max`/`mk_imax` when a child
changed by pointer (level.cpp 268-275), so the levels it produces depend on which level objects it allocated. Which later occurrences share an auxiliary type is decided by `is_equal` on those
levels. Spec_K does not recompute them: the kernel's recursor carries them. `restore_nested` gives every recursor of
the block its motives (one per type of the translation, the auxiliary ones included, in order) and minor premises (one
per constructor, in order) with each auxiliary constructor's fields and result indices as the kernel instantiated
them, nested occurrences restored to their keys (`is_equal` to the replaced subterm). Spec_K computes each auxiliary
type's shape as before and takes every level from the kernel's term at the same position (`ovK`); where the two differ in
shape it keeps its own term, which can cost admission and never soundness (`NestedWF` and the pins check the result,
and Spec compares levels up to equivalence). -/

/-- The kernel's term below an application, binder, `let`, `mdata` or projection node, read without matching `e`: the
subterm where `k` has that node, else `ovNone`, which carries no level, so the position keeps `e`'s. -/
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

/-- The levels of a constant `c ls` at the kernel's term `k`: `k`'s where it is `c` with as many levels. -/
def ovLvls (c : Name) (ls : List Level) : Expr → List Level
  | .const c' ls' => if c == c' && ls.length == ls'.length then ls' else ls
  | _ => ls

/-- The level of a sort at the kernel's term `k`. -/
def ovSort (l : Level) : Expr → Level
  | .sort l' => l'
  | _ => l

/-- `e` with the universe levels of the kernel's term `k` at the same position: a constant of the same name and level
count takes `k`'s levels, a sort takes `k`'s level. Binder names and infos and bound variable indices are not compared
(`is_equal` ignores the first two; the kernel's term sits under the recursor's motives and minors, so its indices are
shifted). A position where the two differ in shape keeps `e`'s levels. The result has `e`'s shape by definition: `k` is
read only through `kFn`, `kDom`, ... and `ovLvls`, `ovSort`, so `ovK` changes levels and nothing else. -/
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

/-- The last arguments of `e`'s application spine overlaid with `ks` (last first). -/
def ovArgsK : Expr → List Expr → Expr
  | .app f a, ks => .app (ovArgsK f ks.tail) (ovK a (ks.headD ovNone))
  | e, _ => e

/-- The body after every Pi binder. -/
def stripPisK : Expr → Expr
  | .forallE _ _ b _ => stripPisK b
  | e => e

/-- An auxiliary constructor's type below the parameters, `∀ fields, J Ds idx`, with the levels of its minor premise
`∀ fields, ∀ IHs, motive idx (c params fields)`: field by field, then the result's indices from the motive's arguments.
A let the kernel's term does not have (`whnf` in `mk_rec_infos`) keeps its levels and its body is read against the same
term. -/
def ovCtorK : Expr → Expr → Expr
  | .forallE x t b bi, k => .forallE x (ovK t (kDom k)) (ovCtorK b (kBody k)) bi
  | .letE x t v b nd, k => match k with
    | .letE _ t' v' b' _ => .letE x (ovK t t') (ovK v v') (ovCtorK b b') nd
    | _ => .letE x t v (ovCtorK b k) nd
  | .mdata m e, k => .mdata m (ovCtorK e k)
  | e, k => ovArgsK e (spine (stripPisK k)).2.dropLast.reverse

/-- `f` below the first `n` Pi binders of `e` (the parameters, which the kernel's terms do not carry). -/
def ovSkipK (f : Expr → Expr) : Nat → Expr → Expr
  | 0, e => f e
  | n + 1, .forallE x t b bi => .forallE x t (ovSkipK f n b) bi
  | _, e => e

/-- The constructors `cs` overlaid with the minor premises `ms` in order (a missing premise reads `ovNone`). -/
def ovCtorsK (nps : Nat) : List Expr → List Constructor → List Constructor
  | ms, c :: cs => { c with type := ovSkipK (ovCtorK · (ms.headD ovNone)) nps c.type } :: ovCtorsK nps ms.tail cs
  | _, [] => []

/-- The new type `t` of the translation, appended after `ts`, with the kernel's levels: its type from motive
`ts.size`, its constructors from the minor premises after those of `ts`' constructors. -/
def ovTypeK (ov : List Expr × List Expr) (nps : Nat) (ts : Array InductiveType) (t : InductiveType) : InductiveType :=
  { t with
    type := ovSkipK (ovK · (ov.1.getD ts.size ovNone)) nps t.type,
    ctors := ovCtorsK nps (ov.2.drop (ts.toList.map (·.ctors.length)).sum) t.ctors }

/-- The domains of the first `n` Pi binders. -/
def pisDomsK : Nat → Expr → List Expr
  | n + 1, .forallE _ t b _ => t :: pisDomsK n b
  | _, _ => []

/-- The kernel's motives and minor premises of the block `tys`, read off its first type's recursor in `recs` (by name,
as the pins read it): after the `nps` parameters, one motive per recursor of the block, then one minor premise per
rule. Empty where the recursor is missing; the pins refuse that block. -/
def recOvK (recs : List KRec) (tys : List InductiveType) (nps : Nat) : List Expr × List Expr :=
  match tys.head?.bind fun t => recs.find? (·.name == t.name.str "rec") with
  | none => ([], [])
  | some r =>
    let nmot := recs.length
    let ds := pisDomsK (nps + nmot + (recs.map (·.rules.length)).sum) r.type
    ((ds.drop nps).take nmot, ds.drop (nps + nmot))

/-- `elim_nested_inductive_fn`'s state: `m_new_types` (user types, then auxiliary ones), `m_nested_aux` (each
occurrence `J Ds` over the parameters and its auxiliary type) and `m_next_idx`; `ov` is the kernel's motives and minor
premises (`recOvK`), read when an auxiliary type is added. -/
structure ElimStK where
  types : Array InductiveType
  aux : Array (Expr × Name) := #[]
  nextIdx : Nat := 1
  ov : List Expr × List Expr := ([], [])

abbrev EMK := StateT ElimStK (Except String)

/-- `mk_unique_name` (Spec's `uniqueName`): `base_i` for the first `i ≥ nextIdx` that `contains` does not hold. -/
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
/-- `replace_if_nested` (inductive.cpp 1052-1119) at a node `e` under `d` binders below the parameter binders `Ps`. -/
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
      types := s.types.push (ovTypeK s.ov Ps.length s.types { name := auxJ, type := forallTelK Ps Jty, ctors }) }
  return result

variable (indK : Name → Option IndK) (contains : Name → Bool) (lvls : List Level) in
/-- `replace_all_nested` (inductive.cpp 1121-1124): `replace`'s order, lets included; a replaced node is not
entered. -/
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
/-- The main loop, `operator()` at inductive.cpp 1136-1166 (in the struct at inductive.cpp 973): every type's constructors, the
auxiliary types it appends included, each constructor's parameters re-read from its own binders. -/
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

/-- The kernel's translation of a declaration: its types (the user's, then the auxiliary ones in the order they
were added) with constructor types translated, lets kept, and `m_nested_aux`. -/
structure ElimK where
  types : List InductiveType
  aux : List (Expr × Name)

/-- `elim_nested_inductive_fn` on the declaration `lps nps tys`, containers read through `indK`, auxiliary names
fresh for `contains`, the levels of each auxiliary type from the kernel's motives and minor premises `ov` (`recOvK`;
`([], [])` reads none); the fuel is Spec's `elim`'s. -/
def elimK (indK : Name → Option IndK) (contains : Name → Bool) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (ov : List Expr × List Expr) (fuel : Nat := 100000) : Except String ElimK := do
  let (_, s) ← (elimLoopK indK contains (lps.map .param) nps fuel 0).run { types := tys.toArray, ov }
  return { types := s.types.toList, aux := s.aux.toList }

/-- `elimK` as the nested step reads it: containers from the log `E` (`indKOf`), names fresh for Spec's `env`, levels
from the kernel's recursors `recs` of the block. -/
def elimE (E : List KDecl) (env : VEnv) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Option ElimK :=
  (elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps)).toOption

/-! ### Certificates

The kernel types a nested occurrence's arguments once, after restoration, in `new_env` (inductive.cpp 1301-1312 at
v4.36.0), where a constructor's type may contain the very argument being checked (`T.a : Ph1 T D → T` with `D`
naming `T.a`). No derivation of Lean's declarative judgment types such a `D` there; Spec reads it through a certificate instead (`kernelDs`, `CertsOK`, Spec/Cert.lean): an acyclic
`D♭` with `D ≡ D♭` in `certEnv`. Spec_K proposes the certificate here. Nothing below is trusted: `NestedWF` decides
it, a wrong or missing proposal costs admission, never soundness, and whether every kernel-accepted cyclic argument
has a certificate this proposer finds is a conjecture. -/

/-- The block's constants a certificate may not name: the recursors `recNs`, and each user constructor that reaches
itself or a recursor through the keys of the auxiliary types its translated type names (`T.a` above). The kernel
types such a constant, in `new_env`, at a type holding the argument being checked. -/
def cyclicNamesK (tr : Translated) (b : SBlock) (nuser : Nat) (recNs : List Name) : List Name :=
  let ctors := (b.types.take nuser).flatMap (·.ctors)
  let names := ctors.map (·.name) ++ recNs
  let step (x : Name) : List Name := match ctors.find? (·.name == x) with
    | some c => names.filter fun y =>
        tr.aux.any fun a => mentions [a.name] c.type && (headArgs a.key).2.any (mentions [y])
    | none => []
  -- one step per constructor reaches every constructor reachable at all
  let reach (x : Name) : List Name :=
    (List.range ctors.length).foldl (fun S _ => (S ++ S.flatMap step).eraseDups) (step x)
  recNs ++ (ctors.filter fun c => let R := reach c.name; R.contains c.name || R.any recNs.contains).map (·.name)

/-- The first candidate with a result, in order: `some none` when every candidate has the answer "none found", and
`none` at the first candidate with no answer at this fuel, so that the pick is the same at every fuel that gives one
(`firstK_mono`). -/
def firstK {α : Type} : List (Option (Option α)) → Option (Option α)
  | [] => some none
  | none :: _ => none
  | some none :: cs => firstK cs
  | some (some c) :: _ => some (some c)

/-- Every subterm with the number of binders above it, in pre-order. -/
def subtermsK : Expr → Nat → List (Expr × Nat)
  | e@(.app f a), d => (e, d) :: (subtermsK f d ++ subtermsK a d)
  | e@(.lam _ t b _), d => (e, d) :: (subtermsK t d ++ subtermsK b (d + 1))
  | e@(.forallE _ t b _), d => (e, d) :: (subtermsK t d ++ subtermsK b (d + 1))
  | e@(.letE _ t v b _), d => (e, d) :: (subtermsK t d ++ subtermsK v d ++ subtermsK b (d + 1))
  | e@(.mdata _ x), d => (e, d) :: subtermsK x d
  | e@(.proj _ _ x), d => (e, d) :: subtermsK x d
  | e, d => [(e, d)]

/-- The arguments at position `i` of the applications headed by one of `heads` inside `e`, read outside `e`'s own
binders (one that mentions a variable bound inside `e` is skipped): the phantom arguments the kernel compares `e`
with (`Ph1.mk T X`, a motive's `Ph1 T X`). -/
def writtenArgsK (heads : List Name) (i : Nat) (e : Expr) : List Expr :=
  (subtermsK e 0).filterMap fun (s, d) => match spine s with
    | (.const h _, as) =>
      if heads.contains h then (as[i]?).bind fun X => if hasLocalE d X then none else some (lowerE d X) else none
    | _ => none

/-- The arguments `as` of a head of type `T` (under `Γ`), from position `i`, each replaced by `fx i d a`, with `d` the
domain of `T` instantiated with the replaced arguments before it: `some none` when `fx` finds none for some argument
or `T` is not a `Π` there. -/
def fixArgsK (w : List Expr → Expr → Option Expr) (fx : Nat → Expr → Expr → Option (Option Expr)) (Γ : List Expr) :
    Nat → Expr → List Expr → Option (Option (List Expr))
  | _, _, [] => some (some [])
  | i, T, a :: as => do
    let .forallE _ d c _ ← w Γ T | some none
    let some a' ← fx i d a | some none
    let some as' ← fixArgsK w fx Γ (i + 1) (instE c a') as | some none
    return some (a' :: as')

/-- The acyclic closed subterms of `e`, read outside `e`'s binders. -/
def acycSubsK (bad : Expr → Bool) (e : Expr) : List Expr :=
  (subtermsK e 0).filterMap fun (s, d) => if bad s || hasLocalE d s then none else some (lowerE d s)

/-- The first acyclic closed subterm of `e` whose type whnfs to `τ` (`eqK`); `some none` when there is none. -/
def typedK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool) (Γ : List Expr) (τ e : Expr) :
    Option (Option Expr) :=
  firstK ((acycSubsK bad e).map fun s => do
    let T ← w Γ (← inf Γ s)
    return if eqK T τ then some s else none)

/-- `fixHeadK` at an application or an atom: a head that is not cyclic, with its arguments fixed at the types its
type gives them (`fixArgsK`); a cyclic head: `some none`. -/
def fixAppK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool)
    (fx : List Expr → Option Expr → Expr → Option (Option Expr)) (Γ : List Expr) (e' : Expr) :
    Option (Option Expr) :=
  if !bad (spine e').1 then do
    let some as' ← fixArgsK w (fun _ d a => fx Γ (some d) a) Γ 0 (← inf Γ (spine e').1) (spine e').2 | some none
    return some (appsK (spine e').1 as')
  else some none

/-- `fixHeadK` at a type that is not a `Π`: under a binder, or at the head (`fixAppK`). A separate function so that
each match has one discriminant (`fixHeadK_agree`, Reach/CertAgree.lean, splits it by cases). -/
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

/-- The body of `e'` read under one more binder: a `λ`'s body, else `e'` eta-expanded. -/
def etaBodyK : Expr → Expr
  | .lam _ _ b _ => b
  | e' => .app (liftE 1 e') (.bvar 0)

/-- `fixK` at a cyclic whnf `e'` that is not a proof, read at its head, with `fx` the recursive call: at a `Π` type,
under `λ` (eta-expanded when `e'` is not a `λ`); a binder, under it; a head that is not cyclic, with its arguments
fixed at the types the head's type gives them (`fixArgsK`); anything else: `some none`. -/
def fixHeadK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool)
    (fx : List Expr → Option Expr → Expr → Option (Option Expr)) (Γ : List Expr) (τ? : Option Expr) (e' : Expr) :
    Option (Option Expr) :=
  match τ? with
  | some (.forallE x dom cod bi) => do
    return (← fx (dom :: Γ) (some cod) (etaBodyK e')).map (.lam x dom · bi)
  | _ => fixInK w inf bad fx Γ e'

/-- `τ?`'s whnf, when there is a `τ`. -/
def whnfOptK (w : List Expr → Expr → Option Expr) (Γ : List Expr) : Option Expr → Option (Option Expr)
  | some τ => (w Γ τ).map some
  | none => some none

/-- A certificate for a proof `e` of `τ` (`τ`'s sort is `Prop` at every level): an acyclic subterm of `e` of type
`τ` (`typedK`; proof irrelevance). `some none` for no `τ` or a `τ` that is not a proposition. -/
def proofCertK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool) (Γ : List Expr) (e : Expr) :
    Option Expr → Option (Option Expr)
  | some τ => do
    let .sort l ← w Γ (← inf Γ τ) | some none
    if levelAlwaysZero l then typedK w inf bad Γ τ e else some none
  | none => some none

/-- One step of `fixK` on a cyclic `e`, with `fx` the recursive call: a proof (`τ`'s sort is `Prop` at every level) is
an acyclic subterm of `e` of type `τ` (`typedK`; proof irrelevance); otherwise `e`'s whnf if acyclic, else
`fixHeadK`; when that finds nothing, an acyclic subterm of `e` of type `τ` again: for a value of a unit-like type the
kernel's unit eta identifies the two; for any other type the guess may be wrong, and
`NestedWF`'s `CertsOK` refuses it. -/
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

/-- `e` (under `Γ`, at type `τ` when it is known) with its cyclic parts (`bad`) replaced by acyclic terms the kernel
identifies with them (`fixStepK`); `some none` when this function finds none, `none` when a type or whnf it reads has
no result at fuel `n`. Every term it returns is built from `e`'s subterms and from `w`'s and `inf`'s results, so it
names no constant they do not. -/
def fixK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool) :
    Nat → List Expr → Option Expr → Expr → Option (Option Expr)
  | 0, _, _, _ => none
  | n + 1, Γ, τ?, e => if !bad e then some (some e) else fixStepK w inf bad (fixK w inf bad n) Γ τ? e

/-- A certificate for the argument `D` at position `i` of a key headed by a constant whose own name and constructors'
are `heads`, at type `τ`: the first of `D` and the arguments written at position `i` inside `D` (`writtenArgsK`: the
kernel compares `D` with them, and for a `D` headed by a recursor of the new block, whose iota this proposer does not
read, one of them is the answer) that `fixK` fixes. -/
def certArgK (w inf : List Expr → Expr → Option Expr) (bad : Expr → Bool)
    (heads : List Name) (n : Nat) (Γ : List Expr) (i : Nat) (τ D : Expr) : Option (Option Expr) :=
  firstK ((D :: writtenArgsK heads i D).map (fixK w inf bad n Γ (some τ)))

/-- `typeOf` with the declaration's constructors typed from `tys`, at the block's universe parameters `lps`. -/
def ctorTypeOfK (tys : List InductiveType) (lps : List Name) (typeOf : Name → Option (List Name × Expr)) :
    Name → Option (List Name × Expr) := fun c =>
  match (tys.flatMap (·.ctors)).find? (·.name == c) with
  | some ct => some (lps, ct.type)
  | none => typeOf c

/-- The certificate proposer for one auxiliary type, from its kernel key `J Ks` under the parameters `Γ`: when an
argument names a constant of `cyclicNamesK`, the arguments with each replaced by its certificate (`certArgK`, at the
domain of `J`'s type), translated as the key is (`trF`); `some none` for a key with no such argument, or when some
argument has no certificate. `typeOf` (with the block's types) and the whnf read the earlier blocks; the block's own
constructors are typed from the declaration `tys` and never reduced; its recursors are never typed (a cyclic part is
read through its type `τ`, never by inference). The kernel's recursors `KRec` are not read
(`nestedE_recs_congr`). -/
def certK (look : Name → Option (List Name × Expr)) (kv : RecView) (typeOf : Name → Option (List Name × Expr))
    (rec : List RBlock) (lps : List Name) (n : Nat) (Γ : List Expr) (tys : List InductiveType)
    (tr : Translated) (b : SBlock) (nuser : Nat) (k : Expr) : Option (Option (List VExpr)) :=
  let bad := mentionsE (cyclicNamesK tr b nuser
    ((List.range b.ntypes).map b.recName ++ (auxRecTable b nuser).map (·.2)))
  let (J, Ks) := spine k
  if !Ks.any bad then some none else
  match J with
  | .const Jn _ => do
    let w := whnfK look kv (ctorTypeOfK tys lps typeOf) (siteInfo kv.core rec) n
    let inf := inferK look kv (ctorTypeOfK tys lps typeOf) (siteInfo kv.core rec) n
    let heads := Jn :: ((indOf rec Jn).map (·.ctors.map (·.1))).getD []
    let some Ds ← fixArgsK w (fun i d D => certArgK w inf bad heads n Γ i d D) Γ 0 (← inf Γ J) Ks
      | some none
    let key ← trF look kv typeOf rec lps n Γ (appsK J Ds)
    return some (headArgs key).2
  | _ => some none

/-- The families of our translation: one per record, levels and arguments heading an auxiliary key,
read off our key (`headArgs`); which of our auxiliary types stands for which slot is not decided here or anywhere:
`FamsOK` relates them by key (`KeyRel`). A family whose key-related auxiliary types another family's include is dropped
(of two including each other, the later); the rest are ordered so each passes `famAtB` after the ones before it and every user constructor its arguments name
is ready (`ctorReadyB`): `ArgTyped` types such an argument in the restored environment of the constructors the
earlier families make ready, so `X5`'s `Ph1 T (T.a [])` waits for `List T`'s family.
A family one of whose auxiliary types `g` has a certificate `certs g` (`certK`) is certified: its arguments are
the certificate, `kernelDs` the kernel's, and `certSlots` every slot its auxiliary types are key-related to at the
kernel's arguments (`CertSlot`); readiness is then judged on `certTr`, as `FamsOK` reads it.
`NestedWF` checks the result: a wrong list costs admission, never soundness. -/
def familiesForK (rec : List RBlock) (tr : Translated) (b : SBlock) (nuser : Nat)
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
    | some r => famAtB trC b nuser (coveredB trC rec done) F r &&
      userCtors.all fun c => !F.Ds.any (mentions [c.name]) || ctorReadyB trC (coveredB trC rec done) c
    | none => false
  let rec order : Nat → List Fam → List Fam → List Fam
    | 0, done, rest => done ++ rest
    | n + 1, done, rest => match rest.findIdx? (passes done) with
      | some i => order n (done ++ [rest[i]!]) (rest.eraseIdx i)
      | none => done ++ rest
  order fams.length [] fams

/-- The translation the nested step hands to `Admits.nested`: the user declaration's types, name and type as
`udOfK` gives them (so `TrExtends` holds by construction, `trOfK_trExtends`), with the constructors the certified
block `b` reads off the kernel's translation, then `b`'s auxiliary types, and the occurrences `aux`. -/
def trOfK (ud : UDecl) (b : SBlock) (aux : List Aux) : Translated :=
  let ctorsOf (t : SType) : List (Name × VExpr) := t.ctors.map fun c => (c.name, c.type)
  { types := (ud.types.zip b.types).map (fun (u, t) => { u with ctors := ctorsOf t }) ++
      (b.types.drop ud.types.length).map fun t => { name := t.name, type := t.type, ctors := ctorsOf t },
    aux }

/-- The nested record of a kernel declaration over the admitted prefix, or `none`: the user declaration (`udOfK`),
the translation (`elimK` on the kernel's terms, `trOfK`), the certified translated block (`buildK` on the kernel's
translation, lets kept, as the kernel's `add_inductive` reads it) and the families. Each occurrence's container is
the user type of a record of `rec`: Spec reads the container's recursor and families from its record
(`iotaOfNested`, `FamsOK`), while `elimE` reads the container from the log, where the core inductives `Eq` and `Iff`
have an entry and no record. A block nested through one fails `NestedWF`'s families anyway, so the guard keeps
`AdmitsK`'s admitted set. -/
def nestedE (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock)
    (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) :
    Option (UDecl × Translated × SBlock × List Fam) := do
  let kv := recViewG core E rec
  let typeOf := typeOfEnvV kv.small env
  let ud ← udOfK n (defValOf E) kv typeOf rec lps nps tys
  let et ← elimE E env lps nps tys recs
  let b ← buildK n (defValOf E) kv typeOf rec lps nps et.types
  guard (ud.types.length ≤ b.types.length)
  let (Ps, _) ← tys.head?.bind fun t => paramsK nps t.type
  let typeOf' : Name → Option (List Name × Expr) := fun c =>
    match et.types.find? (·.name == c) with
    | some t => some (lps, t.type)
    | none => typeOf c
  let aux ← et.aux.mapM fun (k, a) => do
    return ({ key := ← trF (defValOf E) kv typeOf' rec lps n (Ps.map (·.2.1)).reverse k, name := a } : Aux)
  guard (aux.all fun a => match (headArgs a.key).1 with
    | .const C _ => (RBlock.find rec C).isSome
    | _ => false)
  let tr := trOfK ud b aux
  let certs ← et.aux.mapM fun (k, _) =>
    certK (defValOf E) kv typeOf' rec lps n (Ps.map (·.2.1)).reverse tys tr b ud.types.length k
  return (ud, tr, b, familiesForK rec tr b ud.types.length fun g => (certs[g]?).bind id)

/-- The parameter count of an inductive type declared in `ds` (the kernel's `m_env.find` with `constant_info::is_inductive()`, read for
`get_nparams`). -/
def indParamsOf (ds : List Declaration) (c : Name) : Option Nat :=
  ds.foldl (fun acc d => match d with
    | .inductDecl _ nps tys _ => if tys.any (·.name == c) then some nps else acc
    | _ => acc) none

/-- The kernel's `is_nested_inductive_app` (inductive.cpp 1011-1044), less its throw: `e` is `I As` with `I` an inductive
type already declared (`np` gives its parameter count), at least that many arguments, and a parametric argument
naming one of `ns`. -/
def nestedAppK (np : Name → Option Nat) (ns : List Name) (e : Expr) : Bool :=
  match spine e with
  | (.const c _, as) => match np c with
    | some np => decide (np ≤ as.length) && (as.take np).any (mentionsE ns)
    | none => false
  | _ => false

/-- Does any subterm of `e` pass `nestedAppK`? The kernel's `replace_all_nested` (inductive.cpp 1122-1125) visits every
subterm, binder types, let types and values included, and instantiates nothing. -/
def hasNestedK (np : Name → Option Nat) (ns : List Name) : Expr → Bool
  | e@(.app f a) => nestedAppK np ns e || hasNestedK np ns f || hasNestedK np ns a
  | .lam _ t b _ => hasNestedK np ns t || hasNestedK np ns b
  | .forallE _ t b _ => hasNestedK np ns t || hasNestedK np ns b
  | .letE _ t v b _ => hasNestedK np ns t || hasNestedK np ns v || hasNestedK np ns b
  | .mdata _ e => hasNestedK np ns e
  | .proj _ _ e => hasNestedK np ns e
  | _ => false

/-- The kernel's route test (inductive.cpp 1237-1242): the kernel runs `elim_nested_inductive_fn` on every inductive
declaration and takes the plain path only when it replaces no nested occurrence (`nnested = 0`). The test is the kernel's,
on the kernel's terms: no constructor type, below its `nps` parameters (stripped without whnf, as the kernel's `get_params`
(inductive.cpp 1126-1134) does), has a subterm `I As` with `I` an inductive type already declared and a parametric
argument naming a type of the block. It reads no fuel, no translation and no whnf: a nested occurrence that a redex
hides from `buildK` is still nested here, and one that only a let's substitution makes is not (the kernel sees a bound
variable there). `false` when a constructor has fewer than `nps` Pis (the kernel throws). -/
def notNestedP (np : Name → Option Nat) (nps : Nat) (tys : List InductiveType) : Bool :=
  tys.all fun t => t.ctors.all fun c => match dropPis nps c.type with
    | some e => !hasNestedK np (tys.map (·.name)) e
    | none => false

/-- `notNestedP` over the inductive types the kernel log `E` declares. -/
def notNested (E : List KDecl) (nps : Nat) (tys : List InductiveType) : Bool :=
  notNestedP (indParamsOf (E.map KDecl.decl)) nps tys

/-- NestedPin: the kernel's recursors of a nested declaration (the users' `T.rec` and the auxiliaries' `T.rec_1`,
..., inductive.cpp `restore_nested`) are Spec's restored ones (`nestedRecs`): every kernel recursor is pinned to Spec's
of its name (level count, type and every stored rule: constructor, field count, right-hand side), every Spec recursor
has a kernel recursor of its name, and the counts agree. As in `recPinG` the kernel's list is read by name, never by
position (the export's order is its own; `nestedPinB_perm`). The kernel's side is translated by `trClosed` over the
view with the block added, both sides through `annNorm` (as `recPinG`). A check only: `recs` never enters the
environment. There is no zero arm: a nested block whose kernel recursors eliminate into `Prop` only while Spec's
record is large is refused here. `tk` translates a kernel term at the recursor's level names. -/
def nestedPinB (tk : List Name → Expr → Option VExpr) (recs : List KRec) (tr : Translated) (b : SBlock)
    (nuser : Nat) : Bool :=
  let outs := nestedRecs tr b nuser
  recs.length == outs.length && outs.all (fun o => recs.any (·.name == o.name)) &&
  recs.all fun r =>
    match (List.range outs.length).find? (fun d => (outs[d]?.map (·.name)) == some r.name) with
    | none => false
    | some d =>
      match outs[d]? with
      | none => false
      | some o =>
        let cs := (b.types[d]!).ctors
        r.name == o.name && r.lps.length == b.recUvars &&
          pinEq ((tk r.lps r.type).map annNorm) (annNorm o.type) &&
          r.rules.length == o.rules.length && r.rules.length == cs.length &&
          (List.range cs.length).all fun q => match r.rules[q]?, o.rules[q]? with
            | some (cn, nf, rhs), some (cn', rhs') =>
              cn == cn' && nf == (cs[q]!).fields.length && pinEq ((tk r.lps rhs).map annNorm) (annNorm rhs')
            | _, _ => false

/-- `nestedPinB` as the nested step reads it: the kernel's side over the view of `E` and `rec` with the block added
(its own recursors padded when small, as `plainPin`). -/
def nestedPin (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) (tr : Translated) (b : SBlock) (nuser : Nat) : Bool :=
  let rb : RBlock := { b, nuser, tr }
  nestedPinB (trClosed n E (recViewG core (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) (rec ++ [rb])) env rec) recs
    tr b nuser

/-! ## The log's reads

The kernel checks entry `i` of the log against the environment entries `0..i-1` built from empty; Spec_K's environment starts
at `base`. These `Bool`s read the stated declaration and the log `E` where the kernel reads them. No proof reads them
(`AdmitsK.toAdmits` drops them); they only refuse. -/

/-- The kernel's `check_uniform_ind_occs` (inductive.cpp 122-152, called at 1236) at one subterm `e` under `off` binders:
every occurrence of a name in `ns` is applied to the levels `lvls` and the parameter variables
`#(off-1) … #(off-np)`. The kernel's `for_each` counts every binder (`lam`, `forallE`, a let's body), so a member under a
`fun` in a constructor's parameter domain, applied to that `fun`'s variable, passes by offset. An over-applied
occurrence descends (its `np`-argument prefix is checked as a subterm, its further arguments walked); an occurrence
with fewer than `np` arguments, or at an offset below `np`, is refused; levels are compared as lists, structurally (`levelsEqK`);
`mdata`, `proj`, and a let's type and value are walked. -/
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

/-- The kernel's `check_uniform_ind_occs` on the stated declaration, every constructor type from offset 0 (only
constructor types, never a type former's type). The same check on the same input, so it is exact by construction;
Spec's image cannot carry it, since it drops dead lets and constructor parameter domains. -/
def uniformK (lps : List Name) (nps : Nat) (tys : List InductiveType) : Bool :=
  tys.all fun t => t.ctors.all fun c => uniformOccK (tys.map (·.name)) (lps.map .param) nps c.type 0

/-- The names entry `k` adds to the kernel's environment: its stated constants, its kernel recursors (`k.recs`, pinned to
Spec's by `recPinB`, `nestedPinB` and `coreRecPinB`), the quotient's four for `.quotDecl`. -/
def declNamesK (k : KDecl) : List Name :=
  match k.decl with
  | .axiomDecl v => [v.name]
  | .defnDecl v => [v.name]
  | .thmDecl v => [v.name]
  | .opaqueDecl v => [v.name]
  | .quotDecl => quotNamesK
  | .inductDecl _ _ tys _ => tys.flatMap (fun t => t.name :: t.ctors.map (·.name)) ++ k.recs.map (·.name)
  | .mutualDefnDecl vs => vs.map (·.name)

/-- Some entry of the log `E` adds `c` to the kernel's environment. -/
def declaredK (E : List KDecl) (c : Name) : Bool := E.any fun k => (declNamesK k).contains c

/-! The log-reading Bools below take the set of declared names as a predicate `ok` (the `…P` forms) so that
this text can be evaluated with a hash set; Spec_K's premises are the forms at `declaredK E`. -/

/-- Every constant of `e` is declared by `E` or is in `own`, and the structure of every `.proj` is
declared by `E`, never by `own`: the kernel's `infer_proj` reads the structure's constructor (type_checker.cpp 259, 266),
which no stage of the structure's own entry has. Structural on `Expr`, a let's
type, value and body included. -/
def scopeKP (ok : Name → Bool) (own : List Name) : Expr → Bool
  | .const c _ => ok c || own.contains c
  | .app f a => scopeKP ok own f && scopeKP ok own a
  | .lam _ t b _ => scopeKP ok own t && scopeKP ok own b
  | .forallE _ t b _ => scopeKP ok own t && scopeKP ok own b
  | .letE _ t v b _ => scopeKP ok own t && scopeKP ok own v && scopeKP ok own b
  | .mdata _ e => scopeKP ok own e
  | .proj S _ e => ok S && scopeKP ok own e
  | _ => true

/-- `scopeKP` against the log `E`. -/
def scopeK (E : List KDecl) (own : List Name) : Expr → Bool := scopeKP (declaredK E) own

/-- The kernel's stages. An axiom's type, and a definition's, theorem's or opaque's type and value, read with
nothing own (environment.cpp, before the name is added); each type former's type with nothing own
(`check_inductive_types`, inductive.cpp 242-293, which runs before `declare_inductive_types`); each constructor type with the
block's type names own (`check_constructors`, 444-485). -/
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

/-- `stagesKP` against the log `E`. -/
def stagesK (E : List KDecl) : Declaration → Bool := stagesKP (declaredK E)

/-- The stages for a nested block: the kernel's stages read its auxiliary translation (`elimE`'s types), each type
former's type with nothing own and each constructor type with the translated block's type names own
(`check_inductive_types`, `check_constructors`, inductive.cpp 242-293 and 444-485, on `elim_nested_inductive`'s
result, 1240-1290). A replaced occurrence's arguments are not in that translation: the kernel types them after
restoration, where the block's constructors and recursors are declared (1302-1312), and `UDeclImage` reads them
there. So `T.b : Ph1 T (T.a []) → T` passes here and `T.b : (x : T) → x = T.a [] → T` does not, as in the
kernel. -/
def stagesNestedKP (ok : Name → Bool) (et : ElimK) : Bool :=
  et.types.all (fun t => scopeKP ok [] t.type) &&
    et.types.all fun t => t.ctors.all fun c => scopeKP ok (et.types.map (·.name)) c.type

/-- `stagesNestedKP` against the log `E`, on `elimE`'s translation. -/
def stagesNestedK (E : List KDecl) (env : VEnv) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Bool :=
  match elimE E env lps nps tys recs with
  | some et => stagesNestedKP (declaredK E) et
  | none => false

/-- The kernel's `check_name` on every name the entry adds, against the log. -/
def freshKP (ok : Name → Bool) (k : KDecl) : Bool := (declNamesK k).all fun c => !ok c

/-- `freshKP` against the log `E`. -/
def freshK (E : List KDecl) (k : KDecl) : Bool := freshKP (declaredK E) k

/-- The kernel's `check_eq_type` (quot.cpp 19-45) on the declaration that declared `Eq`: an inductive with one
level name and one constructor, whose type is `{α : Sort u} → α → α → Prop` and whose constructor's type is
`{α : Sort u} → (a : α) → @Eq α a a`, compared raw (`eqK`, the kernel's `is_equal`, which `check_eq_type` uses).
It reads no parameter count. -/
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

/-- `eqShapeOf` on the entry of `E` that declares `Eq` (`freshK` admits at most one). -/
def eqShapeK (E : List KDecl) : Bool := eqShapeOf ((E.find? fun k => (declNamesK k).contains `Eq).map KDecl.decl)

/-- The kernel's `add_quot` (quot.cpp 47-56): the quotient is initialized already (a repeated `.quotDecl` is a
no-op), or `Eq` has the kernel's shape and the four names are fresh. -/
def quotK (E : List KDecl) : Bool :=
  quotInK E || (eqShapeK E && quotNamesK.all fun c => !declaredK E c)

/-- What the core step reads of the log and the stated declaration where the kernel reads it. `.quotDecl`:
`quotK`. An inductive: fresh, its stages, the kernel's route test (a core inductive nested through `Eq` is refused)
and `uniformK`. An axiom: fresh and its stage. -/
def coreLogK (E : List KDecl) (k : KDecl) : Bool :=
  match k.decl with
  | .quotDecl => quotK E
  | .inductDecl lps nps tys _ =>
    freshK E k && stagesK E k.decl && notNested E nps tys && uniformK lps nps tys
  | .axiomDecl _ => freshK E k && stagesK E k.decl
  | _ => false

/-! ### String literals inside the consuming steps

Every `AdmitsK` step consumes one kernel declaration, which keeps `specK_env_unique` true, so a string literal's
introduction and its equation are not steps of their own: they are functions of the log inside the step that reads
the declaration. Before the step computes its image, each literal of the declaration's terms that is not yet a
constant is introduced (`LitsIntro`: `Admits.opaque` at `litVal s`, its `DefWF` premise a Prop). After it, each
literal of the log that has just become ready, the literal and every constant of `strC s` declared, is equated
(`LitsEq`: `Admits.litEq`, its premise a Prop); the declaration's own new literals that are ready already are equated
before the check (`LitsPre`). Which literals are introduced and equated is a function of the log (`declLits`,
`litsNew`), read from the declarations and never from the kernel's recursors (whose terms the kernel builds
from the declaration's, so they hold no other literal); `LitsIntro.functional` and `LitsEq.functional` make the
environment one as well. -/

/-- The string literals of a kernel term, in order, with repeats. -/
def exprLits : Expr → List String
  | .lit (.strVal s) => [s]
  | .app f a => exprLits f ++ exprLits a
  | .lam _ t b _ => exprLits t ++ exprLits b
  | .forallE _ t b _ => exprLits t ++ exprLits b
  | .letE _ t v b _ => exprLits t ++ exprLits v ++ exprLits b
  | .mdata _ e => exprLits e
  | .proj _ _ e => exprLits e
  | _ => []

/-- The terms of a kernel declaration. -/
def declTerms : Declaration → List Expr
  | .axiomDecl v => [v.type]
  | .defnDecl v => [v.type, v.value]
  | .thmDecl v => [v.type, v.value]
  | .opaqueDecl v => [v.type, v.value]
  | .mutualDefnDecl vs => vs.flatMap fun v => [v.type, v.value]
  | .inductDecl _ _ tys _ => declTypes tys
  | .quotDecl => []

/-- A declaration's string literals, each once, in order of first occurrence. -/
def declLits (d : Declaration) : List String := ((declTerms d).flatMap exprLits).eraseDups

/-- The constants of a Spec term, with repeats. -/
def vconstNames : VExpr → List Name
  | .const c _ => [c]
  | .app f a => vconstNames f ++ vconstNames a
  | .lam t b => vconstNames t ++ vconstNames b
  | .forallE t b => vconstNames t ++ vconstNames b
  | _ => []

/-- The literal is a constant of `env` and so is every constant of its expansion `strC s`: what `Admits.litEq`'s
premise needs declared. -/
def litReady (env : VEnv) (s : String) : Bool :=
  (env.constants (litName s)).isSome && (vconstNames (strC s)).all fun c => (env.constants c).isSome

/-- The same for the root `_litq` and its expansion `strCQ s` (`Admits.litEqQ`). -/
def litReadyQ (env : VEnv) (s : String) : Bool :=
  (env.constants (litNameQ s)).isSome && (vconstNames (strCQ s)).all fun c => (env.constants c).isSome

/-- Ready under either equated root. -/
def litReadyG (env : VEnv) (s : String) : Bool := litReady env s || litReadyQ env s

/-! #### The literal's three roots

A literal is introduced under `_lit` where the template types, else under `_litq`
where the template with its proof positions replaced by slot constants types, else under `_litv`, opaque at no
template, where `String` has a closed inhabitant. The kernel reads only `String` to type a literal, so a log
whose `Eq.refl`, `Fin.mk` proofs or `String` closure are not Prelude's still has its literals accepted. A slot is an
opaque constant at its type, the next binder domain of the log's own `Fin.mk`, `Char.mk` or `String.ofByteArray`,
a proposition with a proof; `_litp.bnd` is a definition at the bound the log's `BitVec.ofFin` states. -/

/-- The `i`-th binder domain of a Pi type at the earlier arguments `args`. -/
def domAt : VExpr → List VExpr → Option VExpr
  | .forallE A _, [] => some A
  | .forallE _ B, a :: as => domAt (B.inst a) as
  | _, _ => none

/-- The domain of the constructor `c`'s next binder after `args`, read from the log's own constant (so a log's own
`Fin.mk`, `Char.mk` or `String.ofByteArray` fixes the slot's type, whatever proposition it states). -/
def ctorDom (env : VEnv) (c : Name) (args : List VExpr) : Option VExpr :=
  match env.constants c with
  | some ⟨0, t⟩ => domAt t args
  | _ => none

/-- A slot's type: the binder its constant fills in `templQ`. -/
def slotTy (env : VEnv) : Slot → Option VExpr
  | .fin n => ctorDom env ``Fin.mk [slotPf.bnd, natB n]
  | .chr n => ctorDom env ``Char.mk [templValWith slotPf n]
  | .utf s => ctorDom env ``String.ofByteArray [utf8Of (templCharsWith slotPf s)]

/-- The slots of `s` in introduction order: each type names only the slots before it. -/
def slotsOf (s : String) : List Slot :=
  s.toList.flatMap (fun c => [.fin c.toNat, .chr c.toNat]) ++ [.utf s]

/-- The bound as the log's `BitVec.ofFin` states it at width 32: the argument of its domain `Fin (2 ^ 32)`. -/
def bndOf (env : VEnv) : Option VExpr :=
  match ctorDom env ``BitVec.ofFin [natB 32] with
  | some (.app _ X) => some X
  | _ => none

def bndVal (X : VExpr) : VDefVal := { name := bndName, uvars := 0, type := natTy, value := X }

/-- The bound is introduced once, as an `Admits.def` at the log's own bound, so it unfolds to it. -/
inductive BndIntro : VEnv → VEnv → Prop where
  | old {env : VEnv} : (env.constants bndName).isSome = true → BndIntro env env
  | new {env env₁ : VEnv} {X : VExpr} : env.constants bndName = none → bndOf env = some X →
      DefWF env (bndVal X) → env.addConst bndName (bndVal X).toVConstant = some env₁ →
      BndIntro env (env₁.addDefEq (bndVal X).toDefEq)

/-- Each slot not yet a constant is introduced at its type, a proposition with a proof in `env`; the proof is not
recorded (`VEnv` holds an opaque constant's type only), so the environment does not depend on which proof. -/
inductive SlotsIntro : VEnv → List Slot → VEnv → Prop where
  | nil {env : VEnv} : SlotsIntro env [] env
  | old {env env' : VEnv} {k : Slot} {ks : List Slot} : (env.constants k.name).isSome = true →
      SlotsIntro env ks env' → SlotsIntro env (k :: ks) env'
  | new {env env₁ env' : VEnv} {k : Slot} {ks : List Slot} {T : VExpr} : env.constants k.name = none →
      slotTy env k = some T → env.HasType 0 [] T (.sort .zero) → (∃ p, env.HasType 0 [] p T) →
      env.addConst k.name ⟨0, T⟩ = some env₁ → SlotsIntro env₁ ks env' → SlotsIntro env (k :: ks) env'

/-- No root of `s` is a constant. -/
def LitAbsent (env : VEnv) (s : String) : Prop :=
  env.constants (litName s) = none ∧ env.constants (litNameQ s) = none ∧ env.constants (litNameV s) = none

/-- `_litq` can introduce `s`: the bound and the slots can be introduced and the slotted template types. -/
def QOk (env : VEnv) (s : String) : Prop :=
  ∃ envB envS, BndIntro env envB ∧ SlotsIntro envB (slotsOf s) envS ∧ DefWF envS (litValQ s)

/-- The literals of the log up to `d` that are ready in `envB` and were not in `envA`. A step equates them twice:
after the introductions and before its check (`LitsPre`: the declaration's new literals, so that the check itself
sees a literal's expansion, as the kernel's does), and after it adds its constants (those it made ready). A literal of `E`
ready before the step was equated by the step that made it ready. -/
def litsNew (E : List KDecl) (d : Declaration) (envA envB : VEnv) : List String :=
  ((E.map KDecl.decl).flatMap declLits ++ declLits d).eraseDups.filter fun s => litReadyG envB s && !litReadyG envA s

/-- Each literal of the list with no root yet is introduced under the first root whose premises hold: `_lit` at its
template (`new`, `Admits.opaque` at `litVal s`), else `_litq` after the bound and its slots (`newQ`, `Admits.opaque`
at `litValQ s`), else `_litv` at a closed `String` (`newV`, `Admits.opaque` at that value). The negated premises make
the arms exclusive (`LitsIntro.functional`); a literal under any root is left alone (`old`). -/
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

/-- Each literal of the list is equated with its expansion: under `_lit` by `Admits.litEq` (`cons`), under `_litq` by
`Admits.litEqQ` (`consQ`, where `_lit s` is absent, so the arms are exclusive). -/
inductive LitsEq : VEnv → List String → VEnv → Prop where
  | nil {env : VEnv} : LitsEq env [] env
  | cons {env env' : VEnv} {s : String} {ss : List String} : env.constants (litName s) = some ⟨0, strTy⟩ →
      env.IsDefEq 0 [] (strC s) (templ s) strTy → LitsEq (env.addDefEq (litRule s)) ss env' →
      LitsEq env (s :: ss) env'
  | consQ {env env' : VEnv} {s : String} {ss : List String} : env.constants (litName s) = none →
      env.constants (litNameQ s) = some ⟨0, strTy⟩ →
      env.IsDefEq 0 [] (strCQ s) (templQ s) strTy → LitsEq (env.addDefEq (litRuleQ s)) ss env' →
      LitsEq env (s :: ss) env'

/-- Before a step's check: its declaration's literals introduced, then those now ready equated. -/
def LitsPre (E : List KDecl) (d : Declaration) (envP env : VEnv) : Prop :=
  ∃ envI, LitsIntro envP (declLits d) envI ∧ LitsEq envI (litsNew E d envP envI) env

/-! ### The `_lit`-only literal relations

Where every literal's `_lit` template types and no constant has a new root (`NoNewRoots`), the three-root relations
equal these (`LitsPre.iff_P` in Sound.lean). -/

/-- No literal constant under `_litq` or `_litv`. -/
def NoNewRoots (env : VEnv) : Prop :=
  ∀ s, env.constants (litNameQ s) = none ∧ env.constants (litNameV s) = none

/-- The introduction of `_lit` alone. -/
inductive LitsIntroP : VEnv → List String → VEnv → Prop where
  | nil {env : VEnv} : LitsIntroP env [] env
  | old {env env' : VEnv} {s : String} {ss : List String} : (env.constants (litName s)).isSome = true →
      LitsIntroP env ss env' → LitsIntroP env (s :: ss) env'
  | new {env env₁ env' : VEnv} {s : String} {ss : List String} : env.constants (litName s) = none →
      DefWF env (litVal s) → env.addConst (litVal s).name (litVal s).toVConstant = some env₁ →
      LitsIntroP env₁ ss env' → LitsIntroP env (s :: ss) env'

/-- The equation: `Admits.litEq` alone. -/
inductive LitsEqP : VEnv → List String → VEnv → Prop where
  | nil {env : VEnv} : LitsEqP env [] env
  | cons {env env' : VEnv} {s : String} {ss : List String} : env.constants (litName s) = some ⟨0, strTy⟩ →
      env.IsDefEq 0 [] (strC s) (templ s) strTy → LitsEqP (env.addDefEq (litRule s)) ss env' →
      LitsEqP env (s :: ss) env'

/-- `litsNew` with readiness under `_lit` alone. -/
def litsNewP (E : List KDecl) (d : Declaration) (envA envB : VEnv) : List String :=
  ((E.map KDecl.decl).flatMap declLits ++ declLits d).eraseDups.filter fun s => litReady envB s && !litReady envA s

def LitsPreP (E : List KDecl) (d : Declaration) (envP env : VEnv) : Prop :=
  ∃ envI, LitsIntroP envP (declLits d) envI ∧ LitsEqP envI (litsNewP E d envP envI) env

/-! ## Spec_K -/

/-- The block's level is the image of the sort ending its first kernel type's telescope, unfolded through the
definitions of `E` (pinned, not certified: `WF` checks the level only through `DefEqTy`, so two records could
otherwise differ in it as far as any proof without injectivity of defeq can tell). Only the nested
step uses it. The sort is read as `buildE` reads a plain block's: `teleK` over `whnfK` at fuel `n`, with `E`'s
definitions, the records `rec` before the block under the gate `core` and Spec's `env` for constant types, so
the telescope is walked with `whnfK`'s steps (delta, beta, zeta, projection of a constructor, iota, the quotient
rule) before each binder and at its end, as the kernel's `check_inductive_types` whnfs the type before each binder
and before `ensure_sort` (inductive.cpp 253-276). The pin is looser than the kernel where `whnfK` is: it takes
K with no index check, so `(h : @Eq Nat 0 1) → @Eq.rec Nat 0 (fun _ _ => Type 1) Type 1 h` gets level
1 where the kernel's `ensure_sort` throws `type expected`; there the nested step's
refusal is `NestedWF`'s typing premise, argued, as the plain step's is `WF`'s. That the pin's level is the
kernel's where the kernel accepts is argued, not proved here. -/
def LevelPin (core : Name → Bool) (n : Nat) (E : List KDecl) (env : VEnv) (rec : List RBlock) (lps : List Name)
    (tys : List InductiveType) (level : VLevel) : Prop :=
  ∃ t ∈ tys.head?, ∃ Γ l, teleK (whnfK (defValOf E) (recViewG core E rec) (typeOfEnvV (recViewG core E rec).small env)
    (siteInfo core rec) n) n [] t.type = some (Γ, l) ∧ VLevel.ofLevel lps l = some level

/-- Spec_K: `env` admits the kernel declarations `E` in order; `rec` records the blocks. Constant types for `buildK`
come solely from Spec's own `env` (`typeOfEnvV env`). Kernel recursor outputs (`k.recs`) enter the `Bool` checks
`recPinB`, `coreRecPinB` and `nestedPin`, and one source: a nested block's recursors supply its auxiliary types'
universe levels (`recOvK`, overlaid in `elimK`), so a nested step's record and environment depend on
the log entry's recursors, only through `recOvK` (`nestedE_recs_congr`); Spec checks those levels up to equivalence
(`KeyRel` through `Covered` and `FamAt`, `FieldCorr`, `CtorCorr`). A step that computes takes
one fuel `n` for all its bounded functions, existentially (`buildE_mono`, `nestedE_mono`: the record does not depend
on which `n`). -/
inductive AdmitsK (base : VEnv) : List KDecl → VEnv → List RBlock → Prop where
  | base : AdmitsK base [] base []
  /-- A core entry: its stated constants match `base` (`CoreMatches`), and `coreRecPinB` checks its kernel recursor
  against `base` and `Core`'s iota rule (or requires `k.recs = []` for `.quotDecl`/`.axiomDecl`). -/
  | core {E env rec k n} : AdmitsK base E env rec → CoreMatches (defValOf E) (recViewG (coreAt base) E rec) env rec base k.decl →
      coreRecPinB (trClosed n E (recViewG (coreAt base) E rec) env rec) base k.decl k.recs = true → coreLogK E k = true →
      (isNonemptyDecl k.decl = true → Core.NonemptyIn base ∧ recNamedK rec `Nonempty = false) →
      AdmitsK base (E ++ [k]) env (coreRecK k.decl rec)
  | defn {E envP env env' envQ rec} {dv : DefinitionVal} {ci : VDefVal} : AdmitsK base E envP rec →
      dv.safety = .safe → DefImage (defValOf E) (recViewG (coreAt base) E rec) env rec dv.name dv.levelParams dv.type dv.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.defnDecl dv) = true →
      LitsPre E (.defnDecl dv) envP env → IsLitNameG dv.name = false →
      LitsEq (env'.addDefEq ci.toDefEq) (litsNew E (.defnDecl dv) env (env'.addDefEq ci.toDefEq)) envQ →
      AdmitsK base (E ++ [⟨.defnDecl dv, []⟩]) envQ rec
  /-- Theorems as definitions: the kernel unfolds them, and `Admits.def` gives the unfolding equation. -/
  | thm {E envP env env' envQ rec} {tv : TheoremVal} {ci : VDefVal} : AdmitsK base E envP rec →
      DefImage (defValOf E) (recViewG (coreAt base) E rec) env rec tv.name tv.levelParams tv.type tv.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.thmDecl tv) = true →
      LitsPre E (.thmDecl tv) envP env → IsLitNameG tv.name = false →
      LitsEq (env'.addDefEq ci.toDefEq) (litsNew E (.thmDecl tv) env (env'.addDefEq ci.toDefEq)) envQ →
      AdmitsK base (E ++ [⟨.thmDecl tv, []⟩]) envQ rec
  | opaq {E envP env env' envQ rec} {ov : OpaqueVal} {ci : VDefVal} : AdmitsK base E envP rec → ov.isUnsafe = false →
      DefImage (defValOf E) (recViewG (coreAt base) E rec) env rec ov.name ov.levelParams ov.type ov.value ci →
      DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → stagesK E (.opaqueDecl ov) = true →
      LitsPre E (.opaqueDecl ov) envP env → IsLitNameG ov.name = false →
      LitsEq env' (litsNew E (.opaqueDecl ov) env env') envQ →
      AdmitsK base (E ++ [⟨.opaqueDecl ov, []⟩]) envQ rec
  /-- A plain block. The record is `buildK`'s over `E`'s definitions and Spec's own `env` (`typeOfEnvV env`); `WF`
  checks it; `recPinB` checks Spec's generated recursors against the kernel's. Eta is `plainEnvK`: `addEta` on this record
  (`etaCtor?`) when the stated declaration has no `is_rec`, nothing when it has, so there is no separate eta step.
  `uniformK` is the kernel's uniform-occurrence check and `stagesK` its staged reads of the log (`stagesNestedK` in the nested step). `notNested` is the kernel's route test, on the kernel's constructor types:
  the kernel takes this path only for a declaration in which `elim_nested_inductive_fn` finds no nested occurrence
  (inductive.cpp 1237-1242). -/
  | plain {E envP env env' envπ envQ rec lps nps tys recs n} {b : SBlock} : AdmitsK base E envP rec →
      buildE (coreAt base) n E env rec lps nps tys = some b → notNested E nps tys = true → b.WF env →
      b.add env = some env' →
      plainPin (coreAt base) n E env rec lps nps tys recs b = true →
      LetTyped (defValOf E) (recViewG (coreAt base) E rec) env rec lps b tys →
      uniformK lps nps tys = true → stagesK E (.inductDecl lps nps tys false) = true →
      LitsPre E (.inductDecl lps nps tys false) envP env →
      (∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1), IsLitNameG x = false) →
      piEnvK tys (RBlock.plain b) (plainEnvK tys b env') = some envπ →
      LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envQ →
      AdmitsK base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envQ (rec ++ [RBlock.plain b])
  /-- A nested block. Its user declaration `ud`, translation `tr`, certified block `b`
  and families `fams` are `nestedE`'s: functions of the declaration, `E`'s definitions and Spec's `env` and `rec`
  before it, and of the levels the kernel's recursors `recs` carry for the auxiliary types (`recOvK`);
  `nestedPin` checks `recs` against the restored ones, which at the auxiliary types' levels are `recs`' own.
  Exclusive with `plain` by the kernel's route test: this step requires `notNested` false, `plain` requires it
  true (the test reads the kernel's declaration and no fuel). The translation also has auxiliary types.
  `UDeclImage` reads the stated types in `addCertified`'s output (`env'`, `addNested`'s output, with the certified
  typings of the certificates, through which alone a cyclic argument types; `env'` itself when no family is
  certified): the kernel's `check_constructors` reads only the
  auxiliary translation (inductive.cpp 858-860), and the stated types are typed after restoration, in `new_env`, which
  holds the block's types, its restored constructors and its recursors (inductive.cpp 1302-1330 at v4.36.0), so a
  constructor type may name a sibling constructor. `LetTyped` reads the user's stated types over the certified block `b` (user and auxiliary types),
  each constructor type as stated in
  `b.withTypes env`, which declares the block's types and no constructor or recursor of the block. The kernel checks a
  different term here, the auxiliary translation of each constructor type (inductive.cpp `elim_nested_inductive_fn`):
  the translation replaces a nested occurrence `I As` in a let's type by its auxiliary type but leaves a value of
  type `I As` as it is, so the kernel refuses `NN.mk : (let x : List NN := @List.nil NN; List NN) → NN` (let type mismatch),
  which `LetTyped` reads as typed: an open divergence, closed only by a let-keeping translation of the kernel's terms, which this text does not have. The same
  holds of a let on a nested block's constructor spine, which the kernel's `check_constructors` reads as stated and
  `UDeclImage` reads as an image (argued, no row). `AdmitsK.toAdmits` maps this step to `Admits.nested` without
  `LetTyped` or `nestedPin`. -/
  | nested {E envP env env' envπ envQ rec lps nps tys recs n} {ud : UDecl} {b : SBlock} {tr : Translated}
      {fams : List Fam} : AdmitsK base E envP rec →
      nestedE (coreAt base) n E env rec lps nps tys recs = some (ud, tr, b, fams) → tr.aux ≠ [] →
      notNested E nps tys = false →
      NestedWF tr b ud.types.length rec env ud fams → addNested tr b ud.types.length env = some env' →
      UDeclImage (defValOf E) (recViewG (coreAt base) E rec) (addCertified tr b ud.types.length rec fams env') rec lps
        nps tys ud →
      LevelPin (coreAt base) n E env rec lps tys b.level →
      (∀ et ∈ elimE E env lps nps tys recs, LetTyped (defValOf E) (recViewG (coreAt base) E rec) env rec lps b et.types) →
      nestedPin (coreAt base) n E env rec lps nps tys recs tr b ud.types.length = true →
      uniformK lps nps tys = true → stagesNestedK E env lps nps tys recs = true →
      LitsPre E (.inductDecl lps nps tys false) envP env →
      (∀ x ∈ (nTypeConsts b ud.types.length ++ nCtorConsts tr b ud.types.length ++
        nRecConsts tr b ud.types.length).map (·.1), IsLitNameG x = false) →
      piEnvK tys { b, nuser := ud.types.length, tr } (addCertified tr b ud.types.length rec fams env') = some envπ →
      LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envQ →
      AdmitsK base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envQ (rec ++ [{ b, nuser := ud.types.length, tr }])
  /-- The quotient declared by a log whose base lacks it, the kernel's `add_quot` (quot.cpp 47-56) over the log's own
  `Eq`: `quotK` is the kernel's reading (the log's `Eq` has the shape `check_eq_type` reads, the four names are fresh), `QuotReady` and
  `addQuot` Spec's (`Admits.quot`). A base that holds `Eq` and not the quotient is never needed: such a log is
  accepted over the same base with the quotient added, through `core`. -/
  | quotU {E env env' rec} : AdmitsK base E env rec → (∀ c ∈ quotNamesK, base.constants c = none) →
      base.constants `Eq = none → quotInK E = false → quotK E = true →
      env.QuotReady → env.addQuot = some env' → AdmitsK base (E ++ [⟨.quotDecl, []⟩]) env' rec
  /-- A repeated `.quotDecl` over the quotient the log declared: the kernel's `add_quot` leaves the environment
  unchanged once the quotient is initialized (quot.cpp 48-49). -/
  | quotAgain {E env rec} : AdmitsK base E env rec → (∀ c ∈ quotNamesK, base.constants c = none) →
      quotInK E = true → AdmitsK base (E ++ [⟨.quotDecl, []⟩]) env rec

/-- Spec_K's acceptance: the log is admitted over a closed sub-base of `Core.coreEnv`, the groups of core
constants it does not declare itself. -/
def AcceptsK (E : List KDecl) : Prop :=
  ∃ S, Core.Closed S ∧ ∃ env rec, AdmitsK (Core.coreEnvOf S) E env rec

/-! ## Helpers for the meaning theorems -/

/-- Substitution into a lambda telescope's domains, binder by binder. -/
def instTel : List VExpr → VExpr → Nat → List VExpr
  | [], _, _ => []
  | A :: As, x, k => A.inst x k :: instTel As x (k + 1)

/-- The constants of an expression with the level lists they are applied at. -/
def ConstsL (P : Name → List VLevel → Prop) : VExpr → Prop
  | .bvar _ => True
  | .sort _ => True
  | .const c us => P c us
  | .app f a => ConstsL P f ∧ ConstsL P a
  | .lam A b => ConstsL P A ∧ ConstsL P b
  | .forallE A b => ConstsL P A ∧ ConstsL P b

/-- The constants a block site's image may name: those before the block, its recursor, and the structure at its
own levels. -/
def SiteConst (envJ : VEnv) (b : SBlock) (c : Name) (us : List VLevel) : Prop :=
  Dom envJ c ∨ c = b.recName 0 ∨ (c = (b.types[0]!).name ∧ us = ownLevels b.uvars)

/-- The translation of a projection-free kernel term, as a function (`TrK`'s image there; row 2's meaning lemma,
`trK_letE_inst`): the step-0 function, restored. -/
def trCore (small : Name → Bool) (has : Name → Bool) (Us : List Name) : Expr → Option VExpr
  | .lit l => some (litImage has l)
  | .bvar i => some (.bvar i)
  | .sort u => (VLevel.ofLevel Us u).map .sort
  | .const c us => (us.mapM (VLevel.ofLevel Us)).map fun us' => .const c (padL small c .zero us')
  | .app f a => return .app (← trCore small has Us f) (← trCore small has Us a)
  | .lam _ t b _ => return .lam (← trCore small has Us t) (← trCore small has Us b)
  | .forallE _ t b _ => return .forallE (← trCore small has Us t) (← trCore small has Us b)
  | .mdata _ e => trCore small has Us e
  -- Translate first and substitute after, so the recursion is structural (`trCore_instE`: the two agree).
  | .letE _ t v b _ => do let _ ← trCore small has Us t; return (← trCore small has Us b).inst (← trCore small has Us v)
  | _ => none  -- proj (TrK's proj case), fvar and mvar (never in a checked environment)

/-- No `proj` anywhere in the term. -/
def noProj : Expr → Bool
  | .proj .. => false
  | .app f a => noProj f && noProj a
  | .lam _ t b _ => noProj t && noProj b
  | .forallE _ t b _ => noProj t && noProj b
  | .letE _ t v b _ => noProj t && noProj v && noProj b
  | .mdata _ e => noProj e
  | _ => true

end Soulgem.SpecK
