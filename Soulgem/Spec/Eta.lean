import Soulgem.Spec.WF
import Lean4Lean.Theory.VDecl

/-!
# Structure eta

The kernel's structure and unit eta apply to `is_non_rec_structure` types: one constructor, no
indices, not recursive (inductive.cpp:28, type_checker.cpp:859, 1119).
-/

namespace Soulgem.Spec
open Lean Lean4Lean

/-- Field `i`'s type mentions an earlier field (field `a < i` is the loose variable `i - 1 - a`). -/
def _root_.Soulgem.Spec.SCtor.fieldDep (c : SCtor) (i : Nat) : Bool :=
  (List.range i).any fun j => SBlock.hasVar (c.fields[i]!).ty j

/-- Field `i`'s type mentions only non-dependent earlier fields. -/
def _root_.Soulgem.Spec.SCtor.substField (c : SCtor) (i : Nat) : Bool :=
  (List.range i).all fun j => !SBlock.hasVar (c.fields[i]!).ty j || !c.fieldDep (i - 1 - j)

namespace SBlock
variable (b : SBlock)

/-- A fragment over `params ++ fields` placed at depth `D`, fields at level `d`. -/
def place' (d0 d D : Nat) (e : VExpr) : VExpr := place d0 (b.σ1 d) D e

/-- The constructor of a structure-like block whose recursor is large-eliminating. -/
def etaCtor? : Option SCtor :=
  match b.types with
  | [t] =>
    if t.indices.isEmpty && b.large then
      match t.ctors with
      | [c] =>
        if c.fields.all (fun f => f.cert matches .plain _ && !mentions b.names f.ty) then some c
        else none
      | _ => none
    else none
  | _ => none

/-- The constructor's field telescope under `d` binders, field `a` at depth `d + a`. -/
def etaFields (c : SCtor) (d : Nat) : List VExpr :=
  (List.range c.fields.length).map fun a =>
    consumeAnn (b.place' (b.nparams + a) d (d + a) (c.fields[a]!).ty)

/-- The type of the `i`-th field of `z`, computed by recursion on `z`. -/
def etaFieldTy (c : SCtor) (d : Nat) (z : VExpr) (i : Nat) : VExpr :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let f := c.fields[i]!
  let nf := c.fields.length
  let S := appN (.const (b.types[0]!).name own) (vars d 0 n)
  let minor := lamTel (b.etaFields c d) (b.place' (n + i) d (d + nf) f.ty)
  appN (.const (b.recName 0) (.succ f.sort :: own)) (vars d 0 n ++
      [.lam S (.sort f.sort), minor, z])

/-- `y`'s `i`-th projection as a recursor application, for the eta rule of an `etaCtor?` block. -/
def projV (c : SCtor) (d : Nat) (y : VExpr) (i : Nat) : VExpr :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let f := c.fields[i]!
  let S := appN (.const (b.types[0]!).name own) (vars d 0 n)
  let minor := lamTel (b.etaFields c d) (var (d + c.fields.length) (d + i))
  let F := if !c.fieldDep i then b.place' (n + i) d (d + 1) f.ty
    else if b.large && b.level.isNeverZero && !c.substField i then
      b.etaFieldTy c (d + 1) (var (d + 1) d) i
    else subst (fun j => if h : j < i then
        have : i - 1 - j < i := by omega
        projV c (d + 1) (var (d + 1) d) (i - 1 - j)
      else var (d + 1) (n - 1 - (j - i))) f.ty
  appN (.const (b.recName 0) (if b.large then f.sort :: own else own))
    (vars d 0 n ++ [.lam S F, minor, y])
termination_by i

/-- Structure eta for a structure-like block, as a closed equation over `ps` and `x : S ps`. -/
def etaRule : Option VDefEq := do
  let c ← b.etaCtor?
  let n := b.nparams
  let own := ownLevels b.uvars
  let D := n + 1
  let Δ := b.params ++ [appN (.const (b.types[0]!).name own) (vars n 0 n)]
  let x := var D n
  let mk := appN (.const c.name own) (vars D 0 n ++ (List.range c.fields.length).map
      (b.projV c D x))
  return { uvars := b.uvars, lhs := lamTel Δ x, rhs := lamTel Δ mk,
           type := forallTel Δ (appN (.const (b.types[0]!).name own) (vars D 0 n)) }

/-- `nm i ps z` under `D'` binders, `z` the variable at level `L`. -/
def projApp (nm : Nat → Name) (D' L i : Nat) : VExpr :=
  appN (.const (nm i) (ownLevels b.uvars)) (vars D' 0 b.nparams ++ [var D' L])

/-- Field `i`'s type under `D'` binders, the earlier fields read through `nm`. -/
def fieldTyP (nm : Nat → Name) (c : SCtor) (D' L i : Nat) : VExpr :=
  let n := b.nparams
  let f := c.fields[i]!
  if !c.fieldDep i then b.place' (n + i) L D' f.ty
  else subst (fun j => if j < i then b.projApp nm D' L (i - 1 - j) else var D'
      (n - 1 - (j - i))) f.ty

/-- Projection function `i`'s type Tᵢ and value Lᵢ. -/
def projDefP (nm : Nat → Name) (c : SCtor) (i : Nat) : VExpr × VExpr :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let D := n + 1
  let f := c.fields[i]!
  let Δ := b.params ++ [appN (.const (b.types[0]!).name own) (vars n 0 n)]
  let S := appN (.const (b.types[0]!).name own) (vars D 0 n)
  let minor := lamTel (b.etaFields c D) (var (D + c.fields.length) (D + i))
  let rec_ := appN (.const (b.recName 0) (if b.large then f.sort :: own else own))
    (vars D 0 n ++ [.lam S (b.fieldTyP nm c (D + 1) D i), minor, var D n])
  (forallTel Δ (b.fieldTyP nm c D n i), lamTel Δ rec_)

def projTyP (nm : Nat → Name) (c : SCtor) (i : Nat) : VExpr := (b.projDefP nm c i).1

def projValP (nm : Nat → Name) (c : SCtor) (i : Nat) : VExpr := (b.projDefP nm c i).2

/-- Projection function `i` named `n`, at Tᵢ with value Lᵢ. -/
def projDefVal (n : Name) (nm : Nat → Name) (c : SCtor) (i : Nat) : VDefVal :=
  { name := n, uvars := b.uvars, type := b.projTyP nm c i, value := b.projValP nm c i }

/-- The structure-eta equation `λ ps x, x ≡ λ ps x, S.mk ps (nm₀ ps x) … (nmₙ₋₁ ps x)`. -/
def etaRuleP (nm : Nat → Name) (c : SCtor) : VDefEq :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let D := n + 1
  let Δ := b.params ++ [appN (.const (b.types[0]!).name own) (vars n 0 n)]
  { uvars := b.uvars, lhs := lamTel Δ (var D n),
    rhs := lamTel Δ (appN (.const c.name own) (vars D 0 n ++ (List.range c.fields.length).map
        (b.projApp nm D n))),
    type := forallTel Δ (appN (.const (b.types[0]!).name own) (vars D 0 n)) }

/-! ## Hidden projections of a small block (G2, G15)

The kernel's `infer_proj` types a data field of a one-constructor member whose recursor eliminates only into `Prop`
(`Box.{1}`'s field). Spec has no recursor term for it, so it adds a valueless constant per field, read by its iota rule
`nmᵢ ps is (c ps fs) ≡ fsᵢ`, and structure eta through those constants on a structure-like member. -/

/-- The constructor of member `j` that gets hidden projections: one constructor, a block that is not large (a large
block has its recursor route, `projV`/`projVM`) and whose level is not always zero (a Prop-level block's fields are
proofs, read through its recursor). -/
def smallCtor? (j : Nat) : Option SCtor :=
  if b.large || b.level.isAlwaysZero then none else
  match b.types[j]? with
  | some t => match t.ctors with
    | [c] => some c
    | _ => none
  | none => none

/-- `nm i ps is z` under `D'` binders, the indices at levels `nparams …`, `z` the variable at level `L`. -/
def projAppM (nm : Nat → Name) (m D' L i : Nat) : VExpr :=
  appN (.const (nm i) (ownLevels b.uvars)) (vars D' 0 b.nparams ++ vars D' b.nparams m ++ [var D' L])

/-- Field `i`'s type under `D'` binders over the major at level `L`, the earlier fields read through `nm`
(`fieldTyP` with the member's `m` indices). -/
def fieldTyPM (nm : Nat → Name) (m : Nat) (c : SCtor) (D' L i : Nat) : VExpr :=
  let n := b.nparams
  let f := c.fields[i]!
  if !c.fieldDep i then b.place' (n + i) L D' f.ty
  else subst (fun k => if k < i then b.projAppM nm m D' L (i - 1 - k) else var D'
      (n - 1 - (k - i))) f.ty

/-- The binders of member `j`'s projection: the parameters, the indices, the major `x : I_j ps is`. -/
def projTelM (j : Nat) : List VExpr :=
  let n := b.nparams
  let Ij := b.types[j]!
  let m := Ij.indices.length
  b.params ++ (List.range m).map (fun a => b.place' (n + a) n (n + a) Ij.indices[a]!) ++
    [appN (.const Ij.name (ownLevels b.uvars)) (vars (n + m) 0 n ++ vars (n + m) n m)]

/-- The type of member `j`'s hidden projection `i`: `∀ ps is (x : I_j ps is), Aᵢ`, earlier fields through `nm`. -/
def projTyPM (nm : Nat → Name) (j : Nat) (c : SCtor) (i : Nat) : VExpr :=
  let m := (b.types[j]!).indices.length
  let D := b.nparams + m + 1
  forallTel (b.projTelM j) (b.fieldTyPM nm m c D (D - 1) i)

/-- The projection-iota rule `λ ps fs, nmᵢ ps (idx ps fs) (c ps fs) ≡ λ ps fs, fsᵢ`: the kernel's `proj` reduction on
a constructor application (`whnf_core`, `reduce_proj`). -/
def projIotaPM (nm : Nat → Name) (c : SCtor) (i : Nat) : VDefEq :=
  let n := b.nparams
  let k := c.fields.length
  let own := ownLevels b.uvars
  let D := n + k
  let Δ := b.params ++ b.etaFields c n
  let idx := c.idx.map fun t => b.place' (n + k) n D t
  let mk := appN (.const c.name own) (vars D 0 n ++ vars D n k)
  { uvars := b.uvars,
    lhs := lamTel Δ (appN (.const (nm i) own) (vars D 0 n ++ idx ++ [mk])),
    rhs := lamTel Δ (var D (n + i)),
    type := forallTel Δ (((b.etaFields c n)[i]!).liftN (k - i)) }

/-- Structure eta for member `j` through the hidden projections: `λ ps x, x ≡ λ ps x, c ps (nm₀ ps x) …`
(`etaRuleP` at member `j`; a member with no index). -/
def etaRulePM (nm : Nat → Name) (j : Nat) (c : SCtor) : VDefEq :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let D := n + 1
  let Δ := b.params ++ [appN (.const (b.types[j]!).name own) (vars n 0 n)]
  { uvars := b.uvars, lhs := lamTel Δ (var D n),
    rhs := lamTel Δ (appN (.const c.name own) (vars D 0 n ++ (List.range c.fields.length).map
        (b.projApp nm D n))),
    type := forallTel Δ (appN (.const (b.types[j]!).name own) (vars D 0 n)) }

/-- An approximation of the kernel's `!is_rec` (inductive.cpp), read on the image: every field of
  every
constructor of the block is plain and names no member. On the image it can differ from `is_rec` on the stated
declaration (gap G4). Spec_K's plain step therefore decides from the stated declaration (`isRecTys`) between
`Admits.plain` and `Admits.plainNoEta` (G4); this check only shapes the eta rules `Admits.plain`
  adds. -/
def nonRec : Bool :=
  b.ctors.all fun c => c.fields.all fun f => f.cert matches .plain _ && !mentions b.names f.ty

/-- The eta constructor of member `j` of a block with two or more members: one constructor, no indices, a
non-recursive block, and a recursor that can type every projection (large, or every field a proof). One-member
blocks keep `etaCtor?`. -/
def etaCtorM? (j : Nat) : Option SCtor :=
  if b.ntypes < 2 || !b.nonRec then none else
  match b.types[j]? with
  | some t =>
    if !t.indices.isEmpty then none else
    match t.ctors with
    | [c] => if b.large || c.fields.all (·.sort.isAlwaysZero) then some c else none
    | _ => none
  | none => none

/-- Member `k`'s dummy motive under `d` binders: `λ is (z : I_k ps is), T → T`, `T` under `d` binders. -/
def dummyMotive (k d : Nat) (T : VExpr) : VExpr :=
  let n := b.nparams
  let Is := (b.types[k]!).indices
  let m := Is.length
  let idx := (List.range m).map fun a => b.place' (n + a) d (d + a) Is[a]!
  let major := appN (.const (b.types[k]!).name (ownLevels b.uvars)) (vars (d + m) 0 n ++ vars (d + m) d m)
  lamTel (idx ++ [major]) (.forallE (T.liftN (m + 1)) (T.liftN (m + 2)))

/-- The dummy minor for constructor `c'` of another member: `λ fs (t : T), t`. -/
def dummyMinor (c' : SCtor) (d : Nat) (T : VExpr) : VExpr :=
  lamTel (b.etaFields c' d) (.lam (T.liftN c'.fields.length) (.bvar 0))

/-- `y`'s field `i` (a term under `d` binders, parameters outermost) for member `j`'s constructor `c`, through
`I_j.rec`. Member `j`'s motive is field `i`'s type over `z`, earlier fields read through `projVM` of `z`; every
other member `k`'s motive is `λ is z, T → T` and its minors `λ fs t, t`, where `T` is field `i`'s type at `y`
(`imax l l` evaluates to `l`, so `T → T` lies in the motive's universe). -/
def projVM (j : Nat) (c : SCtor) (d : Nat) (y : VExpr) (i : Nat) : VExpr :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let f := c.fields[i]!
  let S := appN (.const (b.types[j]!).name own) (vars d 0 n)
  -- field `i`'s type at `y` under `d` binders, and over the motive's `z` under `d + 1`
  let T := if !c.fieldDep i then b.place' (n + i) d d f.ty
    else subst (fun k => if h : k < i then
        have : i - 1 - k < i := by omega
        projVM j c d y (i - 1 - k)
      else var d (n - 1 - (k - i))) f.ty
  let F := if !c.fieldDep i then b.place' (n + i) d (d + 1) f.ty
    else subst (fun k => if h : k < i then
        have : i - 1 - k < i := by omega
        projVM j c (d + 1) (var (d + 1) d) (i - 1 - k)
      else var (d + 1) (n - 1 - (k - i))) f.ty
  let motive (k : Nat) : VExpr :=
    if k = j then .lam S F else b.dummyMotive k d T
  let minor (k : Nat) (c' : SCtor) : VExpr :=
    if k = j then lamTel (b.etaFields c d) (var (d + c.fields.length) (d + i))
    else b.dummyMinor c' d T
  appN (.const (b.recName j) (if b.large then f.sort :: own else own))
    (vars d 0 n ++ (List.range b.ntypes).map motive ++
      (List.range b.ntypes).flatMap (fun k => (b.types[k]!).ctors.map (minor k)) ++ [y])
termination_by i

/-- Structure eta for member `j`: `λ ps (x : I_j ps), x ≡ λ ps x, c ps (projVM x 0) … (projVM x (n-1))`. With no
fields this is unit-like defeq. -/
def etaRuleM (j : Nat) : Option VDefEq := do
  let c ← b.etaCtorM? j
  let n := b.nparams
  let own := ownLevels b.uvars
  let D := n + 1
  let S := appN (.const (b.types[j]!).name own) (vars n 0 n)
  let Δ := b.params ++ [S]
  let x := var D n
  let mk := appN (.const c.name own) (vars D 0 n ++ (List.range c.fields.length).map (b.projVM j c D x))
  return { uvars := b.uvars, lhs := lamTel Δ x, rhs := lamTel Δ mk,
           type := forallTel Δ (appN (.const (b.types[j]!).name own) (vars D 0 n)) }

/-- S1: the one-member structure eta rule with every field read through `projVM 0`. `projV` reads a
field that depends on a dependent earlier field (large block, never-zero level) through the recursor-computed type
`etaFieldTy`, and `etaRule`'s right side then types only through eta on the variable it is stated over. `projVM 0`
substitutes the earlier projections into the field type, which types by iota alone, so this rule is typed in the
environment before it, and `etaRule` is typed once this rule is present. Off such blocks the two rules coincide. -/
def etaRuleS : Option VDefEq := do
  let c ← b.etaCtor?
  let n := b.nparams
  let own := ownLevels b.uvars
  let D := n + 1
  let Δ := b.params ++ [appN (.const (b.types[0]!).name own) (vars n 0 n)]
  let x := var D n
  let mk := appN (.const c.name own) (vars D 0 n ++ (List.range c.fields.length).map (b.projVM 0 c D x))
  return { uvars := b.uvars, lhs := lamTel Δ x, rhs := lamTel Δ mk,
           type := forallTel Δ (appN (.const (b.types[0]!).name own) (vars D 0 n)) }

/-- The block's eta rules, in the order they are added: the one-member rule `etaRuleS`, the
  one-member rule
`etaRule` (typed once `etaRuleS` is present), and one rule per member of a larger block
  (`etaRuleM`). -/
def etaRules : List VDefEq :=
  b.etaRuleS.toList ++ b.etaRule.toList ++ (List.range b.ntypes).filterMap b.etaRuleM

/-- The environment after a plain block: its rules (`SBlock.add`), then structure eta. -/
def addEta (env : VEnv) : VEnv :=
  b.etaRules.foldl VEnv.addDefEq env

end SBlock
end Soulgem.Spec
