module

public import Soulgem.Spec.WF
public import Lean4Lean.Theory.VDecl
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude

@[expose] public section

/-! # Structure eta -/
-- type_checker.cpp:859, 1119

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

def etaFieldTy (c : SCtor) (d : Nat) (z : VExpr) (i : Nat) : VExpr :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let f := c.fields[i]!
  let nf := c.fields.length
  let S := appN (.const (b.types[0]!).name own) (vars d 0 n)
  let minor := lamTel (b.etaFields c d) (b.place' (n + i) d (d + nf) f.ty)
  appN (.const (b.recName 0) (.succ f.sort :: own)) (vars d 0 n ++
      [.lam S (.sort f.sort), minor, z])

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

def projApp (nm : Nat → Name) (D' L i : Nat) : VExpr :=
  appN (.const (nm i) (ownLevels b.uvars)) (vars D' 0 b.nparams ++ [var D' L])

def fieldTyP (nm : Nat → Name) (c : SCtor) (D' L i : Nat) : VExpr :=
  let n := b.nparams
  let f := c.fields[i]!
  if !c.fieldDep i then b.place' (n + i) L D' f.ty
  else subst (fun j => if j < i then b.projApp nm D' L (i - 1 - j) else var D'
      (n - 1 - (j - i))) f.ty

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

def projDefVal (n : Name) (nm : Nat → Name) (c : SCtor) (i : Nat) : VDefVal :=
  { name := n, uvars := b.uvars, type := b.projTyP nm c i, value := b.projValP nm c i }

def etaRuleP (nm : Nat → Name) (c : SCtor) : VDefEq :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let D := n + 1
  let Δ := b.params ++ [appN (.const (b.types[0]!).name own) (vars n 0 n)]
  { uvars := b.uvars, lhs := lamTel Δ (var D n),
    rhs := lamTel Δ (appN (.const c.name own) (vars D 0 n ++ (List.range c.fields.length).map
        (b.projApp nm D n))),
    type := forallTel Δ (appN (.const (b.types[0]!).name own) (vars D 0 n)) }

/-! ## Hidden projections of a small block -/

def smallCtor? (j : Nat) : Option SCtor :=
  if b.large || b.level.isAlwaysZero then none else
  match b.types[j]? with
  | some t => match t.ctors with
    | [c] => some c
    | _ => none
  | none => none

def projAppM (nm : Nat → Name) (m D' L i : Nat) : VExpr :=
  appN (.const (nm i) (ownLevels b.uvars)) (vars D' 0 b.nparams ++ vars D' b.nparams m ++ [var D' L])

def fieldTyPM (nm : Nat → Name) (m : Nat) (c : SCtor) (D' L i : Nat) : VExpr :=
  let n := b.nparams
  let f := c.fields[i]!
  if !c.fieldDep i then b.place' (n + i) L D' f.ty
  else subst (fun k => if k < i then b.projAppM nm m D' L (i - 1 - k) else var D'
      (n - 1 - (k - i))) f.ty

def projTelM (j : Nat) : List VExpr :=
  let n := b.nparams
  let Ij := b.types[j]!
  let m := Ij.indices.length
  b.params ++ (List.range m).map (fun a => b.place' (n + a) n (n + a) Ij.indices[a]!) ++
    [appN (.const Ij.name (ownLevels b.uvars)) (vars (n + m) 0 n ++ vars (n + m) n m)]

def projTyPM (nm : Nat → Name) (j : Nat) (c : SCtor) (i : Nat) : VExpr :=
  let m := (b.types[j]!).indices.length
  let D := b.nparams + m + 1
  forallTel (b.projTelM j) (b.fieldTyPM nm m c D (D - 1) i)

-- type_checker.cpp: reduce_proj, whnf_core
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

def etaRulePM (nm : Nat → Name) (j : Nat) (c : SCtor) : VDefEq :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let D := n + 1
  let Δ := b.params ++ [appN (.const (b.types[j]!).name own) (vars n 0 n)]
  { uvars := b.uvars, lhs := lamTel Δ (var D n),
    rhs := lamTel Δ (appN (.const c.name own) (vars D 0 n ++ (List.range c.fields.length).map
        (b.projApp nm D n))),
    type := forallTel Δ (appN (.const (b.types[j]!).name own) (vars D 0 n)) }

-- inductive.cpp: is_rec
def nonRec : Bool :=
  b.ctors.all fun c => c.fields.all fun f => f.cert matches .plain _ && !mentions b.names f.ty

def etaCtorM? (j : Nat) : Option SCtor :=
  if b.ntypes < 2 || !b.nonRec then none else
  match b.types[j]? with
  | some t =>
    if !t.indices.isEmpty then none else
    match t.ctors with
    | [c] => if b.large || c.fields.all (·.sort.isAlwaysZero) then some c else none
    | _ => none
  | none => none

def dummyMotive (k d : Nat) (T : VExpr) : VExpr :=
  let n := b.nparams
  let Is := (b.types[k]!).indices
  let m := Is.length
  let idx := (List.range m).map fun a => b.place' (n + a) d (d + a) Is[a]!
  let major := appN (.const (b.types[k]!).name (ownLevels b.uvars)) (vars (d + m) 0 n ++ vars (d + m) d m)
  lamTel (idx ++ [major]) (.forallE (T.liftN (m + 1)) (T.liftN (m + 2)))

def dummyMinor (c' : SCtor) (d : Nat) (T : VExpr) : VExpr :=
  lamTel (b.etaFields c' d) (.lam (T.liftN c'.fields.length) (.bvar 0))

def projVM (j : Nat) (c : SCtor) (d : Nat) (y : VExpr) (i : Nat) : VExpr :=
  let n := b.nparams
  let own := ownLevels b.uvars
  let f := c.fields[i]!
  let S := appN (.const (b.types[j]!).name own) (vars d 0 n)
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

def etaRules : List VDefEq :=
  b.etaRuleS.toList ++ b.etaRule.toList ++ (List.range b.ntypes).filterMap b.etaRuleM

def addEta (env : VEnv) : VEnv :=
  b.etaRules.foldl VEnv.addDefEq env

end SBlock
end Soulgem.Spec
