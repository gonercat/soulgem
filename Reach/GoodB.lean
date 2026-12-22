module

public import Reach.Transfer
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Prelude
public import Lean.Declaration
public import Lean.Expr
public import Lean.Level
public import Lean4Lean.Theory.VEnv
public import Lean4Lean.Theory.VExpr
public import Lean4Lean.Theory.VLevel
public import Soulgem.Spec.Nested
public import Soulgem.SpecK.Defs

@[expose] public section

/-! # The closure half of `Agree` as one Bool decision per item -/
namespace Soulgem.CheckerReach.GoodB
open Lean Lean4Lean Soulgem.Spec Soulgem.SpecK

def inPB (P : List Name) (c : Name) : Bool := P.contains c

def goodLB (P : List Name) : Literal → Bool
  | .natVal _ => [``Nat, ``Nat.zero, ``Nat.succ].all (inPB P)
  | .strVal _ => [``Nat, ``Nat.zero, ``Nat.succ, ``String, ``Char, ``List.nil, ``List.cons, ``String.ofList,
      ``Char.ofNat].all (inPB P)
  | .byteArrayVal _ => [``ByteArray.mk, ``Array.mk, ``UInt8, ``UInt8.ofNat, ``List.nil, ``List.cons, ``Nat,
      ``Nat.zero, ``Nat.succ].all (inPB P)

def goodB (P : List Name) : Expr → Bool
  | .const c _ => inPB P c
  | .app f a => goodB P f && goodB P a
  | .lam _ t b _ => goodB P t && goodB P b
  | .forallE _ t b _ => goodB P t && goodB P b
  | .letE _ t v b _ => goodB P t && goodB P v && goodB P b
  | .mdata _ e => goodB P e
  | .proj S _ e => inPB P S && goodB P e
  | .lit l => goodLB P l
  | _ => true

def goodVB (P : List Name) : VExpr → Bool
  | .const c us => match litC? c us with
    | some s => goodLB P (.strVal s)
    | none => inPB P c && match piDecode? c with
      | some (I, _, _) => inPB P I
      | none => true
  | .app f a => goodVB P f && goodVB P a
  | .lam t b => goodVB P t && goodVB P b
  | .forallE t b => goodVB P t && goodVB P b
  | _ => true

def closureGoodB (kp : Soulgem.Spec.KProfile) (P : List Name) (E : List KDecl) (rcs : List RBlock) (kv : RecView)
    (consts : List (Name × VConstant)) (ty val : Expr) : Bool :=
  (E.all fun k => match k.decl with
    | .defnDecl v => goodB P v.value
    | .thmDecl v => goodB P v.value
    | _ => true) &&
  (consts.all fun (c, ci) => goodVB P ci.type &&
    (match kv.iota c with | some I => I.rules.all (fun r => inPB P r.1 && goodB P r.2.2) | none => true) &&
    (match siteInfo kp kv.core rcs c with | some r => inPB P r.1 | none => true)) &&
  goodB P ty && goodB P val

end Soulgem.CheckerReach.GoodB
