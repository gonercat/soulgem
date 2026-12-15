import Reach.Transfer
/-! # The closure half of `Agree` as one Bool decision per item

`defImage_transfer` (gate/Transfer.lean) needs, at the closure's data, that every value `look` returns, every iota
rule, every constant type and every site's constructor use names of `P`, and that the item's statement and value do
(`Agree.lookGood`, `iotaGood`, `typeOfGood`, `siteGood`, `hty`, `hval`). Here `P` is the closure's constant names
(`zConsts`), and `closureGoodB` checks all six over the printed closure data. -/
namespace Soulgem.CheckerReach.GoodB
open Lean Lean4Lean Soulgem.Spec Soulgem.SpecK

def inPB (P : List Name) (c : Name) : Bool := P.contains c

/-- `Transfer.GoodL`'s names. -/
def goodLB (P : List Name) : Literal → Bool
  | .natVal _ => [``Nat, ``Nat.zero, ``Nat.succ].all (inPB P)
  | .strVal _ => [``Nat, ``Nat.zero, ``Nat.succ, ``String, ``Char, ``List.nil, ``List.cons, ``String.ofList,
      ``Char.ofNat].all (inPB P)

/-- `Transfer.Good` as a Bool. -/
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

/-- A constant type's names (`typeOfEnvV` returns `toExprK` of it, which keeps every constant's name). -/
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

/-- The six closure fields over printed data: `E`'s definition and theorem values, each closure constant's type,
iota rules and site, and the item's statement and value. -/
def closureGoodB (P : List Name) (E : List KDecl) (rcs : List RBlock) (kv : RecView)
    (consts : List (Name × VConstant)) (ty val : Expr) : Bool :=
  (E.all fun k => match k.decl with
    | .defnDecl v => goodB P v.value
    | .thmDecl v => goodB P v.value
    | _ => true) &&
  (consts.all fun (c, ci) => goodVB P ci.type &&
    (match kv.iota c with | some I => I.rules.all (fun r => inPB P r.1 && goodB P r.2.2) | none => true) &&
    (match siteInfo kv.core rcs c with | some r => inPB P r.1 | none => true)) &&
  goodB P ty && goodB P val

end Soulgem.CheckerReach.GoodB
