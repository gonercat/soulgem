module

public import Sgcheck.Decode
public import Policy.Defs
import all Init.Data.Array.QSort.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.System.IO
import all Init.System.ST
import all Init.WFExtrinsicFix
import all Lean.Declaration
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
import all Std.Data.DHashMap.RawDef

@[expose] public section

/-! # The two-parser link -/

namespace Sgcheck.U.Link
open Lean Soulgem.SpecK

abbrev Env := Std.HashMap Name ConstantInfo

/-- A 4.36 record at 4.38's type, the five 4.38 inductive flags false: `entryChecks` reads none of them. -/
def ofPolicy436 : Soulgem.Policy.ConstantInfo → ConstantInfo
  | .inductInfo v => .inductInfo {
      toConstantVal := v.toConstantVal, numParams := v.numParams, numIndices := v.numIndices, all := v.all
      ctors := v.ctors, numNested := v.numNested, isRec := v.isRec, isUnsafe := v.isUnsafe
      isImpredicative := false, isK := false, hasProjections := false, hasEta := false, hasLargeElim := false }
  | .axiomInfo v => .axiomInfo v | .defnInfo v => .defnInfo v | .thmInfo v => .thmInfo v
  | .opaqueInfo v => .opaqueInfo v | .quotInfo v => .quotInfo v | .ctorInfo v => .ctorInfo v | .recInfo v => .recInfo v

/-- One check: the name, and `none` when `E`'s entry agrees, else what differs. -/
abbrev Check := Name × Option String

def fieldCheck (n : Name) (ok : Bool) (what : String) : Check := (n, if ok then none else some what)

/-- Recursor rules equal field by field, right-hand sides by `Expr.equal`. -/
def rulesEqual (a b : List (Name × Nat × Expr)) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) => x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.equal y.2.2

def entryChecks (E : Env) (k : KDecl) : List Check :=
  let declChecks : List Check := match k.decl with
    | .axiomDecl v => match E[v.name]? with
      | some (.axiomInfo w) => [fieldCheck v.name (w.name == v.name && w.levelParams == v.levelParams &&
          w.type.equal v.type && w.isUnsafe == v.isUnsafe) "axiom fields"]
      | _ => [(v.name, some "not an axiomInfo in R's map")]
    | .defnDecl v => match E[v.name]? with
      | some (.defnInfo w) => [fieldCheck v.name (w.name == v.name && w.levelParams == v.levelParams &&
          w.type.equal v.type && w.value.equal v.value && w.hints == v.hints && w.safety == v.safety && w.all == v.all)
          "definition fields"]
      | _ => [(v.name, some "not a defnInfo in R's map")]
    | .thmDecl v => match E[v.name]? with
      | some (.thmInfo w) => [fieldCheck v.name (w.name == v.name && w.levelParams == v.levelParams &&
          w.type.equal v.type && w.value.equal v.value && w.all == v.all) "theorem fields"]
      | _ => [(v.name, some "not a thmInfo in R's map")]
    | .opaqueDecl v => match E[v.name]? with
      | some (.opaqueInfo w) => [fieldCheck v.name (w.name == v.name && w.levelParams == v.levelParams &&
          w.type.equal v.type && w.value.equal v.value && w.isUnsafe == v.isUnsafe && w.all == v.all) "opaque fields"]
      | _ => [(v.name, some "not an opaqueInfo in R's map")]
    | .quotDecl => []
    | .mutualDefnDecl vs => vs.map fun v => (v.name, some "a mutual definition entry (the decoder builds none)")
    | .inductDecl lps np ts uns =>
      let all := ts.map (·.name)
      ts.flatMap fun t =>
        let tc : Check := match (E[t.name]? : Option ConstantInfo) with
          | some (.inductInfo I) => fieldCheck t.name (I.name == t.name && I.levelParams == lps &&
              I.numParams == np && I.isUnsafe == uns && I.all == all && I.type.equal t.type &&
              I.ctors == t.ctors.map (·.name)) "inductive fields"
          | _ => (t.name, some "not an inductInfo in R's map")
        tc :: t.ctors.map fun c => match (E[c.name]? : Option ConstantInfo) with
          | some (.ctorInfo C) => fieldCheck c.name (C.name == c.name && C.levelParams == lps && C.type.equal c.type &&
              C.induct == t.name && C.numParams == np && C.isUnsafe == uns) "constructor fields"
          | _ => (c.name, some "not a ctorInfo in R's map")
  let recChecks : List Check := k.recs.map fun r => match (E[r.name]? : Option ConstantInfo) with
    | some (.recInfo R) => fieldCheck r.name (R.name == r.name && R.levelParams == r.lps && R.type.equal r.type &&
        rulesEqual (R.rules.map fun q => (q.ctor, q.nfields, q.rhs)) r.rules) "recursor fields"
    | _ => (r.name, some "not a recInfo in R's map")
  declChecks ++ recChecks

def control (E : Env) (log : Array KDecl) : Nat :=
  let typed := log.filterMap fun k => match k.decl with
    | .axiomDecl v => some (k, v.type) | .defnDecl v => some (k, v.type)
    | .thmDecl v => some (k, v.type) | .opaqueDecl v => some (k, v.type) | _ => none
  let swap (k : KDecl) (ty : Expr) : KDecl := match k.decl with
    | .axiomDecl v => { k with decl := .axiomDecl { v with type := ty } }
    | .defnDecl v => { k with decl := .defnDecl { v with type := ty } }
    | .thmDecl v => { k with decl := .thmDecl { v with type := ty } }
    | .opaqueDecl v => { k with decl := .opaqueDecl { v with type := ty } }
    | _ => k
  match typed[0]?, typed[1]? with
  | some (a, ta), some (b, tb) =>
    ((entryChecks E (swap a tb)) ++ (entryChecks E (swap b ta))).countP (·.2.isSome)
  | _, _ => 0

def renameBinder : Expr → Option Expr
  | .forallE n t b bi => some (.forallE (.str n "ctl") t b bi)
  | .lam n t b bi => some (.lam (.str n "ctl") t b bi)
  | _ => none

def controlBinder (E : Env) (log : Array KDecl) : Nat :=
  let renamed := log.findSome? fun k => match k.decl with
    | .axiomDecl v => (renameBinder v.type).map fun ty => { k with decl := .axiomDecl { v with type := ty } }
    | .defnDecl v => (renameBinder v.type).map fun ty => { k with decl := .defnDecl { v with type := ty } }
    | .thmDecl v => (renameBinder v.type).map fun ty => { k with decl := .thmDecl { v with type := ty } }
    | .opaqueDecl v => (renameBinder v.type).map fun ty => { k with decl := .opaqueDecl { v with type := ty } }
    | _ => none
  match renamed with
  | some k => (entryChecks E k).countP (·.2.isSome)
  | none => 0

def showFirst (xs : Array Name) (k : Nat := 5) : String :=
  let ss := (xs.qsort (·.toString < ·.toString)).toList.take k |>.map toString
  if xs.size > k then s!"{ss} ..." else s!"{ss}"

def report (log : Array KDecl) (E : Env) : IO UInt32 := do
  let mut seen : Std.HashSet Name := {}
  let mut dup : Array Name := #[]
  let mut bad : Array Name := #[]
  let mut why : Array String := #[]
  let mut nNames := 0
  let mut nQuot := 0
  for k in log do
    if let .quotDecl := k.decl then nQuot := nQuot + 1
    for (n, r) in entryChecks E k do
      nNames := nNames + 1
      if seen.contains n then dup := dup.push n
      seen := seen.insert n
      if let some w := r then
        bad := bad.push n
        if why.size < 5 then why := why.push s!"{n}: {w}"
  let undeclared := E.fold (init := #[]) fun acc n _ => if seen.contains n then acc else acc.push n
  let quotE := undeclared.filter fun n => match E[n]? with | some (.quotInfo _) => true | _ => false
  let extra := undeclared.filter fun n => match E[n]? with | some (.quotInfo _) => false | _ => true
  IO.println s!"LINK log {log.size} entries declaring {nNames} names; R's map {E.size} constants"
  IO.println s!"LINK duplicate names {dup.size} {showFirst dup}; differ {bad.size} {showFirst bad} {why.toList}"
  IO.println s!"LINK map names no entry declares: {quotE.size} quotInfo {showFirst quotE}, {extra.size} other {showFirst extra}; log quotDecl entries {nQuot}"
  let ok := dup.isEmpty && bad.isEmpty && extra.isEmpty && quotE.size == nQuot
  return (if ok then 0 else 1)

end Sgcheck.U.Link
