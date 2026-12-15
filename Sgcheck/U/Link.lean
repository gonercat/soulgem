import Sgcheck.Decode
import Policy.Defs

/-!
# The two-parser link

The checker's verdict speaks of the log the decoder folds from an export's lines
(`Sgcheck.decodeLine`); the exclusions and the policy count speak of the map R's parser builds from
the same lines (`LeanExport.parseStream`, the official checker's own parse). The composed claim
needs the two to describe one environment, in everything the official checker sends to the kernel.
This module checks that in the claim binary's run, over the whole export.

What it compares, per log entry, is what Replay builds from the map (src/Lean/Replay.lean `replayConstant`, vendored
in Policy/ReplayVendored.lean): a definition, theorem, opaque or axiom is sent as its `ConstantInfo`'s value, so every
field of it is compared; an inductive block is sent as `inductDecl lps nparams types`, built from the members' `all`,
types and constructors, so each member's level names, parameter count, unsafety, `all`, type and constructor list, and
each constructor's level names, type, inductive, parameter count and unsafety are compared; the recursors the record
carries are compared with the map's in every field the record has (name, level names, type, rules). Expressions are
compared by `Expr.equal`, which also compares binder names and binder annotations (`==` is
`Expr.eqv`, which ignores both), so every field of every expression is compared. A quotient record has no name in the log: each is one `quotDecl`, and the map's names that no
entry declares must be exactly its `quotInfo` entries, as many as the log's `quotDecl`s. Every other name is declared by exactly one
entry, on each side.

Two controls run first: two entries with their types swapped must read two differences, so a comparison that reads
nothing cannot pass, and one entry with its outermost binder renamed must read one, so a comparison blind to binder
names cannot pass.
-/

namespace Sgcheck.U.Link
open Lean Soulgem.SpecK

abbrev Env := Std.HashMap Name ConstantInfo

/-- One check: the name, and `none` when `E`'s entry agrees, else what differs. -/
abbrev Check := Name × Option String

def fieldCheck (n : Name) (ok : Bool) (what : String) : Check := (n, if ok then none else some what)

/-- Recursor rules equal field by field, right-hand sides by `Expr.equal`. -/
def rulesEqual (a b : List (Name × Nat × Expr)) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) => x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.equal y.2.2

/-- The checks of one log entry against the map. -/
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

/-- The control: the first two log entries that declare one axiom, definition, theorem or opaque each, with their
types swapped, give two differences unless the types are equal. -/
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

/-- `e` with its outermost binder renamed, if it starts with one. -/
def renameBinder : Expr → Option Expr
  | .forallE n t b bi => some (.forallE (.str n "ctl") t b bi)
  | .lam n t b bi => some (.lam (.str n "ctl") t b bi)
  | _ => none

/-- The binder control: the first axiom, definition, theorem or opaque whose type starts with a
binder, with that binder renamed, gives one difference. `Expr.eqv` (`==`) would read 0, so this shows the comparison
sees binder names. -/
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

/-- The link over a whole log, printed; 0 when the two parses agree and the control fires, 1 otherwise. -/
def report (log : Array KDecl) (E : Env) (plant : Bool := false) : IO UInt32 := do
  let ctl := control E log
  IO.println s!"LINK control: two swapped types read {ctl} differences (expect 2)"
  let ctlB := controlBinder E log
  IO.println s!"LINK control: a renamed binder reads {ctlB} differences (expect 1)"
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
  if plant then bad := bad.push `planted.link
  let undeclared := E.fold (init := #[]) fun acc n _ => if seen.contains n then acc else acc.push n
  let quotE := undeclared.filter fun n => match E[n]? with | some (.quotInfo _) => true | _ => false
  let extra := undeclared.filter fun n => match E[n]? with | some (.quotInfo _) => false | _ => true
  IO.println s!"LINK log {log.size} entries declaring {nNames} names; R's map {E.size} constants"
  IO.println s!"LINK duplicate names {dup.size} {showFirst dup}; differ {bad.size} {showFirst bad} {why.toList}"
  IO.println s!"LINK map names no entry declares: {quotE.size} quotInfo {showFirst quotE}, {extra.size} other {showFirst extra}; log quotDecl entries {nQuot}"
  let ok := ctl == 2 && ctlB == 1 && dup.isEmpty && bad.isEmpty && extra.isEmpty && quotE.size == nQuot
  return (if ok then 0 else 1)

end Sgcheck.U.Link
