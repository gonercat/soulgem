import Soulgem.SpecK.Defs
import Sgcheck.U.Src
import Lean.Data.Json.Parser
/-!
# The export decoder

One decoder for lean4export 3.1.0 ndjson, pure, and the same function in the theorem and in the binary: the
statement `checkLines_sound` names `decodeLines`, and `sgcheck` folds `decodeLine` over the file's lines as they are
read, the fold `decodeLines` is defined by. One line is one record: a name, a level or an expression gets the next
index of its table, and a declaration record is one log entry (`KDecl`), in file order. An inductive record is one
entry with its types, constructors and the recursors the kernel generated; each of the four quotient records is one
`quotDecl` entry.

The decoder decides nothing about admission: an unsafe or partial record decodes as what it is, and the checker refuses
it (no `AdmitsK` step takes one; lean4export 3.1.0 writes none). A record it does not
know, an index out of order or a reference to an index not yet defined is an error naming the line.
-/

namespace Sgcheck
open Lean Soulgem.SpecK

/-- The decoder's state: the three tables, the entries so far, the line count and whether the header was read. -/
structure Dec where
  names : Array Name := #[.anonymous]
  levels : Array Level := #[.zero]
  exprs : Array Expr := #[]
  /-- Record `i`'s constructor over child record ids, so `snodes[i].denote exprs = exprs[i]` by construction: the
  untyped checker's source store (`U.SStore`). The theorem reads only `out`. -/
  snodes : Array U.SNode := #[]
  out : Array KDecl := #[]
  /-- Per entry of `out`, the expression ids its record names in read order (a definition, theorem or opaque: type
  then value; an axiom: its type). -/
  eids : Array (Array Nat) := #[]
  cur : Array Nat := #[]
  line : Nat := 0
  header : Bool := false

abbrev DM := StateT Dec (Except String)

namespace Rd

def nat (j : Json) (k : String) : DM Nat := match j.getObjValAs? Nat k with
  | .ok n => pure n | .error e => throw s!"{k}: {e}"
def bool (j : Json) (k : String) : DM Bool := match j.getObjValAs? Bool k with
  | .ok b => pure b | .error e => throw s!"{k}: {e}"
def at! {α} [Inhabited α] (a : Array α) (i : Nat) (what : String) : DM α :=
  if h : i < a.size then pure a[i] else throw s!"{what} {i} not yet defined"
def name (j : Json) (k : String) : DM Name := do at! (← get).names (← nat j k) "name"
def expr (j : Json) (k : String) : DM Expr := do at! (← get).exprs (← nat j k) "expr"
/-- An expression field: its record id and the expression the table holds there. -/
def eid (j : Json) (k : String) : DM (Nat × Expr) := do
  let i ← nat j k
  return (i, ← at! (← get).exprs i "expr")
def idxs (j : Json) (k : String) : DM (List Nat) := match j.getObjValAs? (Array Nat) k with
  | .ok a => pure a.toList | .error _ => throw s!"{k}: not an index array"
def names (j : Json) (k : String) : DM (List Name) := do
  let t ← get; (← idxs j k).mapM fun i => at! t.names i "name"
def levelsOf (j : Json) (k : String) : DM (List Level) := do
  let t ← get; (← idxs j k).mapM fun i => at! t.levels i "level"

def binfo : String → DM BinderInfo
  | "default" => pure .default | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit | "instImplicit" => pure .instImplicit
  | s => throw s!"binderInfo {s}"

def binderI (j : Json) : DM (Name × (Nat × Expr) × (Nat × Expr) × BinderInfo) := do
  let n ← name j "name"; let t ← eid j "type"; let b ← eid j "body"
  let i ← binfo ((j.getObjValAs? String "binderInfo").toOption.getD "")
  return (n, t, b, i)

/-- Run `m`, then put the expression tables back as they were: `m` never changes them, and the soundness proof
(`DecInv`) then needs no reading of `m`. -/
def frozen {α : Type} (m : DM α) : DM α := do
  let s0 ← get
  let a ← m
  modify fun t => { t with exprs := s0.exprs, snodes := s0.snodes }
  return a

/-- An expression record: the `Expr` and its node over child ids (the ids `expr` has just checked defined). -/
def exprOf (j : Json) : DM (Expr × U.SNode) := do
  if let .ok v := j.getObjValAs? Nat "bvar" then return (.bvar v, .bvar v)
  if let .ok v := j.getObjValAs? Nat "sort" then
    let u ← at! (← get).levels v "level"; return (.sort u, .sort u)
  if let .ok s := j.getObjValAs? String "natVal" then
    let some n := s.toNat? | throw s!"natVal {s}"
    return (.lit (.natVal n), .lit (.natVal n))
  if let .ok s := j.getObjValAs? String "strVal" then return (.lit (.strVal s), .lit (.strVal s))
  if let .ok c := j.getObjVal? "const" then
    let (n, us) := ((← name c "name"), (← levelsOf c "us")); return (.const n us, .const n us)
  if let .ok a := j.getObjVal? "app" then
    let (f, ef) ← eid a "fn"; let (g, eg) ← eid a "arg"
    return (.app ef eg, .app f g)
  if let .ok b := j.getObjVal? "lam" then
    let (n, (it, t), (ib, body), i) ← binderI b; return (.lam n t body i, .lam n it ib i)
  if let .ok b := j.getObjVal? "forallE" then
    let (n, (it, t), (ib, body), i) ← binderI b; return (.forallE n t body i, .pi n it ib i)
  if let .ok l := j.getObjVal? "letE" then
    let (n, nd) := ((← name l "name"), (← bool l "nondep"))
    let (it, ty) ← eid l "type"; let (iv, v) ← eid l "value"; let (ib, b) ← eid l "body"
    return (.letE n ty v b nd, .letE n it iv ib nd)
  if let .ok p := j.getObjVal? "proj" then
    let (S, i) := ((← name p "typeName"), (← nat p "idx"))
    let (is, e) ← eid p "struct"
    return (.proj S i e, .proj S i is)
  throw s!"unknown expression record"

/-- A declaration's expression field: the expression, its id recorded in `cur` (`Dec.eids`). -/
def exprD (j : Json) (k : String) : DM Expr := do
  let i ← nat j k
  modify fun t => { t with cur := t.cur.push i }
  at! (← get).exprs i "expr"

/-- The two indices of a two-element index array field (no other length, no other field type). -/
def pairOf? (j : Json) (k : String) : Option (Nat × Nat) :=
  match j.getObjValAs? (Array Nat) k with
  | .ok a => if h : a.size = 2 then some (a[0], a[1]) else none
  | .error _ => none

def levelOf (j : Json) : DM Level := do
  let t ← get
  if let .ok v := j.getObjValAs? Nat "succ" then return .succ (← at! t.levels v "level")
  if let some (a, b) := pairOf? j "max" then
    return .max (← at! t.levels a "level") (← at! t.levels b "level")
  if let some (a, b) := pairOf? j "imax" then
    return .imax (← at! t.levels a "level") (← at! t.levels b "level")
  if let .ok v := j.getObjValAs? Nat "param" then return .param (← at! t.names v "name")
  throw s!"unknown level record"

def nameOf (j : Json) : DM Name := do
  if let .ok s := j.getObjVal? "str" then
    return .str (← name s "pre") ((s.getObjValAs? String "str").toOption.getD "")
  if let .ok s := j.getObjVal? "num" then return .num (← name s "pre") (← nat s "i")
  throw s!"unknown name record"

def cval (d : Json) : DM ConstantVal := do
  return { name := (← name d "name"), levelParams := (← names d "levelParams"), type := (← exprD d "type") }

def arr (d : Json) (k : String) : DM (Array Json) := match d.getObjValAs? (Array Json) k with
  | .ok a => pure a | .error e => throw s!"{k}: {e}"

/-- An inductive record: its types with their constructors (each type's `ctors` order), and its recursors. Every
constructor of the record must belong to a type of it, and every type must name the record's types as `all`. -/
def inductive_ (d : Json) : DM KDecl := do
  let ctor (c : Json) : DM (Name × Expr) := do return ((← name c "name"), (← expr c "type"))
  let ctors ← (← arr d "ctors").mapM ctor
  let tys ← (← arr d "types").toList.mapM fun t => do
    let b ← cval t
    let cs ← (← names t "ctors").mapM fun c => match ctors.find? (·.1 == c) with
      | some (_, ty) => pure (⟨c, ty⟩ : Constructor)
      | none => throw s!"inductive {b.name}: constructor {c} absent from the record"
    return (b, (← nat t "numParams"), (← bool t "isUnsafe"), (← names t "all"), (⟨b.name, b.type, cs⟩ : InductiveType))
  let (b0, nps, uns, all0, _) :: _ := tys | throw "inductive record with no type"
  unless all0 == tys.map (·.1.name) do throw s!"inductive {b0.name}: all {all0} differs from the record's types"
  unless (tys.flatMap (·.2.2.2.2.ctors)).length == ctors.size do
    throw s!"inductive {b0.name}: a constructor of no type in the record"
  let recs ← (← arr d "recs").toList.mapM fun r => do
    let rule (x : Json) : DM (Name × Nat × Expr) := do
      return ((← name x "ctor"), (← nat x "nfields"), (← expr x "rhs"))
    let rules ← (← arr r "rules").toList.mapM rule
    let b ← cval r
    return (⟨b.name, b.levelParams, b.type, rules⟩ : KRec)
  return ⟨.inductDecl b0.levelParams nps (tys.map (·.2.2.2.2)) uns, recs⟩

def hintsOf (d : Json) : DM ReducibilityHints := match d.getObjVal? "hints" with
  | .ok (.str "abbrev") => pure .abbrev
  | .ok (.str "opaque") => pure .opaque
  | .ok h => do pure (.regular (UInt32.ofNat (← nat h "regular")))
  | .error e => throw e

def declOf (j : Json) : DM KDecl := do
  if let .ok d := j.getObjVal? "def" then
    let safety ← match d.getObjValAs? String "safety" with
      | .ok "safe" => pure DefinitionSafety.safe | .ok "unsafe" => pure .unsafe
      | .ok "partial" => pure .partial | _ => throw "safety"
    let (cv, value, hints, all) := ((← cval d), (← exprD d "value"), (← hintsOf d), (← names d "all"))
    return ⟨.defnDecl { toConstantVal := cv, value, hints, safety, all }, []⟩
  if let .ok d := j.getObjVal? "thm" then
    return ⟨.thmDecl { toConstantVal := (← cval d), value := (← exprD d "value"), all := (← names d "all") }, []⟩
  if let .ok d := j.getObjVal? "opaque" then
    let (cv, value, isUnsafe, all) := ((← cval d), (← exprD d "value"), (← bool d "isUnsafe"), (← names d "all"))
    return ⟨.opaqueDecl { toConstantVal := cv, value, isUnsafe, all }, []⟩
  if let .ok d := j.getObjVal? "axiom" then
    return ⟨.axiomDecl { toConstantVal := (← cval d), isUnsafe := (← bool d "isUnsafe") }, []⟩
  if let .ok _ := j.getObjVal? "quot" then return ⟨.quotDecl, []⟩
  if let .ok d := j.getObjVal? "inductive" then return ← inductive_ d
  throw s!"unknown record"

/-- One parsed line. Tables are append-only and each table record carries its own index, which must be the next. -/
def record (j : Json) : DM Unit := do
  let ix (k : String) := (j.getObjValAs? Nat k).toOption
  if let some i := ix "in" then
    let n ← frozen (nameOf j)
    unless i == (← get).names.size do throw s!"name index {i} out of order"
    modify fun t => { t with names := t.names.push n }
  else if let some i := ix "il" then
    let l ← frozen (levelOf j)
    unless i == (← get).levels.size do throw s!"level index {i} out of order"
    modify fun t => { t with levels := t.levels.push l }
  else if let some i := ix "ie" then
    let (e, x) ← exprOf j
    unless i == (← get).exprs.size do throw s!"expr index {i} out of order"
    modify fun t => { t with exprs := t.exprs.push e, snodes := t.snodes.push x }
  else if let .ok m := j.getObjVal? "meta" then
    let fv := (m.getObjVal? "format").toOption.bind (·.getObjValAs? String "version" |>.toOption)
    unless fv == some "3.1.0" do throw s!"export format {fv}: only 3.1.0 is read"
    if (← get).header then throw "a second header"
    modify fun t => { t with header := true }
  else
    unless (← get).header do throw "a declaration before the header"
    modify fun t => { t with cur := #[] }; let e ← frozen (declOf j)
    modify fun t => { t with out := t.out.push e, eids := t.eids.push t.cur }

end Rd

/-- One line of the export, the step of the fold. An error names the line (1-based). -/
def decodeLine (s : Dec) (l : String) : Except String Dec :=
  let s := { s with line := s.line + 1 }
  match Json.parse l with
  | .error e => .error s!"line {s.line}: {e}"
  | .ok j => match (Rd.record j).run s with
    | .ok ((), s') => .ok s'
    | .error e => .error s!"line {s.line}: {e}"

/-- The log a list of lines decodes to: the fold of `decodeLine`, and a header must have been read. -/
def decodeLines (ls : List String) : Except String (List KDecl) := do
  let s ← ls.foldlM decodeLine {}
  unless s.header do throw "no header line"
  return s.out.toList

/-- Fold `decodeLine` over the file's lines as they are read: the same fold as `decodeLines` on the file's lines
(each line without its `\n`; no line after the last `\n`). -/
def decodeFile (path : System.FilePath) : IO Dec := do
  let h ← IO.FS.Handle.mk path .read
  let mut s : Dec := {}
  repeat
    let l ← h.getLine
    if l.isEmpty then break
    let l := if l.back == '\n' then l.dropEnd 1 |>.toString else l
    match decodeLine s l with
    | .ok s' => s := s'
    | .error e => throw (IO.userError e)
  unless s.header do throw (IO.userError "no header line")
  return s

end Sgcheck
