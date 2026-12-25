module

public import Soulgem.Statement.Term
public import Soulgem.Statement.Json
public import Std.Data.HashMap

/-! The Lean export format, versions 3.1.0 and 3.2.0: format_ndjson.md of github.com/leanprover/lean4export.
Binder names, `binderInfo`, `nondep` and `mdata` are read and dropped. -/

@[expose] public section

namespace Soulgem

structure Const where
  name : Name
  params : List Name
  type : Tree

inductive Hints
  | opaque
  | abbrev
  | regular (height : Nat)

inductive Safety
  | «unsafe»
  | safe
  | «partial»

inductive QuotKind
  | type
  | ctor
  | lift
  | ind

inductive Flags
  | v310 (isReflexive : Bool)
  | v320 (isImpredicative isK hasProjections hasEta hasLargeElim : Bool)

structure IndType extends Const where
  nparams : Nat
  nindices : Nat
  all : List Name
  ctors : List Name
  nnested : Nat
  isRec : Bool
  isUnsafe : Bool
  flags : Flags

structure Ctor extends Const where
  induct : Name
  cidx : Nat
  nparams : Nat
  nfields : Nat
  isUnsafe : Bool

structure Rule where
  ctor : Name
  nfields : Nat
  rhs : Tree

structure Recursor extends Const where
  all : List Name
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  rules : List Rule
  k : Bool
  isUnsafe : Bool

inductive Decl
  | axiom (c : Const) (isUnsafe : Bool)
  | def (c : Const) (value : Tree) (hints : Hints) (safety : Safety) (all : List Name)
  | opaque (c : Const) (value : Tree) (isUnsafe : Bool) (all : List Name)
  | thm (c : Const) (value : Tree) (all : List Name)
  | quot (c : Const) (kind : QuotKind)
  | inductive (types : List IndType) (ctors : List Ctor) (recs : List Recursor)

structure File where
  header : List (String × Json)
  decls : List Decl

structure State where
  names : Std.HashMap Nat Name := {(0, .anonymous)}
  levels : Std.HashMap Nat RawLevel := {(0, .zero)}
  terms : Std.HashMap Nat Tree := {}
  decls : Array Decl := #[]

namespace State

variable (σ : State)

def name (j : Json) : Option Name := j.nat?.bind (σ.names[·]?)

def level (j : Json) : Option RawLevel := j.nat?.bind (σ.levels[·]?)

def term (j : Json) : Option Tree := j.nat?.bind (σ.terms[·]?)

def readName : String → Json → Option Name
  | "str", v => do
    let [pre, s] ← v.fields ["pre", "str"] | none
    return .str (← σ.name pre) (← s.str?)
  | "num", v => do
    let [pre, i] ← v.fields ["pre", "i"] | none
    return .num (← σ.name pre) (← i.nat?)
  | _, _ => none

def readLevel : String → Json → Option RawLevel
  | "succ", a => return .succ (← σ.level a)
  | "max", .arr [a, b] => return .max (← σ.level a) (← σ.level b)
  | "imax", .arr [a, b] => return .imax (← σ.level a) (← σ.level b)
  | "param", n => return .param (← σ.name n)
  | _, _ => none

def binderOK (name : Json) : Json → Bool
  | .str info => (σ.name name).isSome ∧
      info ∈ ["default", "implicit", "strictImplicit", "instImplicit"]
  | _ => false

def readHex : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: s => return .ofNat (16 * (← Json.hexDigit a) + (← Json.hexDigit b)) :: (← readHex s)
  | _ => none

def readTerm : String → Json → Option Tree
  | "bvar", i => return .bvar (← i.nat?)
  | "sort", l => return .sort (← σ.level l)
  | "const", v => do
    let [name, us] ← v.fields ["name", "us"] | none
    return .const (← σ.name name) (← us.list? σ.level)
  | "app", v => do
    let [fn, arg] ← v.fields ["fn", "arg"] | none
    return .app (← σ.term fn) (← σ.term arg)
  | "lam", v => do
    let [name, type, body, info] ← v.fields ["name", "type", "body", "binderInfo"] | none
    if σ.binderOK name info then return .lam (← σ.term type) (← σ.term body) else none
  | "forallE", v => do
    let [name, type, body, info] ← v.fields ["name", "type", "body", "binderInfo"] | none
    if σ.binderOK name info then return .pi (← σ.term type) (← σ.term body) else none
  | "letE", v => do
    let [name, type, value, body, nondep] ←
      v.fields ["name", "type", "value", "body", "nondep"] | none
    let _ ← σ.name name
    let _ ← nondep.bool?
    return .letE (← σ.term type) (← σ.term value) (← σ.term body)
  | "proj", v => do
    let [typeName, idx, struct] ← v.fields ["typeName", "idx", "struct"] | none
    return .proj (← σ.name typeName) (← idx.nat?) (← σ.term struct)
  | "natVal", .str s =>
    if s.toList ≠ [] ∧ s.toList.all Char.isDigit then
      some (.lit (.nat (Json.decimal s.toList)))
    else none
  | "strVal", .str s => some (.lit (.str s))
  | "byteArrayVal", .str s => return .lit (.bytes (← readHex s.toList))
  | "mdata", v => do
    let [expr, .obj _] ← v.fields ["expr", "data"] | none
    σ.term expr
  | _, _ => none

def const (name levelParams type : Json) : Option Const :=
  return ⟨← σ.name name, ← levelParams.list? σ.name, ← σ.term type⟩

def readHints : Json → Option Hints
  | .str "opaque" => some .opaque
  | .str "abbrev" => some .abbrev
  | .obj [("regular", n)] => return .regular (← n.nat?)
  | _ => none

def readSafety : Json → Option Safety
  | .str "unsafe" => some .unsafe
  | .str "safe" => some .safe
  | .str "partial" => some .partial
  | _ => none

def readKind : Json → Option QuotKind
  | .str "type" => some .type
  | .str "ctor" => some .ctor
  | .str "lift" => some .lift
  | .str "ind" => some .ind
  | _ => none

def indKeys : List String := ["name", "levelParams", "type", "numParams", "numIndices", "all",
  "ctors", "numNested", "isRec", "isUnsafe"]

def flags310 : List String := ["isReflexive"]

def flags320 : List String :=
  ["isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"]

def readFlags : List Json → Option Flags
  | [r] => return .v310 (← r.bool?)
  | [i, k, p, e, l] =>
    return .v320 (← i.bool?) (← k.bool?) (← p.bool?) (← e.bool?) (← l.bool?)
  | _ => none

def readIndType (v : Json) : Option IndType := do
  let name :: us :: type :: np :: ni :: all :: ctors :: nn :: isRec :: isUnsafe :: flags ←
    v.fields (indKeys ++ flags310) <|> v.fields (indKeys ++ flags320) | none
  return { toConst := ← σ.const name us type, nparams := ← np.nat?, nindices := ← ni.nat?,
           all := ← all.list? σ.name, ctors := ← ctors.list? σ.name, nnested := ← nn.nat?,
           isRec := ← isRec.bool?, isUnsafe := ← isUnsafe.bool?, flags := ← readFlags flags }

def readCtor (v : Json) : Option Ctor := do
  let [name, us, type, induct, cidx, np, nf, isUnsafe] ← v.fields ["name", "levelParams", "type",
    "induct", "cidx", "numParams", "numFields", "isUnsafe"] | none
  return { toConst := ← σ.const name us type, induct := ← σ.name induct, cidx := ← cidx.nat?,
           nparams := ← np.nat?, nfields := ← nf.nat?, isUnsafe := ← isUnsafe.bool? }

def readRule (v : Json) : Option Rule := do
  let [ctor, nfields, rhs] ← v.fields ["ctor", "nfields", "rhs"] | none
  return ⟨← σ.name ctor, ← nfields.nat?, ← σ.term rhs⟩

def readRecursor (v : Json) : Option Recursor := do
  let [name, us, type, all, np, ni, nmot, nmin, rules, k, isUnsafe] ← v.fields ["name",
    "levelParams", "type", "all", "numParams", "numIndices", "numMotives", "numMinors", "rules",
    "k", "isUnsafe"] | none
  return { toConst := ← σ.const name us type, all := ← all.list? σ.name, nparams := ← np.nat?,
           nindices := ← ni.nat?, nmotives := ← nmot.nat?, nminors := ← nmin.nat?,
           rules := ← rules.list? σ.readRule, k := ← k.bool?, isUnsafe := ← isUnsafe.bool? }

def readDecl : String → Json → Option Decl
  | "axiom", v => do
    let [name, us, type, isUnsafe] ← v.fields ["name", "levelParams", "type", "isUnsafe"] | none
    return .axiom (← σ.const name us type) (← isUnsafe.bool?)
  | "def", v => do
    let [name, us, type, value, hints, safety, all] ← v.fields ["name", "levelParams", "type",
      "value", "hints", "safety", "all"] | none
    return .def (← σ.const name us type) (← σ.term value) (← readHints hints) (← readSafety safety)
      (← all.list? σ.name)
  | "opaque", v => do
    let [name, us, type, value, isUnsafe, all] ← v.fields ["name", "levelParams", "type", "value",
      "isUnsafe", "all"] | none
    return .opaque (← σ.const name us type) (← σ.term value) (← isUnsafe.bool?)
      (← all.list? σ.name)
  | "thm", v => do
    let [name, us, type, value, all] ← v.fields ["name", "levelParams", "type", "value", "all"]
      | none
    return .thm (← σ.const name us type) (← σ.term value) (← all.list? σ.name)
  | "quot", v => do
    let [name, us, type, kind] ← v.fields ["name", "levelParams", "type", "kind"] | none
    return .quot (← σ.const name us type) (← readKind kind)
  | "inductive", v => do
    let [types, ctors, recs] ← v.fields ["types", "ctors", "recs"] | none
    return .inductive (← types.list? σ.readIndType) (← ctors.list? σ.readCtor)
      (← recs.list? σ.readRecursor)
  | _, _ => none

def entry (key : String) (i : Nat) (kind : String) (v : Json) : Option State :=
  match key with
  | "in" => do
    let n ← σ.readName kind v
    if i ∈ σ.names then none else some { σ with names := σ.names.insert i n }
  | "il" => do
    let l ← σ.readLevel kind v
    if i ∈ σ.levels then none else some { σ with levels := σ.levels.insert i l }
  | "ie" => do
    let t ← σ.readTerm kind v
    if i ∈ σ.terms then none else some { σ with terms := σ.terms.insert i t }
  | _ => none

def line : Json → Option State
  | .obj [(kind, v)] => do
    let d ← σ.readDecl kind v
    some { σ with decls := σ.decls.push d }
  | .obj [(k, v), (k', v')] =>
    if k ∈ ["in", "il", "ie"] then v.nat?.bind fun i => σ.entry k i k' v'
    else v'.nat?.bind fun i => σ.entry k' i k v
  | _ => none

end State

def lines : List Char → List (List Char)
  | [] => []
  | c :: s => if c = '\n' then [] :: lines s else
    match lines s with
    | [] => [[c]]
    | l :: ls => (c :: l) :: ls

def readHeader (l : List Char) : Option (List (String × Json)) :=
  match Json.parse l with
  | some (.obj [("meta", .obj header)]) => some header
  | _ => none

def State.lineText (σ : State) (l : List Char) : Option State := (Json.parse l).bind σ.line

def File.read (s : List Char) : Option File :=
  match lines s with
  | [] => none
  | l :: ls => return ⟨← readHeader l, (← ls.foldlM State.lineText {}).decls.toList⟩

def readSpec (b : Bytes) : Option File := (String.fromUTF8? ⟨b.toArray⟩).bind (File.read ·.toList)

def Denotes (b : Bytes) (f : File) : Prop := readSpec b = some f

end Soulgem
