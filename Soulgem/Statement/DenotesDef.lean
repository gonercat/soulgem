module

public import Soulgem.Statement.Format

@[expose] public section

namespace Soulgem.Short

def Blank (w : List Char) : Prop := ∀ c ∈ w, c ∈ [' ', '\t', '\n', '\r']

/-- The text between the quotes, and its characters. One above U+FFFF may be escaped as a surrogate pair. -/
inductive Chars : List Char → List Char → Prop
  | nil : Chars [] []
  | plain {c s cs} : 0x20 ≤ c.toNat → c ∉ ['"', '\\'] → Chars s cs → Chars (c :: s) (c :: cs)
  | short {e c s cs} : Json.escape e = some c → Chars s cs → Chars ('\\' :: e :: s) (c :: cs)
  | hex {a b c d n s cs} : Json.hex4 a b c d = some n → n.IsValidChar → Chars s cs →
      Chars ('\\' :: 'u' :: a :: b :: c :: d :: s) (Char.ofNat n :: cs)
  | pair {a b c d a' b' c' d' h l s cs} : Json.hex4 a b c d = some (0xD800 + h) → h < 0x400 →
      Json.hex4 a' b' c' d' = some (0xDC00 + l) → l < 0x400 → Chars s cs →
      Chars ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: a' :: b' :: c' :: d' :: s)
        (Char.ofNat (0x10000 + h * 0x400 + l) :: cs)

/-- `s` is a text of `j`: RFC 8259, integers only, with white space around any value or key. -/
inductive Spells : Json → List Char → Prop
  | null : Spells .null "null".toList
  | true : Spells (.bool true) "true".toList
  | false : Spells (.bool false) "false".toList
  | num (n : Int) : Spells (.num n) n.repr.toList
  | negZero : Spells (.num 0) "-0".toList
  | str {cs s} : Chars s cs → Spells (.str (.ofList cs)) ('"' :: s ++ ['"'])
  | arr {xs : List (Json × List Char)} {w} : (∀ x ∈ xs, Spells x.1 x.2) → Blank w →
      Spells (.arr (xs.map (·.1))) ('[' :: w ++ [','].intercalate (xs.map (·.2)) ++ [']'])
  | obj {xs : List ((String × List Char) × (Json × List Char))} {w} :
      (∀ x ∈ xs, Spells (.str x.1.1) x.1.2) → (∀ x ∈ xs, Spells x.2.1 x.2.2) → Blank w →
      Spells (.obj (xs.map fun x => (x.1.1, x.2.1)))
        ('{' :: w ++ [','].intercalate (xs.map fun x => x.1.2 ++ ':' :: x.2.2) ++ ['}'])
  | pad {j s w w'} : Blank w → Spells j s → Blank w' → Spells j (w ++ s ++ w')

/-- `read`, if the object has `n` members. A reader that finds `n` different keys has read them all. -/
def record {α : Type} (n : Nat) (read : Option α) : Json → Option α
  | .obj kvs => if kvs.length = n then read else none
  | _ => none

def get {α : Type} (v : Json) (key : String) (item : Json → Option α) : Option α :=
  match v with
  | .obj kvs => (kvs.lookup key).bind item
  | _ => none

variable (σ : State)

def names (j : Json) : Option (List Name) := j.list? σ.name

def readName (kind : String) (v : Json) : Option Name :=
  match kind with
  | "str" => record 2 (do return .str (← get v "pre" σ.name) (← get v "str" Json.str?)) v
  | "num" => record 2 (do return .num (← get v "pre" σ.name) (← get v "i" Json.nat?)) v
  | _ => none

def readBinder (v : Json) : Option (Tree × Tree) := record 4 (do
    let _ ← get v "name" σ.name
    let info ← get v "binderInfo" Json.str?
    guard (info ∈ ["default", "implicit", "strictImplicit", "instImplicit"])
    return (← get v "type" σ.term, ← get v "body" σ.term)) v

def readTerm (kind : String) (v : Json) : Option Tree :=
  match kind with
  | "bvar" => return .bvar (← v.nat?)
  | "sort" => return .sort (← σ.level v)
  | "const" => record 2 (do
      return .const (← get v "name" σ.name) (← get v "us" (·.list? σ.level))) v
  | "app" => record 2 (do return .app (← get v "fn" σ.term) (← get v "arg" σ.term)) v
  | "lam" => (readBinder σ v).map fun (type, body) => .lam type body
  | "forallE" => (readBinder σ v).map fun (type, body) => .pi type body
  | "letE" => record 5 (do
      let _ ← get v "name" σ.name
      let _ ← get v "nondep" Json.bool?
      return .letE (← get v "type" σ.term) (← get v "value" σ.term) (← get v "body" σ.term)) v
  | "proj" => record 3 (do
      return .proj (← get v "typeName" σ.name) (← get v "idx" Json.nat?) (← get v "struct" σ.term)) v
  | "natVal" => do
      let s := (← v.str?).toList
      guard (s ≠ [] ∧ s.all Char.isDigit)
      return .lit (.nat (Nat.ofDigitChars 10 s 0))
  | "strVal" => return .lit (.str (← v.str?))
  | "byteArrayVal" => return .lit (.bytes (← State.readHex (← v.str?).toList))
  | "mdata" => record 2 (do
      let .obj _ ← get v "data" some | none
      get v "expr" σ.term) v
  | _ => none

def readConst (v : Json) : Option Const :=
  return ⟨← get v "name" σ.name, ← get v "levelParams" (names σ), ← get v "type" σ.term⟩

def readFlags (v : Json) : Option Flags :=
  let flag key := get v key Json.bool?
  record 11 (do return .v310 (← flag "isReflexive")) v <|>
  record 15 (do
    return .v320 (← flag "isImpredicative") (← flag "isK") (← flag "hasProjections")
      (← flag "hasEta") (← flag "hasLargeElim")) v

def readIndType (v : Json) : Option IndType :=
  return { toConst := ← readConst σ v, nparams := ← get v "numParams" Json.nat?,
           nindices := ← get v "numIndices" Json.nat?, all := ← get v "all" (names σ),
           ctors := ← get v "ctors" (names σ), nnested := ← get v "numNested" Json.nat?,
           isRec := ← get v "isRec" Json.bool?, isUnsafe := ← get v "isUnsafe" Json.bool?,
           flags := ← readFlags v }

def readCtor (v : Json) : Option Ctor := record 8 (do
  return { toConst := ← readConst σ v, induct := ← get v "induct" σ.name, cidx := ← get v "cidx" Json.nat?,
           nparams := ← get v "numParams" Json.nat?, nfields := ← get v "numFields" Json.nat?,
           isUnsafe := ← get v "isUnsafe" Json.bool? }) v

def readRule (v : Json) : Option Rule := record 3 (do
  return ⟨← get v "ctor" σ.name, ← get v "nfields" Json.nat?, ← get v "rhs" σ.term⟩) v

def readRecursor (v : Json) : Option Recursor := record 11 (do
  return { toConst := ← readConst σ v, all := ← get v "all" (names σ),
           nparams := ← get v "numParams" Json.nat?, nindices := ← get v "numIndices" Json.nat?,
           nmotives := ← get v "numMotives" Json.nat?, nminors := ← get v "numMinors" Json.nat?,
           rules := ← get v "rules" (·.list? (readRule σ)), k := ← get v "k" Json.bool?,
           isUnsafe := ← get v "isUnsafe" Json.bool? }) v

def readDecl (kind : String) (v : Json) : Option Decl :=
  let const := readConst σ v
  let value := get v "value" σ.term
  let isUnsafe := get v "isUnsafe" Json.bool?
  let all := get v "all" (names σ)
  match kind with
  | "axiom" => record 4 (do return .axiom (← const) (← isUnsafe)) v
  | "def" => record 7 (do
      return .def (← const) (← value) (← get v "hints" State.readHints)
        (← get v "safety" State.readSafety) (← all)) v
  | "opaque" => record 6 (do return .opaque (← const) (← value) (← isUnsafe) (← all)) v
  | "thm" => record 5 (do return .thm (← const) (← value) (← all)) v
  | "quot" => record 4 (do return .quot (← const) (← get v "kind" State.readKind)) v
  | "inductive" => record 3 (do
      return .inductive (← get v "types" (·.list? (readIndType σ)))
        (← get v "ctors" (·.list? (readCtor σ))) (← get v "recs" (·.list? (readRecursor σ)))) v
  | _ => none

def define {α : Type} (table : Std.HashMap Nat α) (i : Nat) (v : Option α) : Option (Std.HashMap Nat α) :=
  if i ∈ table then none else v.map (table.insert i)

def readLine : Json → Option State
  | .obj [(kind, v)] => return { σ with decls := σ.decls.push (← readDecl σ kind v) }
  | .obj [a, b] => do
    let ((table, i), (kind, v)) := if a.1 ∈ ["in", "il", "ie"] then (a, b) else (b, a)
    match table with
    | "in" => return { σ with names := ← define σ.names (← i.nat?) (readName σ kind v) }
    | "il" => return { σ with levels := ← define σ.levels (← i.nat?) (σ.readLevel kind v) }
    | "ie" => return { σ with terms := ← define σ.terms (← i.nat?) (readTerm σ kind v) }
    | _ => none
  | _ => none

def readFile : List Json → Option File
  | .obj [("meta", .obj header)] :: ls => return ⟨header, (← ls.foldlM readLine {}).decls.toList⟩
  | _ => none

/-- The bytes are UTF-8, and each line of them is a text of the JSON value from which `f` is read. -/
def Denotes (b : Bytes) (f : File) : Prop :=
  ∃ (s : String) (ls : List (Json × List Char)), s.toByteArray.data.toList = b ∧
    lines s.toList = ls.map (·.2) ∧ (∀ l ∈ ls, Spells l.1 l.2) ∧ readFile (ls.map (·.1)) = some f

end Soulgem.Short
