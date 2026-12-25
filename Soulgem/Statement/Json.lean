module

/-! JSON (RFC 8259) without fractions and exponents, which the export format does not use. -/

@[expose] public section

namespace Soulgem

inductive Json
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))

namespace Json

def ws (s : List Char) : List Char := s.dropWhile (· ∈ [' ', '\t', '\n', '\r'])

def decimal (ds : List Char) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0

def natural : List Char → Option (Nat × List Char)
  | '0' :: s => some (0, s)
  | s => match s.takeWhile Char.isDigit with
    | [] => none
    | ds => some (decimal ds, s.dropWhile Char.isDigit)

def number : List Char → Option (Int × List Char)
  | '-' :: s => (natural s).map fun (n, s) => (-n, s)
  | s => (natural s).map fun (n, s) => (n, s)

def hexDigit (c : Char) : Option Nat := "0123456789abcdef".toList.idxOf? c

def hex4 (a b c d : Char) : Option Nat :=
  [a, b, c, d].foldlM (fun n x => (hexDigit x.toLower).map (16 * n + ·)) 0

def escape : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some '\x08'
  | 'f' => some '\x0c'
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

def string : List Char → Option (List Char × List Char)
  | '"' :: s => some ([], s)
  | '\\' :: 'u' :: a :: b :: c :: d :: s => do
    let n ← hex4 a b c d
    if n.IsValidChar then
      let (cs, s) ← string s
      return (Char.ofNat n :: cs, s)
    else match s with
      | '\\' :: 'u' :: a :: b :: c :: d :: s =>
        let m ← hex4 a b c d
        if n < 0xDC00 ∧ 0xDC00 ≤ m ∧ m < 0xE000 then
          let (cs, s) ← string s
          return (Char.ofNat (0x10000 + (n - 0xD800) * 0x400 + (m - 0xDC00)) :: cs, s)
        else none
      | _ => none
  | '\\' :: e :: s => do
    let c ← escape e
    let (cs, s) ← string s
    return (c :: cs, s)
  | c :: s => do
    let (cs, s) ← string s
    if 0x20 ≤ c.toNat then return (c :: cs, s) else none
  | [] => none

mutual

def value : List Char → Option (Json × List Char)
  | 'n' :: 'u' :: 'l' :: 'l' :: s => some (.null, s)
  | 't' :: 'r' :: 'u' :: 'e' :: s => some (.bool true, s)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: s => some (.bool false, s)
  | '"' :: s => do
    let (cs, s) ← string s
    return (.str (.ofList cs), s)
  | '[' :: s => match ws s with
    | ']' :: s => some (.arr [], s)
    | s => do
      let (xs, s) ← elements s
      return (.arr xs, s)
  | '{' :: s => match ws s with
    | '}' :: s => some (.obj [], s)
    | s => do
      let (kvs, s) ← members s
      return (.obj kvs, s)
  | s => do
    let (n, s) ← number s
    return (.num n, s)
partial_fixpoint

def elements (s : List Char) : Option (List Json × List Char) := do
  let (x, s) ← value s
  match ws s with
  | ']' :: s => return ([x], s)
  | ',' :: s =>
    let (xs, s) ← elements (ws s)
    return (x :: xs, s)
  | _ => none
partial_fixpoint

def members (s : List Char) : Option (List (String × Json) × List Char) := do
  let '"' :: s := s | none
  let (k, s) ← string s
  let ':' :: s := ws s | none
  let (v, s) ← value (ws s)
  match ws s with
  | '}' :: s => return ([(.ofList k, v)], s)
  | ',' :: s =>
    let (kvs, s) ← members (ws s)
    return ((.ofList k, v) :: kvs, s)
  | _ => none
partial_fixpoint

end

def parse (s : List Char) : Option Json := do
  let (v, s) ← value (ws s)
  match ws s with
  | [] => return v
  | _ => none

def nat? : Json → Option Nat
  | .num (.ofNat n) => some n
  | _ => none

def bool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def str? : Json → Option String
  | .str s => some s
  | _ => none

def list? {α : Type} (item : Json → Option α) : Json → Option (List α)
  | .arr xs => xs.mapM item
  | _ => none

def fields (keys : List String) : Json → Option (List Json)
  | .obj kvs => if kvs.length = keys.length then keys.mapM (kvs.lookup ·) else none
  | _ => none

end Json

end Soulgem
