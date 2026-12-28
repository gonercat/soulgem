module

/-! JSON (RFC 8259) without fractions and exponents. -/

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

end Json

end Soulgem
