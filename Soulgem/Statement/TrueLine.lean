module

public import Soulgem.Statement.Sentence

@[expose] public section

namespace Soulgem

abbrev Word := List Char

def word (s : String) : Word := s.toList

def varWord (level : Nat) : Word := 'x' :: level.repr.toList

def Ty.words : Ty → List Word
  | prop => [word "Prop"]
  | nat => [word "Nat"]
  | fn a b => word "(" :: (a.words ++ word "->" :: (b.words ++ [word ")"]))

def Op.word : {a : Ty} → Op a → Word
  | _, add => Soulgem.word "+"
  | _, sub => Soulgem.word "monus"
  | _, mul => Soulgem.word "*"
  | _, div => Soulgem.word "div"
  | _, mod => Soulgem.word "mod"
  | _, pow => Soulgem.word "^"
  | _, gcd => Soulgem.word "gcd"
  | _, le => Soulgem.word "<="
  | _, lt => Soulgem.word "<"
  | _, dvd => Soulgem.word "divides"
  | _, prime => Soulgem.word "prime"
  | _, and => Soulgem.word "and"
  | _, or => Soulgem.word "or"

def Tm.numeral {W : Ty → Type} {Γ : List Ty} {a : Ty} : Tm W Γ a → Option Nat
  | .zero => some 0
  | .succ n => n.numeral.map (· + 1)
  | _ => none

def Ty.equals : Ty → Word
  | prop => word "<->"
  | _ => word "="

def bracket (operand : Bool) (ws : List Word) : List Word :=
  if operand then word "(" :: (ws ++ [word ")"]) else ws

def Tm.words : {Γ : List Ty} → {a : Ty} → (operand : Bool) → Tm Op Γ a → List Word
  | Γ, _, _, .var v => [varWord (Γ.length - 1 - v.index)]
  | _, _, _, .app f x => word "(" :: (f.words true ++ word "$" :: (x.words true ++ [word ")"]))
  | Γ, _, i, .lam (a := a) t =>
    bracket i (word "fun" :: varWord Γ.length :: word ":" :: (a.words ++ word "=>" :: t.words Bool.false))
  | _, _, _, .zero => [word "0"]
  | _, _, _, .succ n => match n.numeral with
    | some k => [(k + 1).repr.toList]
    | none => word "(" :: word "succ" :: (n.words true ++ [word ")"])
  | _, _, _, .natRec z s n =>
    word "(" :: word "rec" :: (z.words true ++ (s.words true ++ (n.words true ++ [word ")"])))
  | _, _, _, .false => [word "False"]
  | _, _, _, .eq (a := a) x y => word "(" :: (x.words true ++ a.equals :: (y.words true ++ [word ")"]))
  | _, _, _, .not p => word "not" :: p.words true
  | _, _, _, .imp p q => word "(" :: (p.words true ++ word "->" :: (q.words true ++ [word ")"]))
  | Γ, _, i, .all a p =>
    bracket i (word "forall" :: varWord Γ.length :: word ":" :: (a.words ++ word "," :: p.words Bool.false))
  | Γ, _, i, .ex a p =>
    bracket i (word "exists" :: varWord Γ.length :: word ":" :: (a.words ++ word "," :: p.words Bool.false))
  | _, _, _, .un o x => o.word :: x.words true
  | _, _, _, .bin o x y => word "(" :: (x.words true ++ o.word :: (y.words true ++ [word ")"]))

def spaced (ws : List Word) : Word := ws.flatMap fun w => w ++ [' ']

/-- The `;` at the end stands nowhere else in the line, so a line that was cut does not have it. -/
def trueText (φ : Sentence) : Word := spaced (word "TRUE" :: φ.words false) ++ [';']

def byte (c : Char) : UInt8 := UInt8.ofNat c.toNat

def trueLine (φ : Sentence) : List UInt8 := (trueText φ).map byte

end Soulgem
