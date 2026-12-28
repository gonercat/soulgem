module

@[expose] public section

namespace Soulgem

abbrev Bytes := List UInt8

/-- A name is a list of components: `«a.b»` and `a.b` differ. -/
abbrev Name := Lean.Name

/-- The literals of the export format, under the keys `natVal`, `strVal` and `byteArrayVal`. -/
inductive Literal
  | nat (n : Nat)
  | str (s : String)
  | bytes (b : List UInt8)

inductive RawLevel
  | zero
  | succ (a : RawLevel)
  | max (a b : RawLevel)
  | imax (a b : RawLevel)
  | param (u : Name)

/-- `atom k A`: the free variable `k` of type `A`. -/
inductive Tree
  | atom (k : Nat) (type : Tree)
  | bvar (i : Nat)
  | sort (l : RawLevel)
  | const (c : Name) (ls : List RawLevel)
  | app (f a : Tree)
  | lam (type body : Tree)
  | pi (type body : Tree)
  | letE (type value body : Tree)
  | proj (S : Name) (i : Nat) (e : Tree)
  | lit (l : Literal)

end Soulgem
