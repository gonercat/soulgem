/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Checker/Frontend/Intrinsic/Translate.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
module

@[expose] public section

namespace Soulgem

abbrev Bytes := List UInt8

/-- A name is a list of components: `«a.b»` and `a.b` differ. -/
abbrev Name := Lean.Name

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
