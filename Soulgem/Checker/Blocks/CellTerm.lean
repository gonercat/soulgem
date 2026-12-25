module

public import Soulgem.Checker.Blocks.Vocab

@[expose] public section

namespace Soulgem.R.Blk

variable (T : Nat → Option Tree) (b : Nat → Nat)

def tmAt (t : Nat) : Tree := (T t).getD (.sort .zero)

def lvAt (t : Nat) : RawLevel := match T t with
  | some (.sort l) => l
  | _ => .zero

def teleAt (q k : Nat) : List (Tree × RawLevel) :=
  (List.range k).map fun i => (tmAt T (b (q + 2 * i)), lvAt T (b (q + 2 * i + 1)))

def piDom : Tree → Tree
  | .pi A _ => A
  | _ => .sort .zero

def piCod : Tree → Tree
  | .pi _ B => B
  | _ => .sort .zero

def piAt (f j : Nat) : Tree := tmAt T (b (b (f + 1) + 4 * j))

def argsOf : Nat → Tree → List Tree
  | n + 1, .app f a => argsOf n f ++ [a]
  | _, _ => []

end Soulgem.R.Blk
