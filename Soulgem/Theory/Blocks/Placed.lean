module

public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Typing.Basics

/-! A block of the file at its place in an environment. -/

@[expose] public noncomputable section

universe u

namespace Soulgem

def Tree.head : Tree → Tree
  | .app f _ => f.head
  | t => t

def Tree.args : Tree → List Tree
  | .app f a => f.args ++ [a]
  | _ => .nil

section

variable {Φ : Table} {pl : Place} {m : Nat}

theorem Tree.args_apps (as : List Tree) (t : Tree) : (t.apps as).args = t.args ++ as := by
  induction as generalizing t with
  | nil => simp [Tree.apps]
  | cons a as ih =>
    rw [show t.apps (a :: as) = (Tree.app t a).apps as from rfl, ih]
    simp [Tree.args]

theorem Tree.head_apps (as : List Tree) (t : Tree) : (t.apps as).head = t.head := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih => exact ih (.app t a)

end

variable {Φ : Table} {pl : Place}

end Soulgem
