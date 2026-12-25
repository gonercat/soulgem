import Soulgem.Compiler.Gen
import Lean

/-! Generated code and hints as terms, for the kernel. -/

namespace Soulgem.C

open Lean

inductive Tree
  | leaf (a : Option I)
  | node (k : Nat) (l r : Tree)

deriving instance ToExpr for Reg64, Width, R.Col, R.Exp, R.Fn, Ad, Opd, Bin, CC, I, Pl, Val, Fact, St, FnI, Tree
deriving instance ToExpr for HC
deriving instance ToExpr for H, G

end Soulgem.C
