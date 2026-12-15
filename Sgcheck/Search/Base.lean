import Soulgem.SpecK.NatOps.NumFams
import Examples.Checker.CheckWFConv
/-!
# What the ported search reads (soulgem Gen/Eqns.lean and Gen/Oracle.lean, the parts not tied to `Environment`)

Untrusted, like the search: every certificate it proposes is checked by `NatOps.Conv`.
-/

namespace Sgcheck.Search
open Lean Lean4Lean Soulgem.SpecK.NatOps

/-- Whether a term's tree has more than `n` nodes, counting at most `n + 1` of them. -/
def sizeOver (n : Nat) (e : VExpr) : Bool := go e (n + 1) == 0
where go : VExpr → Nat → Nat
  | _, 0 => 0
  | .app f a, k | .lam f a, k | .forallE f a, k => go a (go f (k - 1))
  | _, k => k - 1

/-- A recursor's shape for ι: binders before the indices, index count, and per rule the
constructor with its parameter and field counts. -/
structure RecShape where
  nPre : Nat
  ni : Nat
  rules : List (Name × Nat × Nat)
  /-- K-like (the kernel's `k` flag): a major premise whose indices agree is the constructor. -/
  k : Bool := false

/-- The log's declarations by name, as the kernel's `ConstantInfo` (built from the decoded log by the driver). -/
structure KEnv where
  m : Std.HashMap Name ConstantInfo := {}

def KEnv.find? (env : KEnv) (n : Name) : Option ConstantInfo := env.m[n]?

end Sgcheck.Search

namespace Sgcheck.Search
/-- The name an iota rule is stored under in the search's `ds` (not a constant of the environment; GenItem17's). -/
def iotaName (rec : Lean.Name) (q : Nat) : Lean.Name := .num (.str rec "_iota") q
/-- The name a structure-eta rule is stored under in `ds` (soulgem Checker/Fold.lean's). -/
def etaKey (mk : Lean.Name) : Lean.Name := mk.str "_eta"
end Sgcheck.Search
