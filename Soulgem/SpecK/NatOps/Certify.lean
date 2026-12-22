module

public import Lean4Lean.Expr
public import Soulgem.SpecK.NatOps.NatCoreData
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
public import Soulgem.SpecK.NatOps.NumCert

@[expose] public section

/-! # The pinned numeral environment (SPECK-NAT step 3b) -/

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean VExpr

noncomputable section

def natCoreEnv : VEnv where
  constants n := natCoreConsts.lookup n
  defeqs d := ∃ p ∈ natCoreDefs, p.2 = d

def NatCore (env : VEnv) : Prop :=
  (∀ p ∈ natCoreConsts, env.constants p.1 = some p.2) ∧ ∀ p ∈ natCoreDefs, env.defeqs p.2

theorem lookup_mem {α : Type} {n : Name} {c : α} :
    ∀ {l : List (Name × α)}, l.lookup n = some c → (n, c) ∈ l
  | [], h => nomatch h
  | (m, d) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hb
      have := beq_iff_eq.mp hb
      cases h; cases this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

end
end Soulgem.SpecK.NatOps
