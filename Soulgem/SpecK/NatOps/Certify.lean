import Lean4Lean.Expr
import Soulgem.SpecK.NatOps.NatCertData
import Soulgem.SpecK.NatOps.NatCoreData
/-!
# The pinned numeral environment and the structural certification

`natCoreConsts` and `natCoreDefs` are the definitional closure of `Nat.add`, `Nat.mul`, `Nat.sub`,
  `Nat.pow`,
`Nat.ble` and `Nat.beq` as Spec_K's own functions image it (generated: gen/GenPin.lean). `NatCore env` says an
environment holds those entries. `natCertTable` is a recorded run of the certificate search on exactly this environment
(gen/NatCert.lean); the kernel checks every certificate it returns. Facts hold at `natCoreEnv` and, by `Facts.mono`,
at every environment holding the pins.
-/

namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean VExpr

noncomputable section

/-- Every constant of `natCoreConsts` and every equation of `natCoreDefs`, and nothing else. -/
def natCoreEnv : VEnv where
  constants n := natCoreConsts.lookup n
  defeqs d := ∃ p ∈ natCoreDefs, p.2 = d

/-- `env` holds the pinned images and rules: one comparison per entry on K's computed environment. -/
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

/-- The recorded search, citing the pinned equations. -/
def natCoreConv : Conv := natCertTable.conv (fun n => natCoreDefs.lookup n) 100000

def allEqns : List (VExpr × VExpr × VExpr) := natEqns ++ cmpEqns ++ subEqns

theorem allEqns_length : allEqns.length = 17 := by decide

/-- Equation `i`'s certificate, accepted link by link (one proposition: `chainOk`). -/
def eqnOkAt (i : Nat) : Bool :=
  atOk allEqns (fun (l, r, T) => chainOk natCoreEnv natCoreConv Γ2 l r T) i

/-- The number of links of equation `i`'s certificate. -/
def linkCount (i : Nat) : Nat :=
  match allEqns[i]? with
  | some (l, r, _) => (chainLeaves natCoreConv Γ2 l r).length
  | none => 0

/-- Link `k` of equation `i`'s certificate, checked at fresh state at the equation's type. -/
def linkAt (i k : Nat) : Bool :=
  match allEqns[i]? with
  | some (l, r, T) => linkOk natCoreEnv natCoreConv Γ2 l r T k
  | none => false

theorem eqnOkAt_of_links {i N : Nat} (hi : i < 17) (hN : linkCount i = N)
    (h : ∀ k, k < N → linkAt i k = true) : eqnOkAt i = true := by
  have hlt : i < allEqns.length := allEqns_length ▸ hi
  have hs : allEqns[i]? = some (allEqns[i]'hlt) := List.getElem?_eq_getElem hlt
  generalize allEqns[i]'hlt = e at hs
  obtain ⟨l, r, T⟩ := e
  unfold linkCount at hN
  unfold linkAt at h
  unfold eqnOkAt atOk
  simp only [hs] at hN h ⊢
  exact chainOk_of_links hN h

/-- All 17 equations accepted, given each one. -/
theorem allEqns_ok (h : ∀ i, i < 17 → eqnOkAt i = true) :
    allEqns.all (fun (l, r, T) => chainOk natCoreEnv natCoreConv Γ2 l r T) = true :=
  all_of_links fun i hi => h i (allEqns_length ▸ hi)

end
end Soulgem.SpecK.NatOps
