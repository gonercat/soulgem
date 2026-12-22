module

public import Soulgem.SpecK.NatOps.Certify
public import Soulgem.SpecK.NatOps.Step
public import Soulgem.SpecK.NatOps.NatCoreData
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude

@[expose] public section

/-! The proofs about `Certify`'s definitions. -/
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean VExpr

noncomputable section

theorem natCoreEnv_le {env : VEnv} (h : NatCore env) : natCoreEnv ≤ env :=
  ⟨fun {_ _} hn => h.1 _ (lookup_mem hn), fun {_} ⟨p, hp, hd⟩ => hd ▸ h.2 p hp⟩

/-! ## Closedness of the pinned environment, by a decided check -/

def exprClosedB : VExpr → Nat → Bool
  | .bvar i, k => decide (i < k)
  | .sort .., _ => true
  | .const .., _ => true
  | .app f a, k => exprClosedB f k && exprClosedB a k
  | .lam t b, k => exprClosedB t k && exprClosedB b (k + 1)
  | .forallE t b, k => exprClosedB t k && exprClosedB b (k + 1)

theorem exprClosedB_sound : ∀ {e : VExpr} {k : Nat}, exprClosedB e k = true → e.ClosedN k
  | .bvar i, k, h => by simpa [exprClosedB, VExpr.ClosedN] using h
  | .sort .., _, _ => trivial
  | .const .., _, _ => trivial
  | .app f a, k, h => by
    simp only [exprClosedB, Bool.and_eq_true] at h
    exact ⟨exprClosedB_sound h.1, exprClosedB_sound h.2⟩
  | .lam t b, k, h => by
    simp only [exprClosedB, Bool.and_eq_true] at h
    exact ⟨exprClosedB_sound h.1, exprClosedB_sound h.2⟩
  | .forallE t b, k, h => by
    simp only [exprClosedB, Bool.and_eq_true] at h
    exact ⟨exprClosedB_sound h.1, exprClosedB_sound h.2⟩

def natCoreClosedB : Bool :=
  natCoreConsts.all (fun p => exprClosedB p.2.type 0) &&
    natCoreDefs.all fun p => exprClosedB p.2.lhs 0 && exprClosedB p.2.rhs 0 && exprClosedB p.2.type 0

theorem natCoreClosedB_true : natCoreClosedB = true := by decide +kernel

end
end Soulgem.SpecK.NatOps
