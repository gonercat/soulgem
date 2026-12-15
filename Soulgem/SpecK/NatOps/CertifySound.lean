import Soulgem.SpecK.NatOps.Certify
import Soulgem.SpecK.NatOps.Step
import Soulgem.SpecK.NatOps.NatCoreData
import Soulgem.SpecK.NatOps.NatCertData

/-! The proofs about `Certify`'s definitions, kept apart from `Soulgem.SpecK.NatOps.Certify` so that no module holding
NatOps kernel decisions has `Soulgem.SpecK.Defs` in its import closure. A module that needs these proofs imports this one. -/
namespace Soulgem.SpecK.NatOps
open Lean Lean4Lean VExpr

-- the generated data is kernel-only (noncomputable), so what reads it is too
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

theorem natCoreEnv_closed : Closed natCoreEnv := by
  have h := natCoreClosedB_true
  simp only [natCoreClosedB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun {n ci} hn => ⟨.zero, exprClosedB_sound (h.1 _ (lookup_mem hn)), trivial⟩, ?_⟩
  rintro df ⟨p, hp, rfl⟩
  have := h.2 p hp
  exact ⟨⟨exprClosedB_sound this.1.1, exprClosedB_sound this.2⟩,
    ⟨exprClosedB_sound this.1.2, exprClosedB_sound this.2⟩⟩

/-! ## The certification -/

theorem natCoreConv_sound : natCoreConv.Sound natCoreEnv :=
  natCertTable.conv_sound _ fun c df h => ⟨(c, df), lookup_mem h, rfl⟩

/-! ## The certificates, link by link

`allEqns` lists the 17 equations of the three families; `Split.lean` cuts each one's certificate into links, and
the generated modules `NatLinks0` to `NatLinks16` state one theorem per link, each a separate kernel run. -/

end
end Soulgem.SpecK.NatOps
