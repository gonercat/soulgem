module

public import Soulgem.SpecK.NatOps.WFEnv
public import Soulgem.SpecK.NatOps.CertifySound
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude

@[expose] public section

/-! Closedness of a well-founded operation's environment. -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section

def pinsClosedB (C : Consts) (D : Defs) : Bool :=
  C.all (fun p => exprClosedB p.2.type 0) &&
    D.all fun p => exprClosedB p.2.lhs 0 && exprClosedB p.2.rhs 0 && exprClosedB p.2.type 0

theorem wfEnv_closed {G : List Core.CoreGroup} {C : Consts} {D : Defs} (hG : Core.Closed G)
    (h : pinsClosedB C D = true) : Closed (wfEnv G C D) := by
  have hg := (Core.coreEnvOf_good G hG).1
  simp only [pinsClosedB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun {n ci} hn => ?_, ?_⟩
  · simp only [wfEnv] at hn
    split at hn
    · rename_i c hc; cases hn; exact hg.1 hc
    · exact ⟨.zero, exprClosedB_sound (h.1 _ (lookup_mem hn)), trivial⟩
  · intro df hd
    rcases hd with hd | ⟨p, hp, rfl⟩
    · exact hg.2 hd
    · have := h.2 p hp
      exact ⟨⟨exprClosedB_sound this.1.1, exprClosedB_sound this.2⟩,
        ⟨exprClosedB_sound this.1.2, exprClosedB_sound this.2⟩⟩

theorem WFOp.closed {o : WFOp} (hG : Core.Closed o.groups) (h : pinsClosedB o.consts o.defs = true) :
    Closed o.env := wfEnv_closed hG h

end
end Soulgem.SpecK.NatOps.Op
