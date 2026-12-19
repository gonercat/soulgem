module

public import Soulgem.SpecK.NatOps.OpCommon
public import Soulgem.SpecK.NatOps.CertifySound
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude
import all Init.Util

@[expose] public section

/-! `pinEnv_closed`. -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section

theorem pinEnv_closed {C D} (hc : C.all (fun p => natCoreConsts.any (fun q => constEqB q.2 p.2)) = true)
    (hd : D.all (fun p => natCoreDefs.any (fun q => defEqB q.2 p.2)) = true) : Closed (pinEnv C D) := by
  have h := natCoreClosedB_true
  simp only [natCoreClosedB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun {n ci} hn => ?_, ?_⟩
  · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ (lookup_mem hn))
    have := h.1 q hq
    rw [constEqB_sound e] at this
    exact ⟨.zero, exprClosedB_sound this, trivial⟩
  rintro df ⟨p, hp, rfl⟩
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp hd p hp)
  have := h.2 q hq
  rw [defEqB_sound e] at this
  exact ⟨⟨exprClosedB_sound this.1.1, exprClosedB_sound this.2⟩,
    ⟨exprClosedB_sound this.1.2, exprClosedB_sound this.2⟩⟩

end
end Soulgem.SpecK.NatOps.Op
