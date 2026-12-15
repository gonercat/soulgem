import Soulgem.SpecK.NatOps.OpCommon
import Soulgem.SpecK.NatOps.CertifySound
/-! `pinEnv_closed` reads `natCoreClosedB_true` and
`exprClosedB_sound`, which live in `CertifySound`, whose closure holds `Soulgem.SpecK.Defs`. `OpCommon` stays below
the layer root, so the well-founded tier's decision modules (WF/<Op>/F_*, Links*), which import it through `WFEnv`, do
too. -/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section

/-- The pins are among `natCore`'s (a decided check), hence closed: weakening and substitution apply. -/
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
