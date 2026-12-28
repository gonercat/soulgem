import Soulgem.Rules.OwnRuns
import Soulgem.Rules.OwnTyped
import Soulgem.Rules.OwnTrue
import Soulgem.Rules.Truth.Bounded

/-! The claim over the rules. -/

namespace Soulgem

theorem Claim.weaken {R : Run → Prop} {T T' : File → Prop} (h : Claim R T) (hT : ∀ f, T f → T' f) : Claim R T' := fun x hx => by
  obtain ⟨ls, h1, h2, h3⟩ := h x hx
  refine ⟨ls, h1, fun before l after e => ?_, h3⟩
  have h := h2 before l after e
  cases l with
  | accept => obtain ⟨h4, h5, b, f, h6, A⟩ := h; exact ⟨h4, h5, b, f, h6, { A with typed := hT f A.typed }⟩
  | _ => exact h

end Soulgem

namespace Soulgem.Rules

theorem _root_.Soulgem.Own.Typed.same {f g : File} (h : g.Same f) : Own.Typed f → Own.Typed g := fun ⟨v, us, hu, r⟩ =>
  ⟨v, us, ⟨(by rw [File.version, h.1]; exact hu.version), ⟨(h.2.flatMap_right _).nodup_iff.mpr hu.once.1, hu.once.2⟩, fun d hd => hu.all d (h.2.mem_iff.mp hd),
    fun u hm => let ⟨d, hd, e⟩ := hu.only u hm; ⟨d, h.2.mem_iff.mpr hd, e⟩⟩, r⟩

theorem claim_of_runs {R : Run → Prop} (h : Output.Runs (Kepts 1000000) R) : Claim R Own.Typed :=
  Output.claim (fun _ h => ⟨h.sound (fun H m E s l a hm => OwnTheory.trueJ_1000002 H m E s l a (by omega)), fun _ s => h.typed.same s⟩) h

/-- **The claim over the rules**, for each image of the real program. -/
theorem own_claim {M : C.Im} {fs : List R.Fn} (hP : M.D.P = R.real) (hW : M.Whole R.fileOps fs R.notLoaded) :
    Claim (Cpu.Performs M.img) Own.Typed := claim_of_runs (own_runs hP hW)

end Soulgem.Rules

#print axioms Soulgem.Rules.own_claim
