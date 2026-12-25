import Soulgem.Statement.DenotesIff
import Soulgem.Statement.TypedSame
import Soulgem.Statement.Claim

namespace Soulgem

theorem Claim.mono {T T' : File → Prop} {Runs : Run → Prop} (h : ∀ f, T f → T' f) (hc : Claim Runs T) : Claim Runs T' := fun x hx =>
  have ⟨ls, h1, h2, h3⟩ := hc x hx
  ⟨ls, h1, fun before l after hl => by
    have := h2 before l after hl
    cases l with
    | accept n k =>
      obtain ⟨h4, h5, b, f, h6, h7⟩ := this
      exact ⟨h4, h5, b, f, h6, { h7 with typed := h f h7.typed }⟩
    | _ => exact this, h3⟩

theorem Short.claim_iff (Runs : Run → Prop) : Claim Runs Short.Typed ↔ Claim Runs File.Derived :=
  iff_of_eq <| congrArg (Claim Runs) <| funext fun f => propext (Short.typed_iff f)

end Soulgem
