/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.Typing.Map

import Metalean.Typing.Inductive.Transport

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ}

theorem InductiveWF.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ι : IndSig} {I : Inductive ζ₁ ι}
    (pre : Env.Prefix E₁ E₂) (h : InductiveWF E₁ I) : InductiveWF E₂ (I.map pre.sigs) :=
  (BlockWF.transport (F := .at_ ()) (J₂ := fun _ => typing E₂) pre
    (fun h => h.map pre) h)

namespace EntryWF

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}

theorem map {sig : Sig} {entry : Entry ζ₁ sig} (pre : Env.Prefix E₁ E₂) :
    EntryWF E₁ entry →
    EntryWF E₂ (entry.map pre.sigs) := by
  intro h
  induction h with
  | «axiom» ht =>
    have ⟨l, ht⟩ := ht
    exact .axiom ⟨l, by simpa using ht.map pre⟩
  | «opaque» he ht =>
    have ⟨l, ht⟩ := ht
    exact .opaque
      (by simpa using he.map pre)
      ⟨l, by simpa using ht.map pre⟩
  | «def» ht he =>
    have ⟨l, ht⟩ := ht
    exact .def
      ⟨l, by simpa using ht.map pre⟩
      (by simpa using he.map pre)
  | quot heq =>
    exact .quot <| by
      simpa [Env.get_map pre] using congrArg (Inductive.map pre.sigs) heq
  | «inductive» hi => exact .inductive (InductiveWF.map pre hi)

end EntryWF

theorem EnvWF.entryWF {sig : Sig} (η : Head ζ sig) :
    EnvWF E →
    EntryWF E (E.get η) := by
  intro hE
  induction hE generalizing sig with
  | nil => exact nomatch η.valid
  | snoc _ hentry ih =>
    cases η using Head.casesSnoc with
    | here => rw [Env.get_here]; exact hentry.map (.step .refl)
    | there η => rw [Env.get_there]; exact (ih η).map (.step .refl)

end Metalean
