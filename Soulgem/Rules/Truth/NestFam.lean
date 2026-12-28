module

public import Soulgem.Rules.Truth.Claim

/-! The nested families of a block are the types that they stand for. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model

universe u

section
variable {M : Model.{u}} {E : Env} {B : Block} {I : Itp M} {v : Nat → Nat} {ρ : Nat → M.V} (hs : Setup E B I v ρ)
include hs

theorem fam_real {j : Nat} {f : Family} (hf : B.fams[j]? = some f) : val I v (f.at B f.name) ρ = famVal I v B ρ j f := by
  rcases Nat.lt_or_ge j B.own.length with hj | hj
  · exact hs.ownv j f (by rwa [Block.fams, List.getElem?_append_left hj] at hf)
  · exact good_real hj hf (lits_all hs.atoms fun i a ha hin => good_of_claimed hs ha hin fun hl => claim hs (hs.acyc i a ha hl)) f hf

theorem at_ok (hct : ∀ {j k f c fs xs t}, Rule I v B ρ (Ind I v B ρ) j k f c fs xs t → j < B.own.length →
    aps (val I v (f.at B c.name) ρ) fs = t) : AtOK I v B ρ := by
  refine ⟨fun j f hf => fam_real hs hf, fun {j k f c fs xs t} hr => ?_⟩
  rcases Nat.lt_or_ge j B.own.length with hj | hj
  · exact hct hr hj
  · have h1 := fieldsSat_transfer hs.sem hr.1 hr.2 (good_ind hs.sem) (good_mems hs.sem (reals_ok hs)) hr.3
      fun p a γ j' is x _ _ _ ys _ h => ind_reals hs h
    rw [famVals_mems hs.sem (reals_ok hs)] at h1
    rw [hr.5]; exact (reals_ctor hs hj hr.1 hr.2 h1).2
end
end OwnTheory
