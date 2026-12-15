import Soulgem.SpecK.NatOps.NumShift
import Soulgem.SpecK.NatOps.NumGcd

/-! Which native-step families hold: each family's certification, gated on the families it needs
(moved here from NumCert.lean so that division, certified in NumEntry.lean, is one of them). -/

namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr VEnv

/-- A family's own certification. -/
def NumFam.cert (env : VEnv) (cv : Conv) : NumFam → Bool
  | .arith => certifyNat env cv | .cmp => certifyCmp env cv | .sub => certifySub env cv
  | .divmod => certifyDivMod env cv cv.holes
  | .shifts => certifyShift env cv
  | .bits => certifyBits env cv cv.bitsHoles
  | .gcd => certifyGcd env cv cv.gcdHoles
  | .lit => false

/-- Certify `f` when any family's operation is admitted as `n` (`NumFam.trigger`), once, and only once the families it
needs hold (`NumFam.needs`); so certification does not depend on the order
of independent declarations (`Bool` precedes `Nat.ble`/`Nat.beq`, whose types mention it). -/
def addFam (env : VEnv) (cv : Conv) (n : Name) (fams : List NumFam) (f : NumFam) : List NumFam :=
  if f.needs.all fams.contains && !fams.contains f && f.trigger n && f.cert env cv
  then f :: fams else fams

/-- The families certified once `n` is admitted. -/
def certifyFams (env : VEnv) (cv : Conv) (fams : List NumFam) (n : Name) : List NumFam :=
  NumFam.all.foldl (addFam env cv n) fams

section fams
variable {env : VEnv} {cv : Conv} {n : Name} (hcv : cv.Sound env) (hc : Closed env)
include hcv hc

theorem addFam_sound {fams : List NumFam} {f : NumFam} (H : ∀ g ∈ fams, g.Facts env) :
    ∀ g ∈ addFam env cv n fams f, g.Facts env := by
  unfold addFam; split
  · rename_i h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hf, -⟩, -⟩, hcert⟩ := h
    have N : ∀ g ∈ f.needs, g.Facts env := fun g hg => H g (by simpa using List.all_eq_true.mp hf g hg)
    intro g hg; rcases List.mem_cons.mp hg with rfl | hg
    · cases g with
      | arith => exact certifyNat_sound hcv hc hcert
      | cmp => have F : NatFacts env := N .arith (by simp [NumFam.needs])
               exact ⟨F, certifyCmp_sound hcv hc F hcert⟩
      | sub => have F : NatFacts env := N .arith (by simp [NumFam.needs])
               exact ⟨F, certifySub_sound hcv hc F hcert⟩
      | divmod =>
        have F : NatFacts env := N .arith (by simp [NumFam.needs])
        have G : NatFacts2 env := (N .cmp (by simp [NumFam.needs])).2
        have S : NatFactsSub env := (N .sub (by simp [NumFam.needs])).2
        exact ⟨F, G, S, certifyDivMod_sound hcv hc F G S hcert⟩
      | shifts =>
        have F : NatFacts env := N .arith (by simp [NumFam.needs])
        have D : NatFactsDiv env := (N .divmod (by simp [NumFam.needs])).2.2.2
        exact ⟨F, certifyShift_sound hcv hc F D hcert⟩
      | bits =>
        have F : NatFacts env := N .arith (by simp [NumFam.needs])
        have G : NatFacts2 env := (N .cmp (by simp [NumFam.needs])).2
        have D : NatFactsDiv env := (N .divmod (by simp [NumFam.needs])).2.2.2
        exact ⟨F, certifyBits_sound hcv hc F G D hcert⟩
      | gcd =>
        have F : NatFacts env := N .arith (by simp [NumFam.needs])
        have G : NatFacts2 env := (N .cmp (by simp [NumFam.needs])).2
        have D : NatFactsDiv env := (N .divmod (by simp [NumFam.needs])).2.2.2
        exact ⟨F, certifyGcd_sound hcv hc F G D hcert⟩
      | lit => exact absurd hcert (by simp [NumFam.cert])
    · exact H g hg
  · exact H

theorem certifyFams_sound {fams : List NumFam} (H : ∀ f ∈ fams, f.Facts env) :
    ∀ f ∈ certifyFams env cv fams n, f.Facts env := by
  unfold certifyFams
  generalize NumFam.all = l
  induction l generalizing fams with
  | nil => exact H
  | cons f l ih => exact ih (addFam_sound hcv hc H)
end fams

end Soulgem.SpecK.NatOps
