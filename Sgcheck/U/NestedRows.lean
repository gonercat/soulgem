module

public import Sgcheck.U.NestedNames
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Rows of the user members of a nested block -/

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested

/-- The sorts of the user view's fields where no one reads them (rows ignore sorts, `typeRow_srt`). -/
def srt0 : Name → Nat → VLevel := fun _ _ => .zero

def userRules (kp : Soulgem.Spec.KProfile) (tr : Translated) (ar : List (Name × Name)) (b : SBlock) (d : Nat) : List RuleP :=
  (List.range (b.types[d]!).ctors.length).map (userRuleP kp tr ar b d)

def userRows (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) (ar : List (Name × Name)) (K : Base) (O : Oracle)
    (c : Name) (ls : List VLevel) (τ : Tok) : Prop :=
  (∃ j < nuser, c = (b.types[j]!).name ∧ typeRow K (userView tr b nuser srt0) j O ls τ) ∨
  (∃ j < nuser, ∃ q < (b.types[j]!).ctors.length, c = (iCtor b j q).name ∧
    ctorRowG (b.types[j]!).name c b.nparams (iCtor b j q).fields.length ls τ) ∨
  (∃ j < nuser, c = b.recName j ∧ recRowP K (userRules kp (nestedTr kp tr b) ar b j) O ls τ)

theorem userRows_mono {kp : Soulgem.Spec.KProfile} (tr : Translated) (b : SBlock) (nuser : Nat) (ar : List (Name × Name)) (K : Base)
    {O O' : Oracle} (hO : ∀ c ls τ, O c ls τ → O' c ls τ) (c : Name) (ls : List VLevel) (τ : Tok) :
    userRows kp tr b nuser ar K O c ls τ → userRows kp tr b nuser ar K O' c ls τ := by
  rintro (⟨j, hj, hc, h⟩ | h | ⟨j, hj, hc, h⟩)
  · refine .inl ⟨j, hj, hc, ?_⟩
    obtain ⟨esP, esI, e, h1, h2, h3, ⟨σT, ρT, hTel⟩, h4⟩ := h
    refine ⟨esP, esI, e, h1, h2, h3, ⟨σT, ρT, hTel.monoO hO⟩, ?_⟩
    rcases h4 with h4 | ⟨c', hc', k, hk, fE, y, h5, h6, h7⟩
    · exact .inl h4
    · exact .inr ⟨c', hc', k, hk, fE, y, h5, h6, Down.mono (Raw_monoO hO _ _ _) h7⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨j, hj, hc, recRowP_mono K _ hO h⟩)


section Extract
variable {tr : Translated} {b : SBlock} {nuser : Nat} {ar : List (Name × Name)} {K : Base} (hN : UNames b nuser)
  {d : Nat} (hu : nuser ≤ b.ntypes) (hd : d < nuser) (hdb : d < b.ntypes)
include hN hu hd hdb

omit hN hu hd hdb in
theorem nrecName_user {j : Nat} (hj : j < nuser) : nrecName b nuser j = b.recName j := by simp [nrecName, hj]

theorem userRows_type {kp : Soulgem.Spec.KProfile} (O : Oracle) (ls : List VLevel) :
    userRows kp tr b nuser ar K O (b.types[d]!).name ls = typeRow K (userView tr b nuser srt0) d O ls := by
  funext τ
  refine propext ⟨fun h => ?_, fun h => .inl ⟨d, hd, rfl, h⟩⟩
  rcases h with ⟨j, hj, hc, h⟩ | ⟨j, hj, q, hq, hc, -⟩ | ⟨j, hj, hc, -⟩
  · obtain rfl := hN.type_inj hd hj hdb (by omega) hc
    exact h
  · exact (hN.type_ctor hd hj hdb (by omega) hq hc).elim
  · exact (hN.type_rec hd (by omega) hdb (hc.trans (nrecName_user hj).symm)).elim

theorem userRows_ctor {kp : Soulgem.Spec.KProfile} {q : Nat} (hq : q < (b.types[d]!).ctors.length) (O : Oracle) (ls : List VLevel) :
    userRows kp tr b nuser ar K O (iCtor b d q).name ls =
      ctorRowG (b.types[d]!).name (iCtor b d q).name b.nparams (iCtor b d q).fields.length ls := by
  funext τ
  refine propext ⟨fun h => ?_, fun h => .inr (.inl ⟨d, hd, q, hq, rfl, h⟩)⟩
  rcases h with ⟨j, hj, hc, -⟩ | ⟨j, hj, q', hq', hc, h⟩ | ⟨j, hj, hc, -⟩
  · exact (hN.type_ctor hj hd (by omega) hdb hq hc.symm).elim
  · obtain ⟨rfl, rfl⟩ := hN.ctor_inj hd hj hdb (by omega) hq hq' hc
    rw [hc]; exact h
  · exact (hN.ctor_rec hd hdb hq (by omega) (hc.trans (nrecName_user hj).symm)).elim

theorem userRows_rec {kp : Soulgem.Spec.KProfile} (O : Oracle) (ls : List VLevel) :
    userRows kp tr b nuser ar K O (b.recName d) ls = recRowP K (userRules kp (nestedTr kp tr b) ar b d) O ls := by
  funext τ
  refine propext ⟨fun h => ?_, fun h => .inr (.inr ⟨d, hd, rfl, h⟩)⟩
  rcases h with ⟨j, hj, hc, -⟩ | ⟨j, hj, q, hq, hc, -⟩ | ⟨j, hj, hc, h⟩
  · exact (hN.type_rec hj (by omega) (by omega) (hc.symm.trans (nrecName_user hd).symm)).elim
  · exact (hN.ctor_rec hj (by omega) hq (by omega) (hc.symm.trans (nrecName_user hd).symm)).elim
  · obtain rfl := hN.rec_inj (by omega) hdb ((nrecName_user hj).trans (hc.symm.trans (nrecName_user hd).symm))
    exact h

end Extract

end Lean4Lean.VEnv.Glued
