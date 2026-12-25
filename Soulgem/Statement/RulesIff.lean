/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Typing/InstLevel.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
module

public import Soulgem.Statement.RulesDef
import Metalean.Coherence
import Metalean.Typing.Env
import Metalean.Typing.Inversion
import Metalean.Typing.Structure
import Metalean.Typing.Quot

/-! Over a well-formed environment the short rules derive what the rules of the theory derive. -/

@[expose] public section

namespace Soulgem.Short

open Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}

theorem Defeq.of_long (h : Metalean.Defeq E Γ e₁ e₂ t) : Defeq E Γ e₁ e₂ t := by
  induction h with
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sort
  | constDF _ _ => exact .const
  | indDF hh hl _ _ ih₁ ih₂ => exact .ind hh hl ih₁ ih₂
  | ctorDF hh hl _ _ _ _ ih₁ ih₂ => exact .ctor hh hl ih₁ ih₂
  | projDF h hw hh hl _ _ _ ih₁ ih₂ => exact .proj h hw hh hl ih₁ ih₂
  | projCtor h hw _ _ _ _ _ ih₁ ih₂ => exact .projCtor h hw ih₁ ih₂
  | recrDF hh hl _ hu hr _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ => exact .recr hh hl ih₁ hu hr ih₂ ih₃ ih₄ ih₅
  | appDF _ _ _ _ _ _ _ ihf iha => exact .app ihf iha
  | lamDF _ _ _ _ _ iht _ _ ihe => exact .lam iht ihe
  | forallEDF _ _ _ iht iht' => exact .forallE iht iht'
  | defeqDF _ _ iht ihe => exact .conv iht ihe
  | beta _ _ _ _ _ _ _ _ ihe' ihe => exact .beta ihe' ihe
  | zeta _ _ _ _ _ ihv _ ihe => exact .zeta ihv ihe
  | eta _ _ _ _ _ _ _ _ _ ihe => exact .eta ihe
  | etaStruct h _ _ _ ihp ihm => exact .etaStruct h ihp ihm
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact .proofIrrel ih₁ ih₂ ih₃
  | iota hl _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ _ _ ih₅ => exact .iota hl ih₁ ih₂ ih₃ ih₄ ih₅
  | quotDF _ _ ih₁ ih₂ => exact .quot ih₁ ih₂
  | quotMkDF _ _ _ ih₁ ih₂ ih₃ => exact .quotMk ih₁ ih₂ ih₃
  | quotLiftDF _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ => exact .quotLift ih₁ ih₂ ih₃ ih₄ ih₅ ih₆
  | quotIndDF _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ => exact .quotInd ih₁ ih₂ ih₃ ih₄ ih₅
  | quotIota _ _ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ => exact .quotIota ih₁ ih₂ ih₃ ih₄ ih₅ ih₆
  | delta _ _ _ _ => exact .delta

theorem Defeq.long (hE : EnvWF E) (h : Defeq E Γ e₁ e₂ t) : Metalean.Defeq E Γ e₁ e₂ t := by
  induction h with
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sort => exact .sortDF
  | @const n _ _ Γ η ls =>
    have ⟨_, h⟩ := (hE.entryWF η).constType (Γ := Γ) ls
    exact .constDF h
  | ind hh hl _ _ ih₁ ih₂ => exact .indDF hh hl ih₁ ih₂
  | ctor hh hl _ _ ih₁ ih₂ => exact IndArgsEq.ctor hE ⟨hh, hl, ih₁⟩ ih₂
  | proj h hw hh hl _ _ ih₁ ih₂ => exact IndArgsEq.proj hE ⟨hh, hl, ih₁⟩ h _ hw ih₂
  | projCtor h hw _ _ ih₁ ih₂ => exact h.proj_ctor hE _ hw ih₁ ih₂
  | recr hh hl _ hu hr _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    exact Metalean.Defeq.recr ⟨hh, hl, ih₁⟩ hu hr ih₂ ih₃ ih₄ ih₅
  | app _ _ ihf iha => exact ihf.app iha
  | lam _ _ iht ihe =>
    have ⟨_, ht'⟩ := ihe.regular
    exact .lamDF iht ht' (iht.snocConv ht') ihe (iht.snocConv ihe)
  | forallE _ _ iht iht' => exact .forallEDF iht iht' (iht.snocConv iht')
  | conv _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ ihe' ihe => exact ihe'.beta_inst ihe
  | zeta _ _ ihv ihe =>
    have ⟨_, ht⟩ := ihv.regular
    have ⟨_, hr⟩ := ihe.regular
    exact .zeta ht ihv hr ihe
  | eta _ ihe =>
    have ⟨_, hπ⟩ := ihe.regular
    have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    exact .eta ht ht' (ht.wk _) (by simpa [Expr.wk] using ihe.wk _) ihe
  | etaStruct h _ _ ihp ihm => exact h.rebuild_eta hE ihp ihm
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact .proofIrrel ih₁ ih₂ ih₃
  | @iota _ _ _ F g s c _ hl _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    have ha : IndArgsEq E _ F.args F.args := ⟨rfl, rfl, ih₁⟩
    have ht := (ha.grp hE g).target hE ih₄
    have hc := (ha.grp hE g).ctor hE ih₄
    exact .iota hl ih₁ ih₂ ih₃ ih₄ (Inductive.motiveResult_congr (F := F) (k := ⟨g, s⟩) (ih₂ _) ht hc)
      (Metalean.Defeq.recr (k := ⟨g, s⟩) ha rfl (.inl hl) ih₂ ih₃ ht hc) ih₅
  | quot _ _ ih₁ ih₂ => exact .quotDF ih₁ ih₂
  | quotMk _ _ _ ih₁ ih₂ ih₃ => exact .quotMkDF ih₁ ih₂ ih₃
  | quotLift _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ => exact .quotLiftDF ih₁ ih₂ ih₃ ih₄ ih₅ ih₆
  | quotInd _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ =>
    have ⟨_, hm⟩ := ih₃.regular
    have ⟨_, ⟨_, hp⟩⟩ := hm.forallE_inv
    have := ih₃.app ih₅
    exact .quotIndDF ih₁ ih₂ ih₃ ih₄ ih₅ this
  | quotIota _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ =>
    have := ih₄.app ih₆
    exact .quotIota ih₁ ih₂ ih₃ ih₄ ih₅ ih₆
      (.quotLiftDF ih₁ ih₂ ih₃ ih₄ ih₅ (.quotMkDF ih₁ ih₂ ih₆)) (by simpa using this)
  | @delta _ _ Γ η ls =>
    have ⟨_, h⟩ := (hE.entryWF η).constType (Γ := Γ) ls
    exact .delta h ((hE.entryWF η).defValue ls)

theorem defeq_iff (hE : EnvWF E) : Defeq E Γ e₁ e₂ t ↔ Metalean.Defeq E Γ e₁ e₂ t :=
  ⟨Defeq.long hE, Defeq.of_long⟩

end Soulgem.Short
