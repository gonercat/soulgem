/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Typing.Defs

import Metalean.Syntax.Inductive.Naturality

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ ℓ' n : Nat} {Γ : Ctx ζ ℓ 0 n} {e e₁ e₂ t : Expr ζ ℓ n}

private theorem compatType_instL (ls : Param ℓ → Level ℓ') (η : Head ζ (.inductive Eq.sig))
    (u : Level ℓ) (α r β f : Expr ζ ℓ n) :
    (Quot.compatType η u α r β f){ls} = Quot.compatType η u{ls} α{ls} r{ls} β{ls} f{ls} := by
  simp [Quot.compatType, Quot.eqApp]

theorem Defeq.instLevel (ls : Param ℓ → Level ℓ') :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ{ls}] ⊢ e₁{ls} ≡ e₂{ls} : t{ls} := by
  intro d
  induction d with
    simp -failIfUnchanged [Ctx.get_instL] at *
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | constDF _ ih => exact .constDF ih
  | indDF hη hl _ _ ihp ihi => exact .indDF hη (congrArg (InstLevel.inst ls) hl) ihp ihi
  | ctorDF hη hl _ _ _ _ ihp ihf iht ihres =>
    exact .ctorDF hη (congrArg (InstLevel.inst ls) hl) ihp ihf iht ihres
  | @projDF _ _ _ _ a₂ _ _ _ _ _ h hw hη hl _ _ _ ihp ihm iht =>
    exact .projDF (a₂ := a₂{ls}) h (hw.instL ls) hη (congrArg (InstLevel.inst ls) hl) ihp ihm iht
  | @projCtor _ _ _ a _ _ _ _ h hw _ _ _ _ _ ihp ihf iht ihl ihr =>
    exact .projCtor (a := a{ls}) h (hw.instL ls) ihp ihf iht ihl ihr
  | recrDF hη hl _ hu hr _ _ _ _ _ ihp ihm ihc ihi ihmaj ihres =>
    exact .recrDF hη (congrArg (InstLevel.inst ls) hl) ihp (congrArg (InstLevel.inst ls) hu) (hr.instL ls)
      ihm ihc (fun i => by simp only [Eliminator.args_instL, ← IndArgs.grp_instL]; exact ihi i) ihmaj ihres
  | appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    exact .appDF iht iht' ihf iha ihres
  | lamDF _ _ _ _ _ iht iht₁' iht₂' ihe₁ ihe₂ =>
    exact .lamDF iht iht₁' iht₂' ihe₁ ihe₂
  | forallEDF _ _ _ iht iht₁' iht₂' => exact .forallEDF iht iht₁' iht₂'
  | defeqDF _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihres ihinst =>
    exact .beta iht iht' ihe' ihe ihres ihinst
  | zeta _ _ _ _ iht ihv ihr ihinst => exact .zeta iht ihv ihr ihinst
  | eta _ _ _ _ _ iht iht' ihtwk ihewk ihe => exact .eta iht iht' ihtwk ihewk ihe
  | @etaStruct _ _ _ a _ _ _ _ hs _ _ _ ihp ihmaj ihr => exact .etaStruct (a := a{ls}) hs ihp ihmaj ihr
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel ihp ih₁ ih₂
  | iota hl _ _ _ _ _ _ _ ihp ihm ihc ihf iht ih₁ ih₂ => exact .iota hl ihp ihm ihc ihf iht ih₁ ih₂
  | quotDF _ _ ihα ihr => exact .quotDF ihα ihr
  | quotMkDF _ _ _ ihα ihr iha => exact .quotMkDF ihα ihr iha
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact .quotLiftDF ihα ihr ihβ ihf (by rw [← compatType_instL]; simpa using ihh) iha
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha ihres => exact .quotIndDF ihα ihr ihβ ihf iha ihres
  | quotIota _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ih₁ ih₂ =>
    exact .quotIota ihα ihr ihβ ihf (by rw [← compatType_instL]; simpa using ihh) iha ih₁ ih₂
  | delta _ _ iht ihv => exact .delta iht ihv

theorem CtxWF.instLevel (ls : Param ℓ → Level ℓ') :
    E[Γ] ⊢ ok →
    E[Γ{ls}] ⊢ ok :=
  Tele.Forall.map _ fun _ _ ⟨u, ht⟩ => ⟨u{ls}, ht.instLevel ls⟩

theorem TeleWF.instLevel {m : Nat} {Δ : Ctx ζ ℓ n m} {P : Level ℓ → Prop} {Q : Level ℓ' → Prop}
    (ls : Param ℓ → Level ℓ') (hPQ : ∀ {u}, P u → Q u{ls}) :
    TeleWF E P Γ Δ →
    TeleWF E Q Γ{ls} Δ{ls} :=
  Tele.Forall.map _ fun _ _ ⟨u, hu, ht⟩ => ⟨u{ls}, hPQ hu, by
    simpa using! ht.instLevel ls⟩

end Metalean
