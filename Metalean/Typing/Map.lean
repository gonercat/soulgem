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

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ n : Nat} {Γ : Ctx ζ₁ ℓ 0 n} {e₁ e₂ t : Expr ζ₁ ℓ n}

theorem Env.Prefix.level (pre : Env.Prefix E₁ E₂) {ι} (η : Head ζ₁ (.inductive ι)) :
    (E₁.get η).block.level = (E₂.get (η.map pre.sigs)).block.level := by
  rw [Env.get_map pre, Entry.block_map]
  rfl

theorem Env.Prefix.quotLevel (pre : Env.Prefix E₁ E₂) (η : Head ζ₁ .init_quot) {ℓ : Nat} (l : Level ℓ) :
    (E₁.get η).quotLevel l = (E₂.get (η.map pre.sigs)).quotLevel l := by
  rw [Env.get_map pre, Entry.quotLevel_map]

theorem Env.Prefix.argsLevel (pre : Env.Prefix E₁ E₂) {ι} (a : IndArgs ζ₁ ℓ n ι) :
    (a.block E₁).types.level = ((a.map pre.sigs).block E₂).types.level := by
  rw [IndArgs.block_map]
  rfl

theorem Env.Prefix.fieldLevel (pre : Env.Prefix E₁ E₂) {ι} (a : IndArgs ζ₁ ℓ n ι) (s c f) :
    (a.block E₁).types.fieldLevel s c f = ((a.map pre.sigs).block E₂).types.fieldLevel s c f := by
  rw [IndArgs.block_map]
  rfl

theorem Env.Prefix.large (pre : Env.Prefix E₁ E₂) {ι} {η : Head ζ₁ (.inductive ι)}
    (h : (E₁.get η).block.LargeElim) : (E₂.get (η.map pre.sigs)).block.LargeElim := by
  simpa [Env.get_map pre] using h.map pre.sigs

theorem Env.Prefix.projAllowed (pre : Env.Prefix E₁ E₂) {ι} {η : Head ζ₁ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {f} {ls : Fin ι.nlevels → Level ℓ} (h : (E₁.get η).block.ProjAllowed s c f ls) :
    (E₂.get (η.map pre.sigs)).block.ProjAllowed s c f ls := by
  simpa [Env.get_map pre] using h.map pre.sigs

theorem Env.Prefix.allowed (pre : Env.Prefix E₁ E₂) {ι} {η : Head ζ₁ (.inductive ι)} {u : Level ℓ}
    (h : (E₁.get η).block.RecAllowed u) : (E₂.get (η.map pre.sigs)).block.RecAllowed u := by
  simpa [Env.get_map pre] using h.map pre.sigs

theorem Defeq.map (pre : Env.Prefix E₁ E₂) :
    E₁[Γ] ⊢ e₁ ≡ e₂ : t →
    E₂[Γ.map pre.sigs] ⊢ e₁.map pre.sigs ≡ e₂.map pre.sigs : t.map pre.sigs := by
  intro h
  induction h with
    simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, ← Ctx.get_map, ← Entry.constType_map,
      ← Entry.defValue_map, ← Entry.eqHead_map, ← Env.get_map pre, -IndArgs.block_map,
      ← IndArgs.block_map (pre := pre), pre.quotLevel, pre.argsLevel, pre.fieldLevel] at *
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | constDF _ ih => exact .constDF ih
  | @indDF _ _ _ a₁ a₂ _ _ _ hη hl _ _ ihp ihi =>
    exact .indDF (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs) (congrArg (Head.map pre.sigs) hη) hl ihp ihi
  | ctorDF hη hl _ _ _ _ ihp ihf iht ihres =>
    exact .ctorDF (congrArg (Head.map pre.sigs) hη) hl ihp ihf iht ihres
  | @projDF _ _ _ _ a₂ _ _ _ _ _ h hw hη hl _ _ _ ihp ihm iht =>
    exact .projDF (a₂ := a₂.map pre.sigs) h (pre.projAllowed hw) (congrArg (Head.map pre.sigs) hη) hl ihp ihm iht
  | @projCtor _ _ _ a _ _ _ _ h hw _ _ _ _ _ ihp ihf iht ihl ihr =>
    exact .projCtor (a := a.map pre.sigs) h (pre.projAllowed hw) ihp ihf iht ihl ihr
  | recrDF hη hl _ hu hr _ _ _ _ _ ihp ihm ihc ihi ihmaj ihres =>
    exact .recrDF (congrArg (Head.map pre.sigs) hη) hl ihp hu (pre.allowed hr) ihm ihc
      (fun i => by
        have h := ihi i
        simp only [Eliminator.map_args, ← IndArgs.grp_map (pre := pre)] at h ⊢
        exact h) ihmaj ihres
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
  | etaStruct hs _ _ _ ihp ihmaj ihr => exact .etaStruct hs ihp ihmaj ihr
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel ihp ih₁ ih₂
  | iota hl _ _ _ _ _ _ _ ihp ihm ihc ihf iht ih₁ ih₂ =>
    exact .iota (pre.large hl) ihp ihm ihc ihf iht ih₁ ih₂
  | quotDF _ _ ihα ihr => exact .quotDF ihα ihr
  | quotMkDF _ _ _ ihα ihr iha => exact .quotMkDF ihα ihr iha
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha => exact .quotLiftDF ihα ihr ihβ ihf ihh iha
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha ihres => exact .quotIndDF ihα ihr ihβ ihf iha ihres
  | quotIota _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ih₁ ih₂ => exact .quotIota ihα ihr ihβ ihf ihh iha ih₁ ih₂
  | delta _ _ iht ihv => exact .delta iht ihv

theorem CtxWF.map (pre : Env.Prefix E₁ E₂) :
    E₁[Γ] ⊢ ok →
    E₂[Γ.map pre.sigs] ⊢ ok := by
  intro h
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, ht⟩ := ht
    exact .snoc ih ⟨u, ht.map pre⟩

theorem TeleWF.map (pre : Env.Prefix E₁ E₂) {m : Nat} {P : Level ℓ → Prop} {T : Ctx ζ₁ ℓ n m}
    (h : TeleWF E₁ P Γ T) :
    TeleWF E₂ P (Γ.map pre.sigs) (T.map pre.sigs) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, hu, ht⟩ := ht
    exact .snoc ih ⟨u, hu, by simpa using ht.map pre⟩

variable {ι : IndSig} {I : Inductive ζ₁ ι} {s : Fin ι.nsorts}

theorem Inductive.IdxWF.map (pre : Env.Prefix E₁ E₂) {ls : Fin ι.nlevels → Level ℓ}
    {ps : Subst ζ₁ ℓ ι.nparams n} {is : Subst ζ₁ ℓ (ι.nindices s) n} (h : I.IdxWF E₁ Γ s ls ps is) :
    (I.map pre.sigs).IdxWF E₂ (Γ.map pre.sigs) s ls (ps.map pre.sigs) (is.map pre.sigs) := by
  intro i
  simpa using! (h i).map pre

end Metalean
