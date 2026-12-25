/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Syntax.Reduction
public import Metalean.Typing.Env.Defs

import Metalean.Injectivity.Inversion
import Metalean.Typing.Inductive.Hypotheses
import Metalean.Typing.Structure

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {e₁ e₂ v t t₁ t₂ : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}

local notation:65 E "[" Γ "]" " ⊢ " e₁:51 " : " t:51 " ⤳ " e₂:lead =>
  E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t

theorem WHRed.beta_defeq {t e : Expr ζ ℓ n}
    {e' : Expr ζ ℓ (n + 1)} {t₁ : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .app (.lam t e') e : t₁ ⤳ e'.inst e := by
  intro hE hΓ hty
  have ⟨_, _, hf, he, _⟩ := hty.app_inv
  have ⟨_, _, he', hπ⟩ := hf.lam_inv
  have het := (hπ.forallE_inj hE hΓ).1.conv he
  exact Defeq.retype hE hΓ (he'.beta_inst het) hty

theorem WHRed.zeta_defeq :
    E[Γ] ⊢ .letE t v e' : t₁ ⤳ e'.inst v := by
  intro hty
  have ⟨_, ⟨_, ht⟩, hv, he', hr⟩ := hty.letE_inv
  have ⟨_, ht'⟩ := he'.regular
  exact hr.symm.conv (.zeta ht hv ht' he')

theorem WHRed.delta_defeq {nlevels : Nat} {η : Head ζ (.const .def nlevels)}
    {ls : Fin nlevels → Level ℓ} {t : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ .const η ls : t ⤳ (E.get η).defValue{ls}.wkClosed := by
  intro hE hty
  have ⟨u, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
  exact hty.const_inv.symm.conv (.delta htype ((hE.entryWF η).defValue ls))

private theorem Defeq.quotMk_conv {η : Head ζ .init_quot} {l lq : Level ℓ}
    {α αq r rq a : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .quotMk η lq αq rq a : .quot η l α r →
    E[Γ] ⊢ a : α ∧
    E[Γ] ⊢ .quotMk η lq αq rq a ≡ .quotMk η l α r a : .quot η l α r := by
  intro hE hΓ h
  obtain ⟨rfl, hα, hr⟩ := h.quotMk_inv.quot_inj hE hΓ
  have ⟨_, _, ha⟩ := h.quotMk_typed
  have ha' := hα.symm.defeqDF ha
  exact ⟨ha', (Defeq.quotMkDF hα hr ha').symm⟩

theorem WHRed.quotIota_defeq
    {η : Head ζ .init_quot} {l₁ lq l₂ : Level ℓ}
    {α αq r rq β f h a : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η lq αq rq a) : t ⤳ .app f a := by
  intro hE hΓ hty
  have .quotLift (β₁ := β') (f₁ := f') ht hα hr hβ hf hh hmaj := hty.generation
  have ⟨ha, hmk⟩ := hmaj.right.quotMk_conv hE hΓ
  have hleft := Defeq.quotLiftDF hα hr hβ hf hh hmaj
  have hredex := Defeq.quotLiftDF hα.left hr.left hβ.left hf.left hh.left (hmaj.trans hmk)
  have happ : E[Γ] ⊢ .app f' a ≡ .app f a : β' := by
    simpa using hf.app ha
  have hiota := Defeq.quotIota hα.left hr.left hβ.left hf.left hh.left ha hredex.right happ.left
  exact ht.symm.conv (hleft.symm.trans (hredex.trans (hiota.trans happ)))

theorem WHRed.quotIndIota_defeq {η : Head ζ .init_quot}
    {l lq : Level ℓ} {α αq r rq β f a : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .quotInd η l α r β f (.quotMk η lq αq rq a) : t ⤳ .app f a := by
  intro hE hΓ hty
  have .quotInd (α₁ := α') (r₁ := r') (β₁ := β') (a₁ := maj)
    ht hα hr hβ hf hmaj hresult := hty.generation
  have ⟨haa, hmk⟩ := hmaj.right.quotMk_conv hE hΓ
  have hmaj' := hmaj.trans hmk
  have hmotiveApp : E[Γ] ⊢ .app β' maj ≡ .app β' (.quotMk η l α' r' a) : .prop :=
    hβ.left.app hmaj'
  have hredex := Defeq.quotIndDF hα hr hβ hf hmaj hresult
  have happ : E[Γ] ⊢ .app f a : .app β' (.quotMk η l α' r' a) := by
    simpa using hf.right.app haa
  exact ht.symm.conv (.proofIrrel hresult.left hredex.right (.defeqDF hmotiveApp.symm happ))

private theorem Defeq.ctor_conv {ι : IndSig} {a b : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {is : Subst ζ ℓ (ι.nindices s) n} {fs : Subst ζ ℓ (ι.nfields s c) n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ b.ctor s c fs : a.ind s is) :
    (∀ f, E[Γ] ⊢ fs f : a.fieldType E s c fs f) ∧
      (∀ i, E[Γ] ⊢ is i ≡ a.target E s c fs i : (a.block E).indexType a.levels s a.params is i) ∧
      E[Γ] ⊢ b.ctor s c fs ≡ a.ctor s c fs : a.ind s is := by
  have hres := h.ctor_result
  have hba := (hres.symm.ind_inj hE hΓ).1
  have hf := (h.ctor_typed hE).2
  have hf' f : E[Γ] ⊢ fs f : a.fieldType E s c fs f :=
    .defeqDF (hba.fieldType hE f fun g _ => hf g) (hf f)
  have hc := hres.symm.conv (hba.ctor hE hf)
  exact ⟨hf', (hc.right.ctor_result.ind_inj hE hΓ).2, hc⟩

theorem WHRed.iota_defeq {ι : IndSig} {F : Eliminator ζ ℓ n ι} {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts}
    {c : Fin ((ι.sigOf g).nctors s)} {ls : Fin (ι.sigOf g).nlevels → Level ℓ}
    {ps : Subst ζ ℓ (ι.sigOf g).nparams n} {is : Subst ζ ℓ ((ι.sigOf g).nindices s) n}
    {fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ F.apply ⟨g, s⟩ is (.ctor (F.args.grp E g).head s c ls ps fs) : t ⤳ F.iotaRhs E g s c fs := by
  intro hE hΓ hty
  have ⟨hF, _, hmaj⟩ := hty.recr_typed hE hΓ
  have ⟨hf, hi, hctor⟩ := Defeq.ctor_conv (a := F.args.grp E g)
    (b := ⟨(F.args.grp E g).head, ls, ps⟩) hE hΓ hmaj
  have hres := Inductive.motiveResult_congr (F := F) (k := ⟨g, s⟩) (hF.motives _) hi hctor
  have hrec := Defeq.recr (k := ⟨g, s⟩) hF.args rfl hF.allowed hF.motives hF.minors hi hctor
  have hrhs := hF.iotaRhs hE hΓ hf
  have hlhs := Defeq.defeqDF hres hrec.right
  have hstep : E[Γ] ⊢ F.iotaLhs E g s c fs ≡ F.iotaRhs E g s c fs : F.iotaType E g s c fs := by
    rcases hF.allowed with hl | hu
    · exact .iota hl hF.args.params hF.motives hF.minors hf hres.right hlhs hrhs
    · exact .proofIrrel (by simpa [Eliminator.iotaType, Expr.prop, hu] using hres.right) hlhs hrhs
  exact hty.recr_result.symm.conv (hrec.trans (.defeqDF hres.symm hstep))

theorem WHRed.proj_defeq {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n} {fs : Subst ζ ℓ (ι.nfields s c) n}
    {f : Fin (ι.nfields s c)} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .proj f.val (.ctor η s c ls ps fs) : t ⤳ fs f := by
  intro hE hΓ hty
  have ⟨ι', a, s', c', h, f', hf', hw, hp, hm, ht⟩ := hty.proj_typed hE
  obtain ⟨rfl, hη, hs⟩ := TypeEq.ind_head hE hΓ (Defeq.ctor_result (a₂ := ⟨η, ls, ps⟩) hm)
  obtain rfl := eq_of_heq hs
  obtain rfl := h.ctor_unique c
  obtain rfl := Fin.ext hf'
  have ⟨hf, _, he⟩ := Defeq.ctor_conv (b := ⟨η, ls, ps⟩) hE hΓ hm
  have hproj := IndArgsEq.proj hE ⟨rfl, rfl, hp⟩ h f' hw he
  exact ht.symm.conv (hproj.trans (Defeq.retype hE hΓ (h.proj_ctor hE f' hw hp hf) hproj.right))

theorem Defeq.proj_congr_defeq
    {idx : Nat} {maj₁ maj₂ : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ .proj idx maj₁ : t₁ →
    (∀ {T}, E[Γ] ⊢ maj₁ : T → E[Γ] ⊢ maj₁ ≡ maj₂ : T) →
    E[Γ] ⊢ .proj idx maj₁ ≡ .proj idx maj₂ : t₁ := by
  intro hE hty hmaj
  obtain ⟨_, _, _, _, h, f, rfl, hw, hp, hm, ht⟩ := hty.proj_typed hE
  exact ht.symm.conv (IndArgsEq.proj hE ⟨rfl, rfl, hp⟩ h f hw (hmaj hm))

/-- A field of a proof is a proof. The block may be a proposition only at the levels where it is used. -/
theorem Defeq.proj_proof {idx : Nat} {maj P : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hP : E[Γ] ⊢ P : .prop) (hm : E[Γ] ⊢ maj : P) (h : E[Γ] ⊢ .proj idx maj : t) : E[Γ] ⊢ t : .prop := by
  obtain ⟨_, a, _, _, hs, f, rfl, hw, hp, hm', ht⟩ := h.proj_typed hE
  have hz := TypeEq.level_eq hE hΓ (Defeq.uniqTy hE hΓ hm hm') hP
    (.indDF (a₁ := a) (a₂ := a) rfl rfl hp fun i => (hs.no_indices i).elim)
  have hf := ((hE.entryWF a.head).block.levelOK _ _ f).inst_zero (fun hi => hw hi _ (Nat.le_refl _)) hz.symm
  have hT := IndArgsEq.projType hE ⟨rfl, rfl, hp⟩ hs f hw hm'
  rw [IndArgs.block, hf] at hT
  exact (ht.symm.sortEq hE hΓ hT).right

theorem Frame.plug_defeq (K : Frame ζ ℓ n) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) :
    (∀ {t₁}, E[Γ] ⊢ e₁ : t₁ ⤳ e₂) →
    E[Γ] ⊢ K.plug e₁ : t ⤳ K.plug e₂ := by
  intro hred hty
  cases K with
  | app a =>
    have ⟨_, _, hf, he, ht⟩ := hty.app_inv
    exact ht.symm.conv ((hred hf).app he)
  | proj => exact Defeq.proj_congr_defeq hE hty hred
  | recr =>
    have ⟨hF, hi, hj⟩ := hty.recr_typed hE hΓ
    exact hty.recr_result.symm.conv (.recr hF.args rfl hF.allowed hF.motives hF.minors hi (hred hj))
  | quotLift η l₁ l₂ α r β f h =>
    have .quotLift ht hα hr hβ hf hh ha := hty.generation
    exact ht.symm.conv
      ((Defeq.quotLiftDF hα hr hβ hf hh ha).symm.trans
        (.quotLiftDF hα hr hβ hf hh (ha.trans (hred ha.right))))
  | quotInd η l α r β f =>
    have .quotInd ht hα hr hβ hf ha hresult := hty.generation
    have ha₂ := ha.trans (hred ha.right)
    exact ht.symm.conv
      ((Defeq.quotIndDF hα hr hβ hf ha hresult).symm.trans
        (.quotIndDF hα hr hβ hf ha₂ (hβ.app ha₂)))

theorem WHRed.defeq :
    EnvWF E →
    E ⊢ e₁ ⤳ e₂ →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e₁ : t ⤳ e₂ := by
  intro hE hred hΔ h
  induction hred generalizing Γ t with
  | frame K _ ih => exact K.plug_defeq hE hΔ (ih hΔ) h
  | beta => exact WHRed.beta_defeq hE hΔ h
  | zeta => exact WHRed.zeta_defeq h
  | delta => exact WHRed.delta_defeq hE h
  | proj => exact WHRed.proj_defeq hE hΔ h
  | iota => exact WHRed.iota_defeq hE hΔ h
  | quotIota => exact WHRed.quotIota_defeq hE hΔ h
  | quotIndIota => exact WHRed.quotIndIota_defeq hE hΔ h

theorem WHRedS.defeq :
    EnvWF E →
    E[Γ] ⊢ ok →
    E ⊢ e₁ ⤳* e₂ →
    E[Γ] ⊢ e₁ : t ⤳ e₂ := by
  intro hE hΓ hred hty
  induction hred generalizing t with
  | refl => exact hty
  | tail _ hstep ih =>
    have h := ih hty
    exact h.trans (hstep.defeq hE hΓ h.right)

/-- A recursor of a proposition computes on every major premise whose type has a constructor term. -/
theorem WHRed.klike_defeq {ι : IndSig} {F : Eliminator ζ ℓ n ι} {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts}
    {c : Fin ((ι.sigOf g).nctors s)} {is : Subst ζ ℓ ((ι.sigOf g).nindices s) n} {maj t : Expr ζ ℓ n}
    {fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ (F.args.grp E g).ind s is : .prop →
    E[Γ] ⊢ maj : (F.args.grp E g).ind s is →
    E[Γ] ⊢ (F.args.grp E g).ctor s c fs : (F.args.grp E g).ind s is →
    E[Γ] ⊢ F.apply ⟨g, s⟩ is maj : t ⤳ F.iotaRhs E g s c fs := by
  intro hE hΓ hprop hmaj hctor hrec
  have hm := Defeq.proofIrrel hprop hmaj hctor
  have hr := (Frame.recr F ⟨g, s⟩ is).plug_defeq hE hΓ (hm.retype hE hΓ) hrec
  exact hr.trans (WHRed.iota_defeq (F := F) hE hΓ hr.right)

end Metalean
