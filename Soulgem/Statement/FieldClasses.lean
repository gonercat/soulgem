import Soulgem.Statement.Respell

/-! The classes into which the fields of a block without containers recurse follow from the types of the fields. -/

namespace Soulgem.Respell

open Metalean Metalean.Inductive
open Soulgem.Short hiding Defeq

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem certified_hyp (hE : EnvWF E) {a : IndArgs ζ ℓ n ι} (hΓ : E[Γ] ⊢ ok) (ha : IndArgsEq E Γ a a) {I' φ}
    (h : Certified E (a.block E) I' φ) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.nfields s c) n}
    (hf : ∀ f, E[Γ] ⊢ fs f : a.fieldType E s c fs f) (f) :
    let ψ := (I'.forms none s c f){a.levels}.subst (Fin.append a.params fun j => fs (j.castLE f.isLt.le))
    HypEq (typing E) E Γ a (a.fieldType E s c fs f) ψ ψ := by
  intro ψ
  have hB : InductiveWF E (a.block E) := (hE.entryWF _).block
  have hσ : E[Γ] ⊢ Fin.append (a.base E) (fun j => fs (j.castLE f.isLt.le)) ⊣
      ((a.block E).ctx ++ (a.block E).types.tele s c f.val f.isLt.le){a.levels} := by
    rw [Ctx.instL_append]
    apply SubstEq.extendFamily (ha.base hE)
    intro g
    simpa [Group.tele, IndArgs.fieldType] using! hf (g.castLE f.isLt.le)
  have hh := (h s c f).1.hypEq (transfers hE a.levels) hB.ctxWF (h s c f).2 ((hB.tele s c f.val f.isLt.le).appendCtxWF hB.ctxWF)
    (a := a) rfl rfl ⟨fun _ => trivial, fun g => (ha.grp hE g).params, ha.base hE⟩ hΓ hσ ?_ ?_
  · have e : (I'.groupForm none s c f){a.levels}.subst (Fin.append (a.base E) fun j => fs (j.castLE f.isLt.le)) = ψ := by
      simp only [ψ, groupForm, Form.instL_subst, Form.subst_subst]
      congr 1
      funext v
      cases v using Fin.addCases with
      | left v => simp [Subst.comp, Expr.subst, IndArgs.base]
      | right j => simp [Subst.comp, Expr.subst]
    rw [e] at hh
    exact hh
  · funext v
    simp [Subst.comp, embed, Expr.subst]
  · intro v
    cases v using Fin.addCases with
    | right j => simp only [Roles.fields, Fin.append_right]
    | left v =>
      cases v using Fin.addCases with
      | right s =>
        simp only [Roles.fields, Roles.bind, Fin.append_left, Fin.append_right, Role.subst]
        exact Fin.append_right _ _ s
      | left v =>
        simp only [Roles.fields, Roles.bind, Fin.append_left, Role.subst]
        exact Fin.append_left _ _ v

theorem cls_unique (hE : EnvWF E) (h0 : ι.ninsts = 0) (η : Head ζ (.inductive ι)) {ind inst forms}
    (hI : InductiveWF E (other (E.get η).block ind inst forms))
    (hr : ∀ s, TeleEq E (E.get η).block.params ((E.get η).block.indices s) (ind s)) (s c f) :
    (forms none s c f).cls = ((E.get η).block.forms none s c f).cls := by
  have hB : InductiveWF E (E.get η).block := η.blockWF hE
  obtain ⟨φ₁, c₁⟩ := certified_self hB
  obtain ⟨φ₂, c₂⟩ := certified h0 hB hI hr
  have r := certified_recurs hE h0 hB c₁ c₂ s c f
  have r₁ : ((E.get η).block.forms none s c f).Recurs ↔ (φ₁ s c f).Recurs := by
    rw [FormEq.recurs (c₁ s c f).2, groupForm, recurs_subst]
  have r₂ : (forms none s c f).Recurs ↔ (φ₂ s c f).Recurs := by
    rw [FormEq.recurs (c₂ s c f).2, groupForm, recurs_subst]
  by_cases hf : (φ₁ s c f).Recurs
  · have h := η.own_args hE .param
    have hP := hB.paramClosedWF Metalean.Level.param
    have hΓ := (h.fieldTele hE s c).left.appendCtxWF hP
    have ha := h.wkN ((η.own .param).fieldTele E s c)
    have hv := h.fieldVars hE s c hP
    obtain ⟨_, ht⟩ := (TypeEq.ofDefEq (ha.fieldType hE f fun j _ => hv j)).left
    have h₁ := certified_hyp hE hΓ ha c₁ hv f
    have h₂ := certified_hyp hE hΓ ha c₂ hv f
    have e := hyp_cls hE h0 h₂ h₁ (.ofDefEq ht) hΓ (recurs_subst.mpr (recurs_instL.mpr (r₂.mpr (r.mp hf))))
      (recurs_subst.mpr (recurs_instL.mpr (r₁.mpr hf)))
    simpa only [cls_subst, cls_instL] using e
  · have e₁ : ((E.get η).block.forms none s c f).cls = none := by
      by_contra h; exact hf (r₁.mp (recurs_cls.mpr h))
    have e₂ : (forms none s c f).cls = none := by
      by_contra h; exact hf (r.mpr (r₂.mp (recurs_cls.mpr h)))
    rw [e₁, e₂]

end Soulgem.Respell
