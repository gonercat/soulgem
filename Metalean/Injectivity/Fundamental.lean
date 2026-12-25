/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Injectivity.Iota

import Metalean.Syntax.Inductive.Naturality
import Metalean.Typing.Map

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m}
  {Δ : Ctx ζ ℓ 0 n} {a b A : Expr ζ ℓ m}

private theorem liftSpine_congr {η : Head ζ .init_quot} {u v : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ : Expr ζ ℓ n} (hE : EnvWF E)
    (hα : E[Δ] ⊢ α₁ ≡ α₂ : .sort u) (hr : E[Δ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (hβ : E[Δ] ⊢ β₁ ≡ β₂ : .sort v) (hf : E[Δ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk)
    (hh : E[Δ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead v α₁ r₁ β₁ f₁) :
    liftSpine E Δ η u v α₁ r₁ β₁ f₁ h₁ = liftSpine E Δ η u v α₂ r₂ β₂ f₂ h₂ := by
  unfold liftSpine
  rw [name_eq (.ofDefEq .sortDF) hα, name_eq (.ofDefEq (Quot.relType_congr hα)) hr,
    name_eq (.ofDefEq .sortDF) hβ,
    name_eq (.ofDefEq (.forallEDF hα (hβ.wk α₁) (hβ.wk α₂))) hf,
    name_eq (.ofDefEq (Quot.compatType_congr (hE.eqBlock η) hα hr hβ hf)) hh]

theorem interpret {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E) (pre : Env.Prefix E₀ E)
    (blocks : ∀ {ι} (η : Head ζ₀ (.inductive ι)), Block E Δ (E.get (η.map pre.sigs)).block) :
    Interprets Δ pre := by
  intro m Γ a b A h
  have wk : ∀ {n}, (Subst.wk : Subst ζ₀ ℓ n (n + 1)).map pre.sigs = Subst.wk :=
    fun {_} => rfl
  have bl {m} {ι} (a : IndArgs ζ₀ ℓ m ι) : Blocks E Δ (a.map pre.sigs) := fun g => by
    rw [← IndArgs.grp_map (pre := pre)]
    exact blocks _
  induction h with
    simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, ← Ctx.get_map, ← Entry.constType_map,
      ← Entry.defValue_map, ← Entry.eqHead_map, ← Env.get_map pre, -IndArgs.block_map,
      ← IndArgs.block_map (pre := pre), pre.quotLevel, pre.argsLevel, pre.fieldLevel] at *
  | var _ ih => exact .var ih.eq
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | sortDF => exact .sort _
  | constDF _ ht =>
    refine ⟨.constDF ht.eq, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.const ..), evaluate]
    · simp [eval_eq E Δ (.const ..), evaluate, eval_closed, Expr.wkClosed_subst]
  | @indDF _ _ _ a₁ a₂ _ _ _ hη hl _ _ ip ii =>
    exact .ind (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs) hE (bl a₁ none)
      ⟨congrArg (Head.map pre.sigs) hη, hl, ip⟩ fun i => (ii i).eq
  | @ctorDF _ _ _ a₁ a₂ _ _ _ _ hη hl _ _ _ _ ip jf _ _ =>
    exact .ctor (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs) hE (bl a₁ none)
      ⟨congrArg (Head.map pre.sigs) hη, hl, ip⟩ jf
  | @projDF _ _ _ a₁ a₂ _ _ _ _ _ h hw hη hl _ _ _ ip im it =>
    exact .projDF (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs) hE (bl a₁ none) h (pre.projAllowed hw)
      ⟨congrArg (Head.map pre.sigs) hη, hl, ip⟩ im it
  | @projCtor _ _ _ a _ _ _ _ h hw _ _ _ _ _ ip jf it ij ik =>
    exact .projCtor (a := a.map pre.sigs) hE (bl a none) h (pre.projAllowed hw) ⟨rfl, rfl, ip⟩ jf it.eq ij.eq ik
  | @recrDF _ _ _ F₁ F₂ _ _ _ _ _ hη hl _ hu hr _ _ _ _ _ ip im ic ii ix _ =>
    exact .recr (F₁ := F₁.map pre.sigs) (F₂ := F₂.map pre.sigs) hE (bl F₁.args)
      ⟨⟨congrArg (Head.map pre.sigs) hη, hl, ip⟩, hu, pre.allowed hr, im, ic⟩
      (fun i => by
        have h := ii i
        simp only [Eliminator.map_args, ← IndArgs.grp_map (pre := pre)] at h ⊢
        exact h) ix
  | appDF _ _ _ _ _ ia ib iff ix hi => exact .application ia ib iff ix hi.eq
  | lamDF _ _ _ _ _ ia hB hB' ib hb' => exact .lambda ia hB.eq hB'.eq ib hb'.eq
  | forallEDF _ _ _ ia ib hB' => exact .pi ia ib hB'.eq
  | defeqDF _ _ ia ib => exact .conv ia ib
  | beta _ _ _ _ _ _ ia hB ib ix hi ih => exact .beta ia hB.eq ib ix hi.eq ih
  | zeta _ _ _ _ ht hv hr ih =>
    apply Judgment.ofRight (.zeta ht.eq hv.eq hr.eq ih.eq) ih
    intro σ ρ w
    rw [eval_eq E Δ (.letE ..), evaluate, eval_inst]
  | eta _ _ _ _ _ ha hb hw hk ih => exact .eta ha.eq hb.eq hw.eq hk.eq ih
  | @etaStruct _ _ _ a _ _ _ _ h _ _ _ ip im ir =>
    exact .etaStruct (a := a.map pre.sigs) hE (bl a none) h ⟨rfl, rfl, ip⟩ im ir.eq
  | proofIrrel _ _ _ ip ia ib => exact .proofIrrel ip ia ib
  | @iota _ _ _ F _ _ _ _ hal _ _ _ _ _ _ _ ip im ic jf it il ir =>
    have hal := pre.large hal
    exact .iota (F := F.map pre.sigs) hE (bl F.args) ⟨⟨rfl, rfl, ip⟩, rfl, .inl hal, im, ic⟩ jf hal it il ir
  | @quotDF _ _ η u _ _ _ _ _ _ iα ir =>
    have hα := iα.eq
    have hr := ir.eq
    apply Judgment.ofSort (.quotDF hα hr)
    · intro σ τ ρ w
      rw [eval_eq, eval_eq, evaluate, evaluate]
      have e := quotName_eq (η := η.map pre.sigs) (w.sub hα) (by
        simpa [Quot.relType] using w.sub hr)
      simp only [quotName, Expr.quot.injEq, true_and] at e
      rw [e.1, e.2]
    · intro σ ρ w e
      rw [eval_eq, evaluate, decodeProp_unfold, unpack_pack, restrict]
      simp [e]
  | quotMkDF _ _ _ iα ir ia =>
    have hα := iα.eq
    have hr := ir.eq
    have ha := ia.eq
    refine ⟨.quotMkDF hα hr ha, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.quotMk ..), evaluate, name_eq (w.type hα) (w.sub ha), ia.agrees w]
    · rw [eval_eq E Δ (.quot ..), evaluate, project_unfold, next, unpack_pack, reflect,
        eval_eq E Δ (.quotMk ..), evaluate]
      split <;> rfl
  | @quotLiftDF _ Γ η _ v α _ r _ β _ f _ h₁ h₂ _ _ _ _ _ _ _ _ iα ir ib iff ih ia =>
    have hh : E[Γ.map pre.sigs] ⊢ h₁.map pre.sigs ≡ h₂.map pre.sigs :
        Quot.compatType (E.get (η.map pre.sigs)).eqHead v (α.map pre.sigs) (r.map pre.sigs)
          (β.map pre.sigs) (f.map pre.sigs) := ih.eq
    have h := Defeq.quotLiftDF iα.eq ir.eq ib.eq iff.eq ih.eq ia.eq
    refine ⟨h, fun w => ?_, fun w => ?_⟩
    · have e := name_eq (w.type ib.eq) (w.sub h)
      simp only [eval_eq E Δ (.quotLift ..), evaluate, e,
        ib.agrees w, iff.agrees w, ia.agrees w]
      rw [liftSpine_congr hE (w.sub iα.eq) (by simpa [Quot.relType] using w.sub ir.eq)
        (w.sub ib.eq) (by simpa using w.sub iff.eq)
        (by
          have hs := w.sub hh
          rw [Quot.compatType_subst] at hs
          exact hs), name_eq (.ofDefEq .sortDF) (w.sub iα.eq)]
    · rw [eval_eq E Δ (.quotLift ..), evaluate, project_idempotent]
  | quotIndDF _ _ _ _ _ _ hα hr hβ hf ha ht =>
    refine ⟨.quotIndDF hα.eq hr.eq hβ.eq hf.eq ha.eq ht.eq, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.quotInd ..), evaluate]
    · have e := ht.fixed w
      rw [eval_eq E Δ .prop, evaluate, project_unfold, next, unpack_pack, reflect] at e
      simp at e
      rw [eval_eq E Δ (.quotInd ..), evaluate, ← e, project_decodeProp]
  | @quotIota _ _ η u v α r β f h a _ _ _ _ _ _ _ _ iα ir ib iF ih ia il ik =>
    have hα := iα.eq
    have ha := ia.eq
    have e := Defeq.quotIota hα ir.eq ib.eq iF.eq ih.eq ha il.eq ik.eq
    apply Judgment.ofRight e ik
    intro σ ρ w
    have p := iF.fixed w
    rw [eval_pi] at p
    have t := w.refl.sub ha
    have d := eq_typeName (w.refl.type hα).left
    have eq (b : Expr ζ ℓ n) (hb : E[Δ] ⊢ (a.map pre.sigs).subst σ ≡ b : (α.map pre.sigs).subst σ) :
        app (eval E Δ (f.map pre.sigs) σ ρ) b (eval E Δ (a.map pre.sigs) σ ρ) =
          eval E Δ (.app (f.map pre.sigs) (a.map pre.sigs)) σ ρ := by
      rw [eval_app, app_equation p (d.conv hb.right), app_equation p (d.conv t),
        name_eq d.right.typeEq (d.conv hb)]
    simp only [eval_eq E Δ (.quotLift ..), evaluate, w.refl.name e, eval_eq E Δ (.quotMk ..)]
    split
    · simp only [unpack_pack, liftAt, eq _ (eq_name t)]
      exact ik.fixed w
    · rename_i hu
      have hu : u = .zero := Entry.eq_zero_of_quotLevel (by simpa using hu)
      subst u
      have hA := eq_name (w.refl.sub hα).left
      have ht := Classical.epsilon_spec (p := fun t => E[Δ] ⊢ t : name E Δ (.sort .zero) ((α.map pre.sigs).subst σ))
        ⟨_, .defeqDF hA t⟩
      rw [liftProof, ← ia.empty iα.left w, eq _ (.proofIrrel (w.refl.sub hα).left t (.defeqDF hA.symm ht))]
      exact ik.fixed w
  | @delta _ _ _ η ls _ _ _ ht ih =>
    let η := η.map pre.sigs
    have h := Defeq.delta ht.eq ih.eq
    apply Judgment.ofRight h ih
    intro σ ρ w
    have e := w.refl.name h
    simp only [Expr.subst, Expr.wkClosed_subst] at e
    have k := ih.fixed w
    simp only [eval_closed, Expr.wkClosed_subst] at k
    simp only [eval_eq E Δ (.const ..), evaluate, eval_closed, e]
    have d : constant (fun _ => eval E Δ) η ls (E.get η) =
        eval E Δ (E.get η).defValue{ls} Fin.elim0 ⊥ := by cases E.get η; rfl
    rwa [d]

theorem interpret_prefix {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E) (pre : Env.Prefix E₀ E) :
    Interprets Δ pre ∧ ∀ {ι} (η : Head ζ₀ (.inductive ι)), Block E Δ (E.get (η.map pre.sigs)).block := by
  have blocks {ι} (η : Head ζ₀ (.inductive ι)) : Block E Δ (E.get (η.map pre.sigs)).block := by
    have ⟨ζ₂, E₂, pre₂, I, hl, hi, e⟩ := (hE.comap pre).block_spec pre η
    rw [e]
    have ⟨j, _⟩ := interpret_prefix hE (pre₂.trans pre)
    exact .ofMap (hE.comap (pre₂.trans pre)) j hi
  exact ⟨interpret hE pre blocks, blocks⟩
termination_by ζ₀.length

theorem sound (hE : EnvWF E) (h : E[Γ] ⊢ a ≡ b : A) : Judgment E Δ Γ a b A := by
  simpa [show (Env.Prefix.refl : E.Prefix E).sigs = .refl from rfl] using
    (interpret_prefix (Δ := Δ) hE .refl).1 h

end Metalean
