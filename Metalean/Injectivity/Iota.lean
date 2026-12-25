/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Injectivity/FieldFamily.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Injectivity/Iota.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Injectivity.Recursive

import Metalean.Syntax.Inductive.Naturality

@[expose] public section

/-! The iota rule. For a proposition with large elimination the value of a constructor is erased; its fields are
found again from the indices of its type. -/

namespace Metalean

open OmegaCompletePartialOrder Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

theorem Level.inst_zero_of_le {k : Nat} {u v : Level k} {us : Param k → Level ℓ} (h : u ≤ v)
    (hz : v{us} = .zero) : u{us} = .zero := by
  apply Level.ext
  intro ν
  have h₁ := h (Level.eval ν ∘ us)
  have h₂ := congrArg (Level.eval ν) hz
  rw [Level.eval_inst] at h₂ ⊢
  simp only [Level.eval_zero] at h₂ ⊢
  omega

/-- Every field is at most as large as the block, or given by an index of the type. -/
def Inductive.Determined (I : Inductive ζ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop :=
  ∀ f, I.types.fieldLevel s c f ≤ I.level ∨ ∃ i, I.types.target s c i = .var (f.natAdd (ι.nparams + ι.nsorts))

/-- An erased constructor determines its fields. -/
theorem erased_fields {a b : IndArgs ζ ℓ m ι} {fs ts : Subst ζ ℓ (ι.nfields s c) m} (hE : EnvWF E)
    (h : (a.block E).Determined s c) (hz : (a.block E).level{a.levels} = .zero)
    (ha : E[Γ] ⊢ a.ctor s c fs : a.ind s (a.target E s c fs))
    (hb : E[Γ] ⊢ b.ctor s c ts : b.ind s (b.target E s c ts))
    (eq : indName E Γ a s (a.target E s c fs) = indName E Γ b s (b.target E s c ts)) (f) :
    E[Γ] ⊢ fs f ≡ ts f : a.fieldType E s c fs f := by
  have ⟨hp, hf₁⟩ := ha.ctor_typed hE
  have ⟨_, hf₂⟩ := hb.ctor_typed hE
  have ⟨_, h₁⟩ := ha.regular
  have ⟨_, h₂⟩ := hb.regular
  have ⟨hargs, hi⟩ := indName_inj hE eq h₁ h₂
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have hself : IndArgsEq E Γ a a := ⟨rfl, rfl, hp⟩
  obtain ⟨f, hlt⟩ := f
  induction f using Nat.strongRecOn with
  | _ f ih =>
  have he := hargs.fieldType hE (s := s) (c := c) (fs₁ := fs) (fs₂ := ts) ⟨f, hlt⟩ fun g hg => ih g.val hg g.isLt
  rcases h ⟨f, hlt⟩ with hl | ⟨i, ht⟩
  · rw [Level.inst_zero_of_le hl hz] at he
    exact .proofIrrel he.left (hf₁ _) (.defeqDF he.symm (hf₂ _))
  · have hi := hi i
    have e {d : IndArgs ζ ℓ m ι} {gs : Subst ζ ℓ (ι.nfields s c) m} (hd : a.head = d.head) :
        d.target E s c gs i = gs ⟨f, hlt⟩ := by
      rw [IndArgs.target, IndArgs.block, ← hd, ht]
      exact Fin.append_right (d.base E) gs ⟨f, hlt⟩
    rw [e rfl, e hargs.head] at hi
    have hσ := hself.fieldSubst hE le_rfl (xs₁ := fs) (xs₂ := fs) hf₁
    have hv := (hB.targets s c i).instLevel a.levels
    rw [ht] at hv
    have hv := (Defeq.var_inv hv).substitution hσ.left
    have hps : Subst.comp (fun p : Fin ι.nparams => .var ((p.castAdd ι.types.nsorts).castAdd (ι.types.nfields s c)))
        (Fin.append (a.base E) fs) = a.params := by
      funext p
      simp [IndArgs.base, Subst.comp, Expr.subst]
    rw [Ctx.instL_append, Ctx.get_subst_append_right] at hv
    simp at hv
    rw [hps] at hv
    refine TypeEq.conv ?_ hi
    simpa [IndArgs.target, IndArgs.fieldType, IndArgs.block, Group.tele] using! hv

section

variable {F : Eliminator ζ ℓ m ι} {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)}
  {fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) m} {ts : Subst ζ ℓ ((ι.sigOf g).nfields s c) n}

theorem erased_values {a : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fs : Subst ζ ℓ (ι.nfields s c) m} (hE : EnvWF E) (j : Block E Δ (a.block E))
    (hargs : IndArgsJudgment E Δ Γ a a) (h : (a.block E).Determined s c)
    (hz : (a.block E).level{a.levels} = .zero) (w : Admissible E Δ Γ σ ρ)
    (hf : ∀ f, Judgment E Δ Γ (fs f) (fs f) (a.fieldType E s c fs f)) :
    (fun f => eval E Δ (fs f) σ ρ) =
      (a.block E).types.erased c fun i => eval E Δ (a.target E s c fs i) σ ρ := by
  funext f
  unfold Group.erased
  split
  · next hx =>
    have e : a.target E s c fs hx.choose = fs f := by
      rw [IndArgs.target, hx.choose_spec]
      exact Fin.append_right (a.base E) fs f
    dsimp only
    rw [e]
  · next hx =>
    have ht := Judgment.fieldType hE j hargs w.source f fun g _ => hf g
    rw [Level.inst_zero_of_le ((h f).resolve_right hx) hz] at ht
    exact (hf f).empty ht w

theorem eliminate_case {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {fs : Subst ζ ℓ (ι.nfields s c) n} {cases : Fin (ι.nctors s) → V ζ ℓ n} {js : Fin (ι.nindices s) → V ζ ℓ n}
    {z : Layer.Spine ζ ℓ n} {xs : Val ζ ℓ n (ι.nfields s c)} {d : V ζ ℓ n} (hE : EnvWF E)
    (ha : E[Δ] ⊢ a.ctor s c fs : a.ind s (a.target E s c fs))
    (hs : (a.block E).level{a.levels} = .zero → (∀ c', c = c') ∧ (a.block E).Determined s c ∧
      xs = (a.block E).types.erased c js)
    (k : ∀ ts, (∀ i, E[Δ] ⊢ fs i ≡ ts i : a.fieldType E s c fs i) → apps (cases c) ts xs = d) :
    eliminate E Δ s cases (indArgsName E Δ a) z (indexNames E Δ a s (a.target E s c fs)) js
      (constructorValue E Δ a s c fs xs) = d := by
  by_cases hz : (a.block E).level{a.levels} = .zero
  · have hF : ¬((indArgsName E Δ a).block E).level{(indArgsName E Δ a).levels}.rel :=
      (Bool.not_eq_true _).mpr (decide_eq_false (Decidable.not_not.mpr hz))
    have ⟨hu, h, hx⟩ := hs hz
    have hex : ∃ v, Matches E Δ s (indArgsName E Δ a) (indexNames E Δ a s (a.target E s c fs)) v :=
      ⟨⟨c, fs⟩, a, ha, rfl⟩
    rw [eliminate, ite_eq_right hF, dite_eq_left hex]
    have hm := hex.choose_spec
    generalize hv : hex.choose = v at hm ⊢
    obtain ⟨c', ts⟩ := v
    obtain rfl := hu c'
    have ⟨b, hb, eq⟩ := hm
    rw [show ((indArgsName E Δ a).block E) = a.block E from rfl, ← hx]
    exact k ts fun i => erased_fields hE h hz ha hb eq.symm i
  · have hF : ((indArgsName E Δ a).block E).level{(indArgsName E Δ a).levels}.rel := decide_eq_true hz
    have hA : (E.get a.head).block.level{a.levels}.rel := decide_eq_true hz
    have ⟨_, hf⟩ := ha.ctor_typed hE
    rw [eliminate, ite_eq_left hF, constructorValue, ite_eq_left hA, major_withFields_ctor, unpack_pack, dataCase]
    simpa [runAt] using k _ fun i => eq_name (hf i)

variable (hE : EnvWF E) (j : Blocks E Δ F.args) (hF : EliminatorJudgment E Δ Γ F F)
  (hf : ∀ f, Judgment E Δ Γ (fs f) (fs f) ((F.args.grp E g).fieldType E s c fs f))
include hE j hF hf

theorem apps_caseBody (w : Admissible E Δ Γ σ ρ)
    (ef : ∀ f, E[Δ] ⊢ (fs f).subst σ ≡ ts f : ((F.args.grp E g).subst σ).fieldType E s c (fs.comp σ) f) :
    apps (eval E Δ (caseBody E F g s c) σ ρ) ts (fun i => eval E Δ (fs i) σ ρ) =
      eval E Δ (F.iotaRhs E g s c fs) σ ρ := by
  let a := F.args.grp E g
  let Ξ := a.fieldTele E s c
  have hq := hF.args.grp hE (j none) w.source g
  have hΞ : TeleJudgment E Δ Γ Ξ := by
    have ht := (j g).tele a.levels s c _ le_rfl
    rw [Ctx.instL_append] at ht
    simpa [Ξ, IndArgs.fieldTele, Group.tele, Ctx.ofEntries_substN] using!
      ht.substN (Judgment.base hE (j g) hq w.source)
  have hw := hΞ.wf.appendCtxWF w.source
  have hx i : Judgment E Δ Γ (fs i) (fs i)
      ((Ξ.proj i).subst (Fin.append Subst.id fun k => fs (k.castLE i.isLt.le))) := by
    simpa [Ξ, a, IndArgs.fieldTele, IndArgs.fieldType, Subst.liftN_comp_append] using! hf i
  have v := w.comp hw (Judgment.extendFamily (Judgment.id (Δ := Δ) w.source) hx)
  have es : Subst.comp (Fin.append (n := (ι.sigOf g).nfields s c) Subst.id fs) σ = Fin.append σ (fs.comp σ) := by simp
  have e : (fun i => eval E Δ (Fin.append (n := (ι.sigOf g).nfields s c) Subst.id fs i) σ ρ) =
      Fin.append ρ fun i => eval E Δ (fs i) σ ρ := by
    funext i
    cases i using Fin.addCases <;> simp [Subst.id, eval_eq E Δ (.var _), evaluate]
  rw [es, e] at v
  have u : Related E Δ (Γ ++ Ξ) (Fin.append σ (fs.comp σ)) (Fin.append σ ts)
      (Fin.append ρ fun i => eval E Δ (fs i) σ ρ) := by
    refine hΞ.related v (SubstEq.extendFamily w.refl.eq fun i => ?_) (by simpa using w.refl)
    have h := ef i
    rw [← IndArgs.fieldType_subst] at h
    simpa [Ξ, a, IndArgs.fieldTele, IndArgs.fieldType, Subst.liftN_comp_append] using! h
  have hb := Approximates.iotaRhs (F₁ := F.subst (Subst.wkN _)) (F₂ := F.subst (Subst.wkN _)) hE hw (j.subst _)
    (Judgment.fieldVars hE w.source j hF.args g s c) evalStep_fix le_rfl (preservesElimination hE Δ) (hF.wkN _)
  have hψ : ((F.subst (Subst.wkN _)).iotaRhs E g s c (Expr.boundVars m _ 0)).subst
      (Fin.append (n := (ι.sigOf g).nfields s c) Subst.id fs) = F.iotaRhs E g s c fs := by
    have hfs : Subst.comp (Expr.boundVars m ((ι.sigOf g).nfields s c) 0)
        (Fin.append (n := (ι.sigOf g).nfields s c) Subst.id fs) = fs := by
      funext i
      simp [Expr.boundVars]
    rw [Eliminator.iotaRhs_subst, hfs]
    simp
  rw [caseBody, hΞ.apps_lam hb.agrees u.right, ← hb.agrees u, ← hψ, eval_subst, es, e]

theorem Judgment.iota (hal : (F.args.block E).LargeElim)
    (ht : Judgment E Δ Γ (F.iotaType E g s c fs) (F.iotaType E g s c fs) (.sort F.level))
    (hl : Judgment E Δ Γ (F.iotaLhs E g s c fs) (F.iotaLhs E g s c fs) (F.iotaType E g s c fs))
    (hr : Judgment E Δ Γ (F.iotaRhs E g s c fs) (F.iotaRhs E g s c fs) (F.iotaType E g s c fs)) :
    Judgment E Δ Γ (F.iotaLhs E g s c fs) (F.iotaRhs E g s c fs) (F.iotaType E g s c fs) := by
  have e := Defeq.iota (F := F) hal (fun p => (hF.args.params p).eq) (fun k => (hF.motives k).eq)
    (fun g s c => (hF.minors g s c).eq) (fun f => (hf f).eq) ht.eq hl.eq hr.eq
  apply ofRight e hr
  intro σ ρ w
  let a := F.args.grp E g
  have hq := hF.args.grp hE (j none) w.source g
  have et : Subst.comp (a.target E s c fs) σ = (a.subst σ).target E s c (fs.comp σ) := a.target_subst ..
  have hy : E[Δ] ⊢ (a.subst σ).ctor s c (fs.comp σ) : (a.subst σ).ind s ((a.subst σ).target E s c (fs.comp σ)) := by
    have h := w.refl.sub (hq.eq.ctor hE fun f => (hf f).eq)
    rw [IndArgs.ind_subst, IndArgs.ctor_subst] at h
    exact et ▸ h
  have hz (hz : (a.block E).level{a.levels} = .zero) : (∀ c', c = c') ∧ (a.block E).Determined s c := by
    rcases hal.2 with h | ⟨h₀, _, hu, hd⟩
    · exfalso
      have hz' : (F.args.block E).level{F.args.levels} = .zero := by
        cases g with
        | none => exact hz
        | some g =>
          have h := congrArg (·{F.args.levels}) ((j none).rule.levels g)
          simp only [a, IndArgs.grp, IndArgs.block] at hz h ⊢
          rw [← h]
          simpa using! hz
      have h := congrArg (Level.eval fun _ => 0) (Level.inst_zero_of_le h hz')
      simp at h
    · cases g with
      | none => exact ⟨hu s c, hd s c⟩
      | some g => exact absurd g.isLt (by simp [h₀])
  have hd : eliminate E Δ s (fun d => eval E Δ (caseBody E F g s d) σ ρ) (indArgsName E Δ (a.subst σ))
      (.recr (canonical E Δ (F.subst σ)) ⟨g, s⟩ (indexNames E Δ (a.subst σ) s ((a.subst σ).target E s c (fs.comp σ)))
        (name E Δ ((a.subst σ).ind s ((a.subst σ).target E s c (fs.comp σ))) ((a.subst σ).ctor s c (fs.comp σ))))
      (indexNames E Δ (a.subst σ) s ((a.subst σ).target E s c (fs.comp σ)))
      (fun i => eval E Δ (a.target E s c fs i) σ ρ)
      (eval E Δ (a.ctor s c fs) σ ρ) = eval E Δ (F.iotaRhs E g s c fs) σ ρ := by
    rw [show eval E Δ (a.ctor s c fs) σ ρ = constructorValue E Δ (a.subst σ) s c (fs.comp σ)
      (fun i => eval E Δ (fs i) σ ρ) from eval_eq E Δ (a.ctor s c fs) σ ρ]
    exact eliminate_case hE hy (fun h => ⟨(hz h).1, (hz h).2, erased_values hE (j g) hq (hz h).2 h w hf⟩)
      fun ts ef => apps_caseBody hE j hF hf w ef
  have hn := w.refl.name e
  have h := hr.fixed w
  rw [Eliminator.iotaType, motiveResult_subst] at hn h
  rw [show eval E Δ (F.iotaLhs E g s c fs) σ ρ = _ from eval_eq E Δ (F.iotaLhs E g s c fs) σ ρ]
  have hrec : evaluate E Δ (fun _ => eval E Δ) σ ρ (F.iotaLhs E g s c fs) =
      recursor E Δ (F.subst σ) ⟨g, s⟩ (fun d => eval E Δ (caseBody E F g s d) σ ρ) (Subst.comp (a.target E s c fs) σ)
        ((a.ctor s c fs).subst σ) (fun i => eval E Δ (a.target E s c fs i) σ ρ)
        (eval E Δ (F.iotaType E g s c fs) σ ρ) (eval E Δ (a.ctor s c fs) σ ρ) := rfl
  rw [hrec]
  simp only [recursor, ← IndArgs.grp_subst, IndArgs.ctor_subst]
  rw [et]
  refine (congrArg (fun x => project E Δ _ (_, x)) hd).trans ?_
  refine Eq.trans ?_ h
  congr 1
  rw [← hn]
  simp only [Eliminator.iotaLhs, Eliminator.apply_subst, IndArgs.ctor_subst]
  rw [et]
  exact congrArg (fun is => project E Δ (name E Δ (motiveResult ((F.motive ⟨g, s⟩).subst σ) is _) _)) et.symm

end

end Metalean
