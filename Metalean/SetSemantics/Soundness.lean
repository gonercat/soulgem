/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

import Metalean.Data.Basic
public import Metalean.SetSemantics.Axioms
public import Metalean.SetSemantics.Environment
public import Metalean.SetSemantics.Quotient
public import Metalean.Typing.Within

import Metalean.Typing.Env

public section

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {N k : Nat} {G : Uses ζ} {A : Nat → Prop}

/-- The value of a constant is in its type; the value of a block is its least fixed point. -/
@[expose] def Typed (E : Env ζ) (ε : SemEnv.{u} ζ 0) : Uses ζ
  | .const _ _, η, ls => ε.get η ls ∈ ε[![]]⟦(E.get η).constType{ls}⟧
  | .inductive _, η, ls => Inductive.Sound E ε η ls
  | .init_quot, _, _ => True

theorem Inductive.Sound.separates {η : Head ζ (.inductive Eq.sig)} {l : Level 0}
    (h : Inductive.Sound E ε η fun _ => l) (hb : (E.get η).block = Eq.block) :
    EqualitySeparates fun b x y =>
      (ε.get η (fun _ => l)).block ![b, x] 0 ![y] := by
  intro α x y _ hraw
  have ⟨V, c, _, _, ht⟩ := h.invert hb hraw
  obtain rfl := Fin.fin_one_eq_zero c
  simpa! [Group.sem, Fin.append, Fin.addCases, Fin.snoc] using congrFun ht 0

section

variable (hE : EnvWF E) (hN : Universes.StrictBelow.{u} N)
  (hdef : ∀ {ℓ : Nat} (η : Head ζ (.const .def ℓ)) ls, ε.get η ls = ε[![]]⟦(E.get η).defValue{ls}⟧)
  (hG : ∀ {sig : Sig} {η : Head ζ sig} {ls}, G η ls → Typed E ε η ls)

include hE hN hdef hG

theorem DefeqIn.sound {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : DefeqIn E N G Γ e₁ e₂ t) (γ : Slots n) (hρ : ε[![]] ⊨ γ : Γ) : ε[γ] ⊨ e₁ ≡ e₂ : t := by
  have hsep (η : Head ζ .init_quot) {l : Level 0} (h : Typed E ε (E.get η).eqHead fun _ => l) :=
    Inductive.Sound.separates h (hE.eqBlock η)
  induction h with
  | @var n Γ v _ _ _ => exact ⟨rfl, hρ.get v⟩
  | symm _ ih => exact (ih γ hρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ γ hρ).trans (ih₂ γ hρ)
  | @sortDF n Γ l hl =>
    refine ⟨rfl, ?_⟩
    simpa! using sort_mem_succ hN hl
  | defeqDF _ _ iht ihe =>
    have ht := iht γ hρ
    have he := ihe γ hρ
    exact ⟨he.eq, ht.eq ▸ he.mem⟩
  | proofIrrel _ _ _ ihp ih₁ ih₂ =>
    have hp := ihp γ hρ
    have h₁ := ih₁ γ hρ
    have h₂ := ih₂ γ hρ
    exact ⟨eq_of_mem_truth hp.mem h₁.mem h₂.mem, h₁.mem⟩
  | @forallEDF n Γ l₁ l₂ t₁ t₂ body₁ body₂ _ _ _ iht ihbody _ =>
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    constructor
    · change Aczel.pi _ _ = Aczel.pi _ _
      rw [← ht.eq]
      exact Aczel.pi_congr fun x hx => (hbody x hx).eq
    · change Aczel.pi _ _ ∈ S_ ((l₁.imax l₂).eval ![])
      rw [Level.eval_imax]
      exact pi_mem_sort_imax ht.mem fun x hx => (hbody x hx).mem
  | @lamDF n Γ _ _ t₁ t₂ body₁ body₂ bt _ _ _ _ _ iht _ _ ihbody _ =>
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    constructor
    · change Aczel.lam _ _ = Aczel.lam _ _
      rw [← ht.eq]
      exact Aczel.lam_congr fun x hx => (hbody x hx).eq
    · exact Aczel.lam_mem_pi fun x hx => (hbody x hx).mem
  | @appDF n Γ _ _ f₁ f₂ a₁ a₂ t bt _ _ _ _ _ _ _ ihf iha _ =>
    have hf := ihf γ hρ
    have ha := iha γ hρ
    constructor
    · exact congrArg₂ Aczel.app hf.eq ha.eq
    · simp
      exact Aczel.app_mem hf.mem ha.mem
  | @beta n Γ _ _ e t body bt _ _ _ _ _ _ _ _ ihbody ihe _ _ =>
    have he := ihe γ hρ
    have hbody := ihbody (γ.snoc ε[γ]⟦e⟧) (hρ.snoc he.mem)
    have heq : ε[γ]⟦Expr.app (.lam t body) e⟧ =
        ε[γ]⟦body.inst e⟧ := by
      simpa! using Aczel.app_lam he.mem
    refine ⟨heq, ?_⟩
    simpa [heq] using hbody.mem
  | zeta _ _ _ _ _ _ _ ihbody =>
    have hbody := ihbody γ hρ
    refine ⟨?_, ?_⟩
    · simp!
    · simpa! using hbody.mem
  | @eta n Γ _ _ e t bt _ _ _ _ _ _ _ _ _ ihe =>
    have he := ihe γ hρ
    have heq : ε[γ]⟦Expr.lam t (.app e.wk (.var (Fin.last n)))⟧ =
        ε[γ]⟦e⟧ := by
      simpa! using Aczel.lam_app he.mem
    exact ⟨heq, heq ▸ he.mem⟩
  | @constDF n ℓ' kind Γ η ls _ _ hg _ =>
    refine ⟨rfl, ?_⟩
    simpa! using hG hg
  | @indDF _ _ _ a₁ _ _ _ _ hη hl _ _ hg ip ii =>
    have hp := SemCtx.params (I := a₁.block E) (ls := a₁.levels) fun p => (ip p γ hρ).mem
    exact ⟨IndArgs.denote_ind_congr hη hl (fun p => (ip p γ hρ).eq) fun i => (ii i γ hρ).eq,
      (hG hg).ind_mem hp fun i => (ii i γ hρ).mem⟩
  | @ctorDF _ _ _ a₁ _ _ _ _ _ hη hl _ _ _ _ hg ip jf _ _ =>
    have hp := SemCtx.params (I := a₁.block E) (ls := a₁.levels) fun p => (ip p γ hρ).mem
    exact ⟨IndArgs.denote_ctor_congr hη hl fun f => (jf f γ hρ).eq, (hG hg).ctor_mem hp fun f => (jf f γ hρ).mem⟩
  | @projDF _ _ _ a₁ _ _ _ _ _ _ h hw _ _ _ _ _ hg ip im _ =>
    have hp := SemCtx.params (I := a₁.block E) (ls := a₁.levels) fun p => (ip p γ hρ).mem
    have hm := im γ hρ
    exact ⟨by simp only [Expr.denote, hm.eq], (hG hg).proj_mem hp h hw hm.mem⟩
  | @projCtor _ _ _ a _ _ _ _ _ hw _ _ _ _ _ hg ip jf _ _ ij =>
    have hp := SemCtx.params (I := a.block E) (ls := a.levels) fun p => (ip p γ hρ).mem
    have he := (hG hg).proj_ctor hp hw fun f => (jf f γ hρ).mem
    exact ⟨he, he ▸ (ij γ hρ).mem⟩
  | @recrDF _ _ _ F₁ _ _ _ _ _ _ hη hl _ _ hr _ _ _ _ _ hg ip im ic ii ix _ =>
    have hp := SemCtx.params (I := F₁.args.block E) (ls := F₁.args.levels) fun p => (ip p γ hρ).mem
    exact ⟨Eliminator.denote_apply_congr hη hl (fun p => (ip p γ hρ).eq) (fun g s c => (ic g s c γ hρ).eq)
        (fun i => (ii i γ hρ).eq) (ix γ hρ).eq,
      (hG hg).recr_mem hp hr (fun k => (im k γ hρ).mem) (fun g s c => (ic g s c γ hρ).mem) (ix γ hρ).mem⟩
  | quotDF _ _ ihα ihr => exact .quot _ (ihα γ hρ) (ihr γ hρ)
  | quotMkDF _ _ _ ihα ihr iha => exact .quotMk (ihα γ hρ) (ihr γ hρ) (iha γ hρ)
  | quotLiftDF _ _ _ _ _ _ hg _ _ _ ihf ihh iha =>
    exact .quotLift (hsep _ (hG hg)) (ihf γ hρ) (ihh γ hρ) (iha γ hρ)
  | quotIndDF _ _ _ _ _ _ _ _ ihβ ihf iha _ =>
    exact .quotInd (ihβ γ hρ) (ihf γ hρ) (iha γ hρ)
  | quotIota _ _ _ _ _ _ _ _ hg _ _ _ _ ihh iha ihlift _ =>
    exact ⟨SemDefeq.quotIota (hsep _ (hG hg)) (ihh γ hρ) (iha γ hρ),
      (ihlift γ hρ).mem⟩
  | @iota _ _ _ F _ _ _ _ hl _ _ _ _ _ _ _ hg ip _ _ jf _ il _ =>
    have hp := SemCtx.params (I := F.args.block E) (ls := F.args.levels) fun p => (ip p γ hρ).mem
    exact ⟨(hG hg).iota hp hl fun f => (jf f γ hρ).mem, (il γ hρ).mem⟩
  | @etaStruct _ _ _ a _ _ _ _ h _ _ _ hg ip ix _ =>
    have hp := SemCtx.params (I := a.block E) (ls := a.levels) fun p => (ip p γ hρ).mem
    have he := (hG hg).rebuild hp h.toProjectible (ix γ hρ).mem
    exact ⟨he, he.symm ▸ (ix γ hρ).mem⟩
  | @delta _ _ _ η ls _ _ _ hg _ _ =>
    exact ⟨by simpa! using hdef η ls, by simpa! using hG hg⟩

theorem BlockIn.rule_sound {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (h : BlockIn E N G (E.get η).block ls) (hv : ε.get η ls = (E.get η).block.meaning E ε ls) :
    Inductive.Sound E ε η ls where
  value := hv
  rule := ⟨_, Sem.instL (J := fun Γ a b t => DefeqIn E N G Γ a b t) ls fun h => h.sound hE hN hdef hG, h.rule,
    fun g => (ContainerOK.instL ls).mp (Inductive.Sound.container (hG (h.insts g)))⟩

end

open ClassicalEnv in
theorem StandardType.nonempty (hG : ∀ {sig : Sig} {η : Head ζ sig} {ls}, G η ls → Typed E ε η ls)
    {T : Expr ζ 0 0} (h : StandardType E G T) : ∃ v, v ∈ ε[![]]⟦T⟧ := by
  cases h with
  | quotSound us hb hg => exact quotSound_valid (hG hg) hb
  | propext us hb hb' hg hg' => exact propext_valid (hG hg) hb (hG hg') hb'
  | choice us hb hg => exact classicalChoice_valid (hG hg) hb

/-- An axiom at a position in `A` has a type with an element. -/
@[expose] def AxiomsHold (E : Env ζ) (ε : SemEnv.{u} ζ 0) (A : Nat → Prop) : Prop :=
  ∀ {ℓ : Nat} (η : Head ζ (.const .axiom ℓ)) (ls : Param ℓ → Level 0),
    A η.position → ∃ v, v ∈ ε[![]]⟦(E.get η).constType{ls}⟧

variable {α : AxiomValues.{u}} (hE : EnvWF E) (hε : HasValues α E ε) (hA : AxiomsHold E ε A)

include hE hε hA

theorem Good.typed (hk : Universes.StrictBelow.{u} k) {sig : Sig} {η : Head ζ sig}
    {ls : Fin sig.levels → Level 0} (h : Good E A k η ls) : Typed E ε η ls := by
  have hdef {ℓ : Nat} (η : Head ζ (.const .def ℓ)) ls : ε.get η ls = ε[![]]⟦(E.get η).defValue{ls}⟧ := by
    rw [hε η ls]
    cases E.get η
    rfl
  induction k generalizing sig with
  | zero => exact h.elim
  | succ k ih =>
    have hk := hk.mono (Nat.le_succ k)
    have hG {sig : Sig} {η : Head ζ sig} {ls} := ih hk (η := η) (ls := ls)
    change EntryIn E k (Good E A k) A η.position (E.get η) ls at h
    have hv := hε η ls
    generalize he : E.get η = entry at h hv
    cases h with
    | @assumed _ _ ls ha =>
      have ht := hA η ls ha
      simp only [Typed, hv, he] at ht ⊢
      exact pick_mem ht
    | standard hT ht =>
      have ⟨v, hm⟩ := hT.nonempty hG
      simp only [Typed, hv, he]
      exact pick_mem ⟨v, (ht.sound hE hk hdef hG ![] .nil).eq ▸ hm⟩
    | «opaque» e h =>
      simp only [Typed, hv, he]
      exact pick_mem ⟨_, (h.sound hE hk hdef hG ![] .nil).mem⟩
    | «def» h =>
      simp only [Typed, hv, he]
      exact (h.sound hE hk hdef hG ![] .nil).mem
    | @«inductive» ι I _ h =>
      obtain rfl : (E.get η).block = I := by rw [he]; rfl
      exact h.rule_sound hE hk hdef hG hv
    | quot => trivial

/-- A derivation within `k` holds in sets if the first `k` universes are strictly increasing. -/
theorem Within.sound (hk : Universes.StrictBelow.{u} k) {n : Nat} {Γ : Ctx ζ 0 0 n} {e₁ e₂ t : Expr ζ 0 n}
    (h : Within E A k Γ e₁ e₂ t) (γ : Slots n) (hγ : ε[![]] ⊨ γ : Γ) : ε[γ] ⊨ e₁ ≡ e₂ : t :=
  DefeqIn.sound hE hk (fun η ls => by rw [hε η ls]; cases E.get η; rfl) (Good.typed hE hε hA hk) h γ hγ

omit hE hε hA in
@[simp] theorem Expr.denote_falseTy {ν : Param 0 → Nat}
    {ε : SemEnv ζ 0} {γ : Slots 0} :
    ε[ν; γ]⟦.falseTy⟧ = ∅ :=
  Aczel.pi_truth_id_eq_falsum

end Metalean
