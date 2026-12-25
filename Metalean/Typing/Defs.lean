/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Syntax.Structure

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean

variable {ζ : Sigs}

set_option hygiene false in
notation:65 E "[" Γ "]" " ⊢ " e₁:51 " ≡ " e₂:51 " : " t:lead => Defeq E Γ e₁ e₂ t
set_option hygiene false in
notation:65 E "[" Γ "]" " ⊢ " e:51 " : " t:lead => Defeq E Γ e e t

judgement Defeq (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ Γ.get v : .sort l
  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {v : Var n} {l}
  E[Γ] ⊢ .var v : Γ.get v

  E[Γ] ⊢ e₁ ≡ e₂ : t
  ──────────────────── symm {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t}
  E[Γ] ⊢ e₂ ≡ e₁ : t

  E[Γ] ⊢ e₁ ≡ e₂ : t
  E[Γ] ⊢ e₂ ≡ e₃ : t
  ──────────────────── trans {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ e₃ t}
  E[Γ] ⊢ e₁ ≡ e₃ : t

  ──────────────────── sortDF {n} {Γ : Ctx ζ ℓ 0 n} {l}
  E[Γ] ⊢ .sort l : .sort (.succ l)

  E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l
  ──────────────────── constDF {n nlevels kind} {Γ : Ctx ζ ℓ 0 n}
    {η : Head ζ (.const kind nlevels)} {ls l}
  E[Γ] ⊢ .const η ls : (E.get η).constType{ls}.wkClosed

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (a₁.block E).indexType a₁.levels s a₁.params is₁ i
  ──────────────────── indDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s is₁ is₂}
  E[Γ] ⊢ a₁.ind s is₁ ≡ a₂.ind s is₂ : .sort (a₁.block E).level{a₁.levels}

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  ∀ f, E[Γ] ⊢ fs₁ f ≡ fs₂ f : a₁.fieldType E s c fs₁ f
  ∀ f, E[Γ] ⊢ a₁.fieldType E s c fs₁ f ≡ a₂.fieldType E s c fs₂ f :
    .sort ((a₁.block E).types.fieldLevel s c f){a₁.levels}
  E[Γ] ⊢ a₁.ind s (a₁.target E s c fs₁) ≡ a₂.ind s (a₂.target E s c fs₂) :
    .sort (a₁.block E).level{a₁.levels}
  ──────────────────── ctorDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s c fs₁ fs₂}
  E[Γ] ⊢ a₁.ctor s c fs₁ ≡ a₂.ctor s c fs₂ : a₁.ind s (a₁.target E s c fs₁)

  (a₁.block E).ProjAllowed s c f a₁.levels
  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices
  E[Γ] ⊢ a₁.projType E s c maj₁ f ≡ a₂.projType E s c maj₂ f :
    .sort ((a₁.block E).types.fieldLevel s c f){a₁.levels}
  ──────────────────── projDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s c f maj₁ maj₂} (h : Projectible ι s c)
  E[Γ] ⊢ .proj (Fin.val f) maj₁ ≡ .proj (Fin.val f) maj₂ : a₁.projType E s c maj₁ f

  (a.block E).ProjAllowed s c f a.levels
  ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p
  ∀ j, E[Γ] ⊢ fs j : a.fieldType E s c fs j
  E[Γ] ⊢ a.projType E s c (a.ctor s c fs) f : .sort ((a.block E).types.fieldLevel s c f){a.levels}
  E[Γ] ⊢ .proj (Fin.val f) (a.ctor s c fs) : a.projType E s c (a.ctor s c fs) f
  E[Γ] ⊢ fs f : a.projType E s c (a.ctor s c fs) f
  ──────────────────── projCtor {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a : IndArgs ζ ℓ n ι} {s c f fs} (h : Projectible ι s c)
  E[Γ] ⊢ .proj (Fin.val f) (a.ctor s c fs) ≡ fs f : a.projType E s c (a.ctor s c fs) f

  F₁.args.head = F₂.args.head
  F₁.args.levels = F₂.args.levels
  ∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
    (F₁.args.block E).paramType F₁.args.levels F₁.args.params p
  F₁.level = F₂.level
  (F₁.args.block E).RecAllowed F₁.level
  ∀ k, E[Γ] ⊢ F₁.motive k ≡ F₂.motive k : F₁.motiveType E k
  ∀ g s c, E[Γ] ⊢ F₁.minor g s c ≡ F₂.minor g s c : F₁.minorType E g s c
  ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : ((F₁.args.grp E k.1).block E).indexType
    (F₁.args.grp E k.1).levels k.2 (F₁.args.grp E k.1).params is₁ i
  E[Γ] ⊢ maj₁ ≡ maj₂ : (F₁.args.grp E k.1).ind k.2 is₁
  E[Γ] ⊢ Inductive.motiveResult (F₁.motive k) is₁ maj₁ ≡
    Inductive.motiveResult (F₂.motive k) is₂ maj₂ : .sort F₁.level
  ──────────────────── recrDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F₁ F₂ : Eliminator ζ ℓ n ι} {k is₁ is₂ maj₁ maj₂}
  E[Γ] ⊢ F₁.apply k is₁ maj₁ ≡ F₂.apply k is₂ maj₂ :
    Inductive.motiveResult (F₁.motive k) is₁ maj₁

  E[Γ] ⊢ t : .sort l₁
  E[Γ.snoc t] ⊢ t' : .sort l₂
  E[Γ] ⊢ f₁ ≡ f₂ : .forallE t t'
  E[Γ] ⊢ a₁ ≡ a₂ : t
  E[Γ] ⊢ t'.inst a₁ ≡ t'.inst a₂ : .sort l₂
  ──────────────────── appDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ f₁ f₂ a₁ a₂ t t'}
  E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : t'.inst a₁

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁
  E[Γ.snoc t₁] ⊢ t' : .sort l₂
  E[Γ.snoc t₂] ⊢ t' : .sort l₂
  E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t'
  E[Γ.snoc t₂] ⊢ e₁' ≡ e₂' : t'
  ──────────────────── lamDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t₁ t₂ e₁' e₂' t'}
  E[Γ] ⊢ .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t'

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁
  E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' : .sort l₂
  E[Γ.snoc t₂] ⊢ t₁' ≡ t₂' : .sort l₂
  ──────────────────── forallEDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t₁ t₂ t₁' t₂'}
  E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' : .sort (.imax l₁ l₂)

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l
  E[Γ] ⊢ e₁ ≡ e₂ : t₁
  ──────────────────── defeqDF {n} {Γ : Ctx ζ ℓ 0 n} {l e₁ e₂ t₁ t₂}
  E[Γ] ⊢ e₁ ≡ e₂ : t₂

  E[Γ] ⊢ t : .sort l₁
  E[Γ.snoc t] ⊢ t' : .sort l₂
  E[Γ.snoc t] ⊢ e' : t'
  E[Γ] ⊢ e : t
  E[Γ] ⊢ t'.inst e : .sort l₂
  E[Γ] ⊢ e'.inst e : t'.inst e
  ──────────────────── beta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ e t e' t'}
  E[Γ] ⊢ .app (.lam t e') e ≡ e'.inst e : t'.inst e

  E[Γ] ⊢ t : .sort l₁
  E[Γ] ⊢ v : t
  E[Γ] ⊢ r : .sort l₂
  E[Γ] ⊢ e'.inst v : r
  ──────────────────── zeta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t v r e'}
  E[Γ] ⊢ .letE t v e' ≡ e'.inst v : r

  E[Γ] ⊢ t : .sort l₁
  E[Γ.snoc t] ⊢ t' : .sort l₂
  E[Γ.snoc t] ⊢ t.wk : .sort l₁
  E[Γ.snoc t] ⊢ e.wk : .forallE t.wk (t'.wkFrom n)
  E[Γ] ⊢ e : .forallE t t'
  ──────────────────── eta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ e t t'}
  E[Γ] ⊢ .lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t t'

  ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p
  E[Γ] ⊢ maj : a.ind s is
  E[Γ] ⊢ a.rebuild s c maj : a.ind s is
  ──────────────────── etaStruct {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a : IndArgs ζ ℓ n ι} {s c is maj} (h : IsStructure ι s c)
  E[Γ] ⊢ a.rebuild s c maj ≡ maj : a.ind s is

  E[Γ] ⊢ p : .prop
  E[Γ] ⊢ h₁ : p
  E[Γ] ⊢ h₂ : p
  ──────────────────── proofIrrel {n} {Γ : Ctx ζ ℓ 0 n} {p h₁ h₂}
  E[Γ] ⊢ h₁ ≡ h₂ : p

  (F.args.block E).LargeElim
  ∀ p, E[Γ] ⊢ F.args.params p : (F.args.block E).paramType F.args.levels F.args.params p
  ∀ k, E[Γ] ⊢ F.motive k : F.motiveType E k
  ∀ g s c, E[Γ] ⊢ F.minor g s c : F.minorType E g s c
  ∀ f, E[Γ] ⊢ fs f : (F.args.grp E g).fieldType E s c fs f
  E[Γ] ⊢ F.iotaType E g s c fs : .sort F.level
  E[Γ] ⊢ F.iotaLhs E g s c fs : F.iotaType E g s c fs
  E[Γ] ⊢ F.iotaRhs E g s c fs : F.iotaType E g s c fs
  ──────────────────── iota {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F : Eliminator ζ ℓ n ι} {g s c fs}
  E[Γ] ⊢ F.iotaLhs E g s c fs ≡ F.iotaRhs E g s c fs : F.iotaType E g s c fs

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  ──────────────────── quotDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot} {l α₁ α₂ r₁ r₂}
  E[Γ] ⊢ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort ((E.get η).quotLevel l)

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ a₁ ≡ a₂ : α₁
  ──────────────────── quotMkDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l α₁ α₂ r₁ r₂ a₁ a₂}
  E[Γ] ⊢ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂
  E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk
  E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁
  ──────────────────── quotLiftDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂}
  E[Γ] ⊢ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡
    .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁
  E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁
  E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop
  ──────────────────── quotIndDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂}
  E[Γ] ⊢ .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁

  E[Γ] ⊢ α : .sort l₁
  E[Γ] ⊢ r : Quot.relType α
  E[Γ] ⊢ β : .sort l₂
  E[Γ] ⊢ f : .forallE α β.wk
  E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f
  E[Γ] ⊢ a : α
  E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) : β
  E[Γ] ⊢ .app f a : β
  ──────────────────── quotIota {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l₁ l₂ α r β f h a}
  E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡ .app f a : β

  E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u
  E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed :
    (E.get η).constType{ls}.wkClosed
  ──────────────────── delta {n nlevels : Nat} {Γ : Ctx ζ ℓ 0 n}
    {η : Head ζ (.const .def nlevels)} {ls u}
  E[Γ] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
    (E.get η).constType{ls}.wkClosed

namespace Defeq

@[app_unexpander Defeq]
meta def unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ $e₁ $e₂ $t) =>
    if e₁ == e₂ then
      `($E[$Γ] ⊢ $e₁ : $t)
    else
      `($E[$Γ] ⊢ $e₁ ≡ $e₂ : $t)
  | _ => throw ()

variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}

theorem left :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ e₁ : t :=
  fun h => h.trans h.symm

theorem right :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ e₂ : t :=
  fun h => h.symm.trans h

end Defeq

section

variable {E : Env ζ} {ℓ n m : Nat} {Γ Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m}

structure IndArgsEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) {ι : IndSig} (a₁ a₂ : IndArgs ζ ℓ n ι) : Prop where
  head : a₁.head = a₂.head
  levels : a₁.levels = a₂.levels
  params : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p

theorem Defeq.regular {e₁ e₂ t : Expr ζ ℓ n} :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    ∃ l : Level ℓ, E[Γ] ⊢ t : .sort l := by
  intro h
  induction h with
  | var ht => exact ⟨_, ht⟩
  | symm _ ih => exact ih
  | trans _ _ ih₁ => exact ih₁
  | sortDF => exact ⟨_, .sortDF⟩
  | constDF htype => exact ⟨_, htype.left⟩
  | indDF => exact ⟨_, .sortDF⟩
  | ctorDF _ _ _ _ _ htype => exact ⟨_, htype.left⟩
  | projDF _ _ _ _ _ _ ht => exact ⟨_, ht.left⟩
  | projCtor _ _ _ _ ht => exact ⟨_, ht⟩
  | recrDF _ _ _ _ _ _ _ _ _ htype => exact ⟨_, htype.left⟩
  | appDF _ _ _ _ htype => exact ⟨_, htype.left⟩
  | lamDF ht ht' => exact ⟨_, .forallEDF ht.left ht' ht'⟩
  | forallEDF => exact ⟨_, .sortDF⟩
  | defeqDF ht => exact ⟨_, ht.right⟩
  | beta _ _ _ _ htype => exact ⟨_, htype⟩
  | zeta _ _ htype => exact ⟨_, htype⟩
  | eta ht ht' => exact ⟨_, .forallEDF ht ht' ht'⟩
  | etaStruct _ _ _ _ _ ihmaj => exact ihmaj
  | proofIrrel hp => exact ⟨_, hp⟩
  | iota _ _ _ _ _ htype => exact ⟨_, htype⟩
  | quotDF => exact ⟨_, .sortDF⟩
  | quotMkDF hα hr =>
    exact ⟨_, .quotDF hα.left hr.left⟩
  | quotLiftDF _ _ hβ => exact ⟨_, hβ.left⟩
  | quotIndDF _ _ _ _ _ htype => exact ⟨_, htype.left⟩
  | quotIota _ _ hβ => exact ⟨_, hβ.left⟩
  | delta htype => exact ⟨_, htype⟩

def SubstEq (E : Env ζ) {ℓ n m : Nat} (Γ₁ : Ctx ζ ℓ 0 n) (Γ₂ : Ctx ζ ℓ 0 m)
    (σ₁ σ₂ : Subst ζ ℓ n m) : Prop :=
  ∀ v : Var n, E[Γ₂] ⊢ σ₁ v ≡ σ₂ v : (Γ₁.get v).subst σ₁

notation:65 E "[" Γ₂ "]" " ⊢ " σ₁:51 " ≡ " σ₂:51 " ⊣ " Γ₁:51 => SubstEq E Γ₁ Γ₂ σ₁ σ₂

@[app_unexpander SubstEq]
meta def SubstEq.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ₁ $Γ₂ $σ₁ $σ₂) => `($E[$Γ₂] ⊢ $σ₁ ≡ $σ₂ ⊣ $Γ₁)
  | _ => throw ()

def SubstWF (E : Env ζ) {ℓ n m : Nat} (Γ₁ : Ctx ζ ℓ 0 n) (Γ₂ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ n m) : Prop :=
  SubstEq E Γ₁ Γ₂ σ σ

notation:65 E "[" Γ₂ "]" " ⊢ " σ:51 " ⊣ " Γ₁:51 => SubstWF E Γ₁ Γ₂ σ

@[app_unexpander SubstWF]
meta def SubstWF.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ₁ $Γ₂ $σ) => `($E[$Γ₂] ⊢ $σ ⊣ $Γ₁)
  | _ => throw ()

theorem SubstEq.left {σ₁ σ₂ : Subst ζ ℓ n m} :
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    E[Γ₂] ⊢ σ₁ ⊣ Γ₁ :=
  fun h v => (h v).left

@[implicit_reducible] def IsType (E : Env ζ) {ℓ n : Nat}
    (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Prop :=
  ∃ u, E[Γ] ⊢ t : .sort u

notation:65 E "[" Γ "]" " ⊢ " t:51 " typ" => IsType E Γ t

def CtxWF (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) : Prop :=
  Γ.Forall fun Γ₁ t => E[Γ₁] ⊢ t typ

notation:65 E "[" Γ "]" " ⊢ " "ok" => CtxWF E Γ

variable (E) {ι : IndSig} (I : Inductive ζ ι)

def TeleWF (P : Level ℓ → Prop) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n m) : Prop :=
  Δ.Forall fun Δ' t => ∃ u, P u ∧ E[Γ ++ Δ'] ⊢ t : .sort u

def Inductive.IdxWF (Γ : Ctx ζ ℓ 0 n) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Prop :=
  ∀ i, E[Γ] ⊢ is i : I.indexType ls s ps is i

end

end Metalean
