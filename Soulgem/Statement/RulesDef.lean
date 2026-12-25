/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/NormalForm/Evaluation.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Typing/Defs.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Typing/Inversion.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
module

public import Metalean.Typing.Env.Defs

import Metalean.Meta.Judgement

@[expose] public section

namespace Soulgem.Short

open Metalean

variable {ζ : Sigs}

/-- `E[Γ] ⊢ e₁ ≡ e₂ : t`: `e₁` and `e₂` are equal terms of type `t`. `E[Γ] ⊢ e : t` is `E[Γ] ⊢ e ≡ e : t`. -/
judgement Defeq (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ Γ.get v : .sort l
  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {v : Metalean.Var n} {l}
  E[Γ] ⊢ .var v : Γ.get v

  E[Γ] ⊢ e₁ ≡ e₂ : t
  ──────────────────── symm {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t}
  E[Γ] ⊢ e₂ ≡ e₁ : t

  E[Γ] ⊢ e₁ ≡ e₂ : t
  E[Γ] ⊢ e₂ ≡ e₃ : t
  ──────────────────── trans {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ e₃ t}
  E[Γ] ⊢ e₁ ≡ e₃ : t

  ──────────────────── sort {n} {Γ : Ctx ζ ℓ 0 n} {l}
  E[Γ] ⊢ .sort l : .sort (.succ l)

  ──────────────────── const {n nlevels kind} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const kind nlevels)} {ls}
  E[Γ] ⊢ .const η ls : (E.get η).constType{ls}.wkClosed

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (a₁.block E).indexType a₁.levels s a₁.params is₁ i
  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {a₁ a₂ : IndArgs ζ ℓ n ι} {s is₁ is₂}
  E[Γ] ⊢ a₁.ind s is₁ ≡ a₂.ind s is₂ : .sort (a₁.block E).level{a₁.levels}

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  ∀ f, E[Γ] ⊢ fs₁ f ≡ fs₂ f : a₁.fieldType E s c fs₁ f
  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {a₁ a₂ : IndArgs ζ ℓ n ι} {s c fs₁ fs₂}
  E[Γ] ⊢ a₁.ctor s c fs₁ ≡ a₂.ctor s c fs₂ : a₁.ind s (a₁.target E s c fs₁)

  (a₁.block E).ProjAllowed s c f a₁.levels
  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s c f maj₁ maj₂} (h : Projectible ι s c)
  E[Γ] ⊢ .proj (Fin.val f) maj₁ ≡ .proj (Fin.val f) maj₂ : a₁.projType E s c maj₁ f

  (a.block E).ProjAllowed s c f a.levels
  ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p
  ∀ j, E[Γ] ⊢ fs j : a.fieldType E s c fs j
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
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι} {k is₁ is₂ maj₁ maj₂}
  E[Γ] ⊢ F₁.apply k is₁ maj₁ ≡ F₂.apply k is₂ maj₂ :
    Inductive.motiveResult (F₁.motive k) is₁ maj₁

  E[Γ] ⊢ f₁ ≡ f₂ : .forallE t t'
  E[Γ] ⊢ a₁ ≡ a₂ : t
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f₁ f₂ a₁ a₂ t t'}
  E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : t'.inst a₁

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l
  E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t'
  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {l t₁ t₂ e₁' e₂' t'}
  E[Γ] ⊢ .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t'

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁
  E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' : .sort l₂
  ──────────────────── forallE {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t₁ t₂ t₁' t₂'}
  E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' : .sort (.imax l₁ l₂)

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l
  E[Γ] ⊢ e₁ ≡ e₂ : t₁
  ──────────────────── conv {n} {Γ : Ctx ζ ℓ 0 n} {l e₁ e₂ t₁ t₂}
  E[Γ] ⊢ e₁ ≡ e₂ : t₂

  E[Γ.snoc t] ⊢ e' : t'
  E[Γ] ⊢ e : t
  ──────────────────── beta {n} {Γ : Ctx ζ ℓ 0 n} {e t e' t'}
  E[Γ] ⊢ .app (.lam t e') e ≡ e'.inst e : t'.inst e

  E[Γ] ⊢ v : t
  E[Γ] ⊢ e'.inst v : r
  ──────────────────── zeta {n} {Γ : Ctx ζ ℓ 0 n} {t v r e'}
  E[Γ] ⊢ .letE t v e' ≡ e'.inst v : r

  E[Γ] ⊢ e : .forallE t t'
  ──────────────────── eta {n} {Γ : Ctx ζ ℓ 0 n} {e t t'}
  E[Γ] ⊢ .lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t t'

  ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p
  E[Γ] ⊢ maj : a.ind s is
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
  E[Γ] ⊢ F.iotaRhs E g s c fs : F.iotaType E g s c fs
  ──────────────────── iota {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι} {g s c fs}
  E[Γ] ⊢ F.iotaLhs E g s c fs ≡ F.iotaRhs E g s c fs : F.iotaType E g s c fs

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot} {l α₁ α₂ r₁ r₂}
  E[Γ] ⊢ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort ((E.get η).quotLevel l)

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ a₁ ≡ a₂ : α₁
  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot} {l α₁ α₂ r₁ r₂ a₁ a₂}
  E[Γ] ⊢ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂
  E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk
  E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂}
  E[Γ] ⊢ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡
    .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁
  E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁
  ──────────────────── quotInd {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂}
  E[Γ] ⊢ .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁

  E[Γ] ⊢ α : .sort l₁
  E[Γ] ⊢ r : Quot.relType α
  E[Γ] ⊢ β : .sort l₂
  E[Γ] ⊢ f : .forallE α β.wk
  E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f
  E[Γ] ⊢ a : α
  ──────────────────── quotIota {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot} {l₁ l₂ α r β f h a}
  E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡ .app f a : β

  ──────────────────── delta {n nlevels : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const .def nlevels)} {ls}
  E[Γ] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed : (E.get η).constType{ls}.wkClosed

end Soulgem.Short
