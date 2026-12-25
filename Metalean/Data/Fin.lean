/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* mathlib, Mathlib/Data/Fin/Tuple/Basic.lean
  Copyright (c) 2019 Floris van Doorn. Authors: Floris van Doorn, Yury Kudryashov, Sébastien Gouëzel, Chris Hughes, Antoine Chambert-Loir. Apache 2.0.
* mathlib, Mathlib/Data/Fin/VecNotation.lean
  Copyright (c) 2020 Anne Baanen. Authors: Anne Baanen, Eric Wieser. Apache 2.0.
-/
/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Data.Basic

@[expose] public section

universe u v

namespace Metalean

namespace Fin

open _root_.Fin

section

variable {α : Sort u} {β : Sort v} {n m : Nat}

def init {α : Fin (n + 1) → Sort u} (q : ∀ i, α i) (i : Fin n) : α i.castSucc := q i.castSucc

def snoc (p : Fin n → α) (x : α) (i : Fin (n + 1)) : α := if h : i.val < n then p ⟨i.val, h⟩ else x

def append (a : Fin m → α) (b : Fin n → α) : Fin (m + n) → α := addCases a b

def vecEmpty : Fin 0 → α := elim0

def vecCons (x : α) (p : Fin n → α) (i : Fin (n + 1)) : α := cases x p i

@[simp] theorem snoc_castSucc (p : Fin n → α) (x : α) (i : Fin n) : snoc p x i.castSucc = p i :=
  dite_eq_left i.isLt

@[simp] theorem snoc_last (p : Fin n → α) (x : α) : snoc p x (last n) = x := dite_eq_right (Nat.lt_irrefl n)

@[simp] theorem snoc_zero (p : Fin (n + 1) → α) (x : α) : snoc p x 0 = p 0 := snoc_castSucc p x 0

@[simp] theorem init_snoc (p : Fin n → α) (x : α) : init (snoc p x) = p := funext (snoc_castSucc p x)

theorem init_def (q : Fin (n + 1) → α) : init (fun k => q k) = fun k => q k.castSucc := rfl

@[simp] theorem snoc_comp_castSucc (p : Fin n → α) (x : α) : snoc p x ∘ castSucc = p := init_snoc p x

@[simp] theorem snoc_init_self (q : Fin (n + 1) → α) : snoc (init q) (q (last n)) = q := by
  funext i
  cases i using lastCases <;> simp [init]

theorem comp_snoc (g : α → β) (p : Fin n → α) (x : α) : g ∘ snoc p x = snoc (g ∘ p) (g x) := by
  funext i
  cases i using lastCases <;> simp

@[elab_as_elim] theorem snocCases {motive : (Fin (n + 1) → α) → Prop} (snoc : ∀ p x, motive (snoc p x))
    (q : Fin (n + 1) → α) : motive q := snoc_init_self q ▸ snoc _ _

@[elab_as_elim] theorem snocInduction {motive : ∀ {n : Nat}, (Fin n → α) → Prop} (elim0 : motive Fin.elim0)
    (snoc : ∀ {n} (p : Fin n → α) x, motive p → motive (snoc p x)) : ∀ {n : Nat} (q : Fin n → α), motive q
  | 0, q => (funext nofun : Fin.elim0 = q) ▸ elim0
  | _ + 1, q => snocCases (fun p x => snoc p x (snocInduction elim0 snoc p)) q

@[simp] theorem append_left (p : Fin m → α) (q : Fin n → α) (i : Fin m) : append p q (castAdd n i) = p i :=
  addCases_left i

@[simp] theorem append_left' (p : Fin m → α) (q : Fin n → α) (i : Fin m) :
    append p q (castLE (Nat.le_add_right m n) i) = p i := addCases_left i

@[simp] theorem append_right (p : Fin m → α) (q : Fin n → α) (i : Fin n) : append p q (natAdd m i) = q i :=
  addCases_right i

theorem forall_fin_add {P : Fin (m + n) → Prop} :
    (∀ i, P i) ↔ (∀ i, P (castAdd n i)) ∧ ∀ i, P (natAdd m i) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h => addCases h.1 h.2⟩

@[simp] theorem append_castAdd_natAdd (f : Fin (m + n) → α) :
    append (fun i => f (castAdd n i)) (fun i => f (natAdd m i)) = f := by
  funext i
  cases i using addCases <;> simp

theorem append_snoc (p : Fin m → α) (q : Fin n → α) (x : α) : append p (snoc q x) = snoc (append p q) x := by
  funext i
  cases i using lastCases with
  | last => exact (append_right p _ (last n)).trans ((snoc_last q x).trans (snoc_last _ x).symm)
  | cast i =>
    rw [snoc_castSucc]
    cases i using addCases with
    | left i => exact (append_left p _ i).trans (append_left p q i).symm
    | right i => exact (append_right p _ i.castSucc).trans ((snoc_castSucc q x i).trans (append_right p q i).symm)

instance {α : Fin 0 → Sort u} : Subsingleton (∀ i, α i) := ⟨fun _ _ => funext nofun⟩

theorem empty_eq (p : Fin 0 → α) : p = vecEmpty := funext nofun

@[simp] theorem vecCons_zero (x : α) (p : Fin n → α) : vecCons x p 0 = x := rfl

@[simp] theorem vecCons_succ (x : α) (p : Fin n → α) (i : Fin n) : vecCons x p i.succ = p i := rfl

@[simp] theorem vecCons_one (x : α) (p : Fin (n + 1) → α) : vecCons x p 1 = p 0 := rfl

@[simp] theorem vecCons_two (x : α) (p : Fin (n + 2) → α) : vecCons x p 2 = p 1 := rfl

@[simp] theorem vecCons_three (x : α) (p : Fin (n + 3) → α) : vecCons x p 3 = p 2 := rfl

@[simp] theorem vecCons_fin_one (x : α) (p : Fin 0 → α) (i : Fin 1) : vecCons x p i = x := by
  rw [fin_one_eq_zero i, vecCons_zero]

@[simp] theorem snoc_vecEmpty (x : α) : snoc vecEmpty x = vecCons x vecEmpty :=
  funext fun i => by rw [fin_one_eq_zero i]; rfl

@[simp] theorem snoc_vecCons (x y : α) (p : Fin n → α) : snoc (vecCons y p) x = vecCons y (snoc p x) := by
  funext i
  cases i using cases with
  | zero => exact snoc_castSucc _ x 0
  | succ i =>
    cases i using lastCases with
    | last => exact (snoc_last (n := n + 1) _ x).trans (snoc_last p x).symm
    | cast i => exact (snoc_castSucc (n := n + 1) _ x i.succ).trans (snoc_castSucc p x i).symm

end

end Fin

syntax (name := vecNotation) "![" term,* "]" : term

macro_rules
  | `(![$x:term, $xs:term,*]) => `(Fin.vecCons $x ![$xs,*])
  | `(![$x:term]) => `(Fin.vecCons $x ![])
  | `(![]) => `(Fin.vecEmpty)

@[app_unexpander Fin.vecCons] meta def vecConsUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $x ![$y, $xs,*]) => `(![$x, $y, $xs,*])
  | `($_ $x ![$y]) => `(![$x, $y])
  | `($_ $x ![]) => `(![$x])
  | _ => throw ()

@[app_unexpander Fin.vecEmpty] meta def vecEmptyUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_:ident) => `(![])
  | _ => throw ()

namespace Fin

open _root_.Fin

theorem fun_vecEmpty {α : Type u} {β : Type v} (f : α → β) :
    (fun i => f (![] i)) = ![] := funext nofun

theorem const_fin_one {α : Type u} (a : α) : (fun _ : Fin 1 => a) = ![a] :=
  funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl

theorem fun_vecCons {α : Type u} {β : Type v} {n : Nat} (f : α → β) (a : α)
    (v : Fin n → α) :
    (fun i => f (vecCons a v i)) = vecCons (f a) fun i => f (v i) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp

@[elab_as_elim] theorem strong_induction_on {n : Nat} {P : Fin n → Prop} (i : Fin n)
    (ind : ∀ i, (∀ j, j < i → P j) → P i) : P i :=
  ind i fun j _ => strong_induction_on j ind
termination_by i.val

@[elab_as_elim] def lastInduction
  {motive : {n : Nat} → Fin n → Sort u}
    (last : ∀ n, motive (last n))
    (cast : ∀ {n} (i : Fin n), motive i → motive i.castSucc)
    {n : Nat} (i : Fin n) :
    motive i := by
  induction n with
  | zero => exact elim0 i
  | succ n ih =>
    cases i using lastCases with
    | last => exact last n
    | cast i => exact cast i (ih i)

instance {α : Type u} {n : Nat} : GetElem (Fin n → α) Nat α fun _ i => i < n where
  getElem f i h := f ⟨i, h⟩

instance {α : Type u} {n : Nat} : GetElem? (Fin n → α) Nat α fun _ i => i < n where
  getElem? f i := if h : i < n then some (f ⟨i, h⟩) else none

instance {α : Type u} {n : Nat} : LawfulGetElem (Fin n → α) Nat α fun _ i => i < n where
  getElem?_def f i h := by
    split <;> simp_all

instance {α : Type u} {k : Nat} [DecidableEq α] : DecidableEq (Fin k → α) := fun f g =>
  if h : ∀ i, f i = g i then isTrue (funext h) else isFalse fun he => h fun _ => he ▸ rfl

@[simp] theorem append_zero_right {α : Type u} {m : Nat} (u : Fin m → α) (w : Fin 0 → α) :
    append u w = u :=
  funext fun i => append_left u w i

@[simp] theorem append_castLE_left {α : Sort u} {m n k : Nat}
    (u : Fin m → α) (v : Fin n → α) (h : k ≤ m) (i : Fin k) :
    append u v (i.castLE (Nat.le_trans h (Nat.le_add_right _ _))) = u (i.castLE h) :=
  append_left u v (i.castLE h)

@[simp] theorem append_castLE_right {α : Sort u} {m n k : Nat}
    (u : Fin m → α) (v : Fin n → α) (h : k ≤ n) (i : Fin (m + k)) :
    append u v (i.castLE (Nat.add_le_add_left h m)) =
      append u (fun j => v (j.castLE h)) i := by
  cases i using addCases with
  | left i => exact (append_left u v i).trans (append_left u _ i).symm
  | right i => exact (append_right u v (i.castLE h)).trans (append_right u (fun j => v (j.castLE h)) i).symm

theorem append_comp {α : Type u} {β : Type v} {n m : Nat} (u : Fin m → α) (w : Fin n → α)
    (g : α → β) :
    (fun i => g (append u w i)) = append (fun i => g (u i)) fun i => g (w i) := by
  funext i
  cases i using addCases with
  | left i => rw [append_left, append_left]
  | right i => rw [append_right, append_right]

@[simp] theorem snoc_const {α : Sort u} (n : Nat) (a : α) :
    snoc (fun _ : Fin n => a) a = fun _ => a := by
  funext i
  cases i using lastCases <;> simp

end Fin

end Metalean
