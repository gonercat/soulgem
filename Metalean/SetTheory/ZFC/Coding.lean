/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Data.Fin
public import Metalean.SetTheory.ZFC.Function

@[expose] public section

universe u

namespace Metalean.ZFSet

variable {n : Nat}

noncomputable def encode : {n : Nat} → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0 => fun _ => ∅
  | n + 1 => fun values => pair (encode (Fin.init values)) (values (Fin.last n))

theorem encode_injective {values₁ values₂ : Fin n → ZFSet}
    (h : encode values₁ = encode values₂) : values₁ = values₂ := by
  induction n with
  | zero => exact funext nofun
  | succ n ih =>
    have ⟨hinit, hlast⟩ := pair_inj.mp h
    rw [← Fin.snoc_init_self values₁, ← Fin.snoc_init_self values₂, ih hinit, hlast]

theorem encode_length {m : Nat} {xs₁ : Fin m → ZFSet.{u}} {xs₂ : Fin n → ZFSet.{u}}
    (h : encode xs₁ = encode xs₂) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact (pair_ne_empty _ _ h.symm).elim
  | succ m ih =>
    cases n with
    | zero => exact (pair_ne_empty _ _ h).elim
    | succ n => exact congrArg Nat.succ (ih (pair_inj.mp h).1)

theorem encode_sigma_injective : Function.Injective (fun xs : (n : Nat) × (Fin n → ZFSet.{u}) => encode xs.2) :=
  fun ⟨m, fs⟩ ⟨n, gs⟩ h => by
    obtain rfl := encode_length h
    exact congrArg (Sigma.mk m) (encode_injective h)

noncomputable def numeral : Nat → ZFSet
  | 0 => ∅
  | n + 1 => {numeral n}

@[simp] theorem numeral_zero : numeral 0 = ∅ := by
  rw [numeral]

theorem numeral_succ_ne_empty (n : Nat) : numeral (n + 1) ≠ ∅ := fun h =>
  notMem_empty (numeral n) (h ▸ mem_singleton.mpr rfl)

theorem numeral_injective {n m : Nat} (h : numeral m = numeral n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact absurd h.symm (numeral_succ_ne_empty n)
  | succ m ih =>
    cases n with
    | zero => exact absurd h (numeral_succ_ne_empty m)
    | succ n => exact congrArg (· + 1) (ih (singleton_inj.mp h))

end Metalean.ZFSet
