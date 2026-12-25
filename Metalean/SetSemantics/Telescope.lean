/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Data.Fin
public import Metalean.SetTheory.ZFC.Aczel.Spine
public import Metalean.SetTheory.ZFC.Sort
public import Metalean.SetTheory.ZFC.Function

@[expose] public section

universe u

namespace Metalean

open ZFSet

abbrev Slots (n : Nat) : Type (u + 1) := Fin n → ZFSet.{u}

namespace Slots

abbrev snoc {n : Nat} (s : Slots n) (x : ZFSet) : Slots (n + 1) :=
  Fin.snoc s x

end Slots

abbrev Domains (n : Nat) := (i : Fin n) → Slots.{u} i.val → ZFSet.{u}

namespace Domains

variable {n : Nat}

def Fits (D : Domains n) (xs : Slots n) : Prop :=
  ∀ i, xs i ∈ D i (fun j => xs (j.castLE i.isLt.le))

variable {D : Domains (n + 1)} {xs : Slots (n + 1)}

theorem Fits.init (h : D.Fits xs) : Fits (Fin.init D) (Fin.init xs) :=
  fun i => h i.castSucc

theorem Fits.last (h : D.Fits xs) : xs (Fin.last n) ∈ D (Fin.last n) (Fin.init xs) :=
  h (Fin.last n)

theorem Fits.snoc {ys : Slots n} {x : ZFSet} (h : Fits (Fin.init D) ys)
    (hx : x ∈ D (Fin.last n) ys) : D.Fits (ys.snoc x) := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    change ys.snoc x (Fin.last n) ∈ D (Fin.last n) (Fin.init (ys.snoc x))
    simpa [Slots.snoc] using hx
  | cast i =>
    change ys.snoc x i.castSucc ∈ D i.castSucc (fun j => ys.snoc x (j.castLE i.isLt.le).castSucc)
    simp only [Slots.snoc, Fin.snoc_castSucc]
    exact h i

noncomputable def fold (F : ZFSet → (ZFSet → ZFSet) → ZFSet) :
    {n : Nat} → Domains n → (Slots n → ZFSet) → ZFSet
  | 0 => fun _ leaf => leaf ![]
  | n + 1 => fun D leaf =>
    fold F (Fin.init D) fun xs => F (D (Fin.last n) xs) fun x => leaf (xs.snoc x)

variable {D : Domains n} {xs : Slots n} {leaf cod : Slots n → ZFSet}

theorem apps_mem {fn : ZFSet} (hf : fn ∈ D.fold Aczel.pi cod) (h : D.Fits xs) :
    Aczel.apps fn xs ∈ cod xs := by
  induction n with
  | zero => rw [Subsingleton.elim xs ![]]; exact hf
  | succ n ih =>
    have hx := Aczel.app_mem (ih (cod := fun ys =>
      Aczel.pi (D (Fin.last n) ys) fun y => cod (ys.snoc y)) hf h.init) h.last
    simpa [Slots.snoc, ← Aczel.apps_snoc] using hx

theorem Fits.apps_lam (h : D.Fits xs) :
    Aczel.apps (D.fold Aczel.lam leaf) xs = leaf xs := by
  induction n with
  | zero => rw [Subsingleton.elim xs ![]]; rfl
  | succ n ih =>
    have he := ih (leaf := fun ys => Aczel.lam (D (Fin.last n) ys) fun y => leaf (ys.snoc y)) h.init
    rw [fold, ← Fin.snoc_init_self xs, Aczel.apps_snoc, he]
    exact Aczel.app_lam h.last

theorem lam_mem_pi (h : ∀ xs, D.Fits xs → leaf xs ∈ cod xs) :
    D.fold Aczel.lam leaf ∈ D.fold Aczel.pi cod := by
  induction n with
  | zero => exact h ![] nofun
  | succ n ih =>
    rw [fold, fold]
    exact ih fun xs hxs => Aczel.lam_mem_pi fun x hx => h _ (Fits.snoc hxs hx)

theorem fold_congr (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hF : ∀ A f₁ f₂, (∀ x ∈ A, f₁ x = f₂ x) → F A f₁ = F A f₂)
    {leaf₁ leaf₂ : Slots n → ZFSet} (h : ∀ xs, D.Fits xs → leaf₁ xs = leaf₂ xs) :
    D.fold F leaf₁ = D.fold F leaf₂ := by
  induction n with
  | zero => exact h ![] nofun
  | succ n ih =>
    simp only [fold]
    exact ih fun xs hxs => hF _ _ _ fun x hx => h _ (Fits.snoc hxs hx)

theorem lam_apps {fn : ZFSet} (hf : fn ∈ D.fold Aczel.pi cod) :
    D.fold Aczel.lam (Aczel.apps fn) = fn := by
  induction n with
  | zero =>
    change Aczel.apps fn ![] = fn
    rfl
  | succ n ih =>
    rw [fold] at hf ⊢
    refine Eq.trans ?_ (ih hf)
    apply fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
    intro xs hxs
    simpa [Slots.snoc] using Aczel.lam_app (apps_mem hf hxs)

theorem pi_mem_truth (h : ∀ xs, cod xs ∈ truth) : D.fold Aczel.pi cod ∈ truth := by
  induction n with
  | zero => exact h ![]
  | succ n ih =>
    rw [fold]
    exact ih fun _ => Aczel.pi_mem_truth fun _ _ => h _

theorem mem_apps_lam {leaf : Slots.{u} n → ZFSet.{u}} {v : ZFSet.{u}} :
    v ∈ Aczel.apps (D.fold Aczel.lam leaf) xs ↔ D.Fits xs ∧ v ∈ leaf xs := by
  classical
  by_cases h : D.Fits xs
  · rw [h.apps_lam]
    exact ⟨fun hv => ⟨h, hv⟩, fun hv => hv.2⟩
  refine ⟨fun hv => ?_, fun hv => absurd hv.1 h⟩
  exfalso
  induction n generalizing v with
  | zero => exact h nofun
  | succ n ih =>
    rw [← Fin.snoc_init_self xs, Domains.fold, Aczel.apps_snoc] at hv
    by_cases hi : Domains.Fits (Fin.init D) (Fin.init xs)
    · rw [hi.apps_lam] at hv
      have ⟨p, hp, he, _⟩ := Aczel.mem_app.mp hv
      have ⟨x, hx, _, _, hpx⟩ := Aczel.mem_lam.mp hp
      rw [hpx, fst_pair] at he
      subst he
      have := hi.snoc hx
      rw [Slots.snoc, Fin.snoc_init_self] at this
      exact h this
    · have ⟨p, hp, _⟩ := Aczel.mem_app.mp hv
      exact ih hi hp

end Domains

end Metalean
