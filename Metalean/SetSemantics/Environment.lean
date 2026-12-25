/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.SetSemantics.Inductive
public import Metalean.Typing.Env.Defs

import Metalean.Typing.Env

@[expose] public section

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet

variable {ζ ζ₁ ζ₂ : Sigs}

def SemEnv.snoc {sig : Sig} (ε : SemEnv.{u} ζ 0)
    (fresh : (Fin sig.levels → Level 0) → sig.Value.{u}) : SemEnv (.snoc ζ sig) 0 where
  get {s} η :=
    if h : η.position = ζ.length then
      have he : s = sig := η.valid.unique (h.symm ▸ Sigs.At.here)
      he.symm ▸ fresh
    else
      ε.get (sig := s) ⟨η.position, by
        have ⟨p, hp⟩ := η
        cases hp with
        | here => exact absurd rfl h
        | there hp => exact hp⟩

@[simp] theorem SemEnv.snoc_here {sig : Sig} (ε : SemEnv.{u} ζ 0)
    (fresh : (Fin sig.levels → Level 0) → sig.Value.{u}) :
    (ε.snoc fresh).get .here = fresh := by
  simp [snoc, Head.here]

@[simp] theorem SemEnv.snoc_there {sig sig₁ : Sig} (ε : SemEnv.{u} ζ 0)
    (fresh : (Fin sig₁.levels → Level 0) → sig₁.Value.{u}) (η : Head ζ sig) :
    (ε.snoc fresh).get η.there = ε.get η := by
  simp [snoc, Head.there, Nat.ne_of_lt η.position_lt]

open scoped Classical in
/-- `a` if it is an element of `T`, otherwise some element of `T` if there is one. -/
noncomputable def pick (a T : ZFSet.{u}) : ZFSet.{u} :=
  if a ∈ T then a else Classical.epsilon fun x => x ∈ T

theorem pick_mem {a T : ZFSet.{u}} (h : ∃ x, x ∈ T) : pick a T ∈ T := by
  unfold pick
  split
  · assumption
  · exact Classical.epsilon_spec h

/-- Wanted values for the axioms and opaque constants, by position and levels. -/
abbrev AxiomValues := Nat → (ℓ : Nat) → (Fin ℓ → Level 0) → ZFSet.{u}

noncomputable def Entry.denote (α : AxiomValues.{u}) (p : Nat) (E : Env ζ) (ε : SemEnv.{u} ζ 0) :
    {sig : Sig} → Entry ζ sig → (Fin sig.levels → Level 0) → sig.Value.{u}
  | _, .axiom (ℓ := ℓ) t, ls => pick (α p ℓ ls) ε[![]]⟦t{ls}⟧
  | _, .opaque (ℓ := ℓ) t, ls => pick (α p ℓ ls) ε[![]]⟦t{ls}⟧
  | _, .def _ e, ls => ε[![]]⟦e{ls}⟧
  | _, .inductive I, ls => I.meaning E ε ls
  | _, .quot _ _, _ => PUnit.unit

theorem Entry.denote_map {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ε₁ : SemEnv.{u} ζ₁ 0} {ε₂ : SemEnv.{u} ζ₂ 0}
    (α : AxiomValues.{u}) (p : Nat) (pre : E₁.Prefix E₂) (hm : SemEnv.Agrees pre.sigs ε₁ ε₂) {sig : Sig}
    (entry : Entry ζ₁ sig) (ls : Fin sig.levels → Level 0) :
    (entry.map pre.sigs).denote α p E₂ ε₂ ls = entry.denote α p E₁ ε₁ ls := by
  cases entry <;> simp only [Entry.map, Entry.denote, ← Expr.map_instL, Expr.denote_map pre.sigs hm]
  exact Inductive.meaning_map pre _ hm ls

/-- `ε` gives every declaration of `E` the value that its entry says. -/
def HasValues (α : AxiomValues.{u}) (E : Env ζ) (ε : SemEnv.{u} ζ 0) : Prop :=
  ∀ {sig : Sig} (η : Head ζ sig) ls, ε.get η ls = (E.get η).denote α η.position E ε ls

theorem EnvWF.exists_values (α : AxiomValues.{u}) {E : Env ζ} (hE : EnvWF E) :
    ∃ ε, HasValues α E ε := by
  induction hE with
  | nil => exact ⟨⟨fun η => nomatch η.valid⟩, fun η => nomatch η.valid⟩
  | @snoc ζ sig E entry _ _ ih =>
    have ⟨ε, h⟩ := ih
    let fresh := entry.denote α ζ.length E ε
    let pre : E.Prefix (E.snoc entry) := .step .refl
    have hm : SemEnv.Agrees pre.sigs ε (ε.snoc fresh) := fun η ls => congrFun (ε.snoc_there fresh η) ls
    refine ⟨ε.snoc fresh, fun η ls => ?_⟩
    cases η using Head.casesSnoc with
    | here =>
      rw [SemEnv.snoc_here, Env.get_here]
      exact (entry.denote_map α _ pre hm ls).symm
    | there η =>
      rw [SemEnv.snoc_there, Env.get_there, h η ls]
      exact ((E.get η).denote_map α _ pre hm ls).symm

end Metalean
