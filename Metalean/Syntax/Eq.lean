/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Syntax.Inductive.Basic

@[expose] public section

namespace Metalean.Eq

variable {ζ ζ₁ ζ₂ : Sigs}

@[reducible] def block : Inductive ζ sig where
  params := #t[.sort (.param ⟨0, by decide⟩), .var 0]
  types := {
    indices _ := #t[.var 0]
    level := .zero
    fieldLevel _ _ := nofun
    type _ _ := nofun
    target _ _ _ := .var 1 }
  inst := nofun
  forms
    | none => fun _ _ => nofun
    | some g => g.elim0

@[simp] theorem types_level : (@block ζ).types.level = .zero := rfl

@[simp] theorem block_map (pre : Sigs.Prefix ζ₁ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  simp only [Inductive.map, block, Group.map]
  congr 1
  · congr 1
    funext s c f
    exact f.elim0
  · funext g; exact g.elim0
  · funext g s c f
    match g with
    | none => exact f.elim0
    | some g => exact g.elim0

end Metalean.Eq
