/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Syntax.Inductive.LargeElimination

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

structure Projectible (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop where
  ctor_unique : ∀ d, d = c
  no_indices : Fin (ι.nindices s) → False
  allowed : ι.proj s

structure IsStructure (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop
    extends Projectible ι s c where
  eta : ι.eta s

instance : Decidable (Projectible ι s c) :=
  decidable_of_iff ((∀ d : Fin (ι.nctors s), d = c) ∧ (∀ _ : Fin (ι.nindices s), False) ∧ ι.proj s)
    ⟨fun ⟨hc, hi, ha⟩ => ⟨hc, hi, ha⟩, fun h => ⟨h.ctor_unique, h.no_indices, h.allowed⟩⟩

instance : Decidable (IsStructure ι s c) :=
  decidable_of_iff (Projectible ι s c ∧ ι.eta s)
    ⟨fun ⟨hp, he⟩ => ⟨hp, he⟩, fun h => ⟨h.toProjectible, h.eta⟩⟩

namespace Projectible

variable (h : Projectible ι s c)

def indices {α : Sort _} : Fin (ι.nindices s) → α :=
  fun i => (h.no_indices i).elim

end Projectible

namespace IndArgs

variable (a : IndArgs ζ ℓ n ι)

def projType (E : Env ζ) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (maj : Expr ζ ℓ n)
    (f : Fin (ι.nfields s c)) : Expr ζ ℓ n :=
  a.fieldType E s c (fun j => .proj j.val maj) f

def rebuild (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  a.ctor s c fun f => .proj f.val maj

end IndArgs

end Metalean
