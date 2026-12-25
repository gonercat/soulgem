/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Data.Fin

@[expose] public section

namespace Metalean

inductive ConstKind where
  | «axiom»
  | «opaque»
  | «def»

structure GSig where
  nsorts : Nat
  nindices : Fin nsorts → Nat
  nctors : Fin nsorts → Nat
  nfields (s : Fin nsorts) : Fin (nctors s) → Nat

/-- Shape of a block: its own types, which of them may have eta and projections, whether the recursors may go into every sort, and its
container instances. The rules ask for these rights beside their own conditions. -/
inductive IndSig where
  | mk (nlevels nparams : Nat) (types : GSig) (eta proj : Fin types.nsorts → Bool) (elim : Bool) {ninsts : Nat}
    (insts : Fin ninsts → IndSig)

namespace IndSig

@[reducible] def nlevels : IndSig → Nat
  | mk n .. => n

@[reducible] def nparams : IndSig → Nat
  | mk _ n .. => n

@[reducible] def types : IndSig → GSig
  | mk _ _ G .. => G

@[reducible] def eta : (ι : IndSig) → Fin ι.types.nsorts → Bool
  | mk _ _ _ e _ _ _ => e

@[reducible] def proj : (ι : IndSig) → Fin ι.types.nsorts → Bool
  | mk _ _ _ _ p _ _ => p

@[reducible] def elim : IndSig → Bool
  | mk _ _ _ _ _ l _ => l

@[reducible] def ninsts : IndSig → Nat
  | mk (ninsts := n) .. => n

@[reducible] def insts : (ι : IndSig) → Fin ι.ninsts → IndSig
  | mk _ _ _ _ _ _ f => f

abbrev nsorts (ι : IndSig) : Nat := ι.types.nsorts
abbrev nindices (ι : IndSig) : Fin ι.nsorts → Nat := ι.types.nindices
abbrev nctors (ι : IndSig) : Fin ι.nsorts → Nat := ι.types.nctors
abbrev nfields (ι : IndSig) (s : Fin ι.nsorts) : Fin (ι.nctors s) → Nat := ι.types.nfields s

abbrev Grp (ι : IndSig) := Option (Fin ι.ninsts)

@[reducible] def sigOf (ι : IndSig) : ι.Grp → IndSig
  | none => ι
  | some g => ι.insts g

/-- A class: a group and one of its types. The recursor has one motive for each class. -/
abbrev Cls (ι : IndSig) := (g : ι.Grp) × Fin (ι.sigOf g).nsorts

abbrev ar (ι : IndSig) (k : ι.Cls) : Nat := (ι.sigOf k.1).nindices k.2

end IndSig

namespace Eq

@[reducible] def sig : IndSig :=
  .mk 1 2 ⟨1, fun _ => 1, fun _ => 1, fun _ _ => 0⟩ (fun _ => false) (fun _ => false) true (ninsts := 0) nofun

end Eq

inductive Sig where
  | const (kind : ConstKind) (nlevels : Nat)
  | inductive (ι : IndSig)
  | init_quot

abbrev Sig.levels : Sig → Nat
  | .const _ n => n
  | .inductive ι => ι.nlevels
  | .init_quot => 0

inductive Sigs where
  | nil
  | snoc (ζ : Sigs) (sig : Sig)

namespace Sigs

def length : Sigs → Nat
  | .nil => 0
  | .snoc pre _ => pre.length + 1

inductive IsPrefix (ζ : Sigs) : Sigs → Prop
  | refl : IsPrefix ζ ζ
  | step {ζ' : Sigs} {sig : Sig} :
    IsPrefix ζ ζ' → IsPrefix ζ (.snoc ζ' sig)

theorem IsPrefix.trans {ζ₁ ζ₂ ζ₃ : Sigs} (pre₁ : IsPrefix ζ₁ ζ₂) (pre₂ : IsPrefix ζ₂ ζ₃) :
    IsPrefix ζ₁ ζ₃ := by
  induction pre₂ with
  | refl => exact pre₁
  | step _ ih => exact .step ih

structure Prefix (ζ₁ ζ₂ : Sigs) : Type where
  valid : IsPrefix ζ₁ ζ₂

def Prefix.refl {ζ : Sigs} : Prefix ζ ζ := ⟨.refl⟩

def Prefix.step {ζ₁ ζ₂ : Sigs} {sig : Sig} (pre : Prefix ζ₁ ζ₂) :
    Prefix ζ₁ (.snoc ζ₂ sig) := ⟨.step pre.valid⟩

def Prefix.trans {ζ₁ ζ₂ ζ₃ : Sigs} (pre₁ : Prefix ζ₁ ζ₂) (pre₂ : Prefix ζ₂ ζ₃) :
    Prefix ζ₁ ζ₃ := ⟨pre₁.valid.trans pre₂.valid⟩

inductive At (sig : Sig) : Sigs → Nat → Prop
  | here {ζ : Sigs} : At sig (.snoc ζ sig) ζ.length
  | there {ζ : Sigs} {sig₁ : Sig} {p : Nat} :
    At sig ζ p → At sig (.snoc ζ sig₁) p

theorem At.map {ζ₁ ζ₂ : Sigs} {sig : Sig} {p : Nat}
    (pre : IsPrefix ζ₁ ζ₂) (h : At sig ζ₁ p) : At sig ζ₂ p := by
  induction pre with
  | refl => exact h
  | step _ ih => exact .there ih

end Sigs

structure Head (ζ : Sigs) (sig : Sig) where
  position : Nat
  valid : Sigs.At sig ζ position

namespace Head

def here {ζ : Sigs} {sig : Sig} : Head (.snoc ζ sig) sig :=
  ⟨ζ.length, .here⟩

def there {ζ : Sigs} {sig sig₁ : Sig} (η : Head ζ sig) : Head (.snoc ζ sig₁) sig :=
  ⟨η.position, .there η.valid⟩

def map {sig : Sig} {ζ₁ ζ₂ : Sigs} (pre : Sigs.Prefix ζ₁ ζ₂)
    (η : Head ζ₁ sig) : Head ζ₂ sig :=
  ⟨η.position, η.valid.map pre.valid⟩

@[simp] theorem map_refl {ζ : Sigs} {sig : Sig} (η : Head ζ sig) :
    η.map .refl = η := rfl

@[simp] theorem map_map {ζ₁ ζ₂ ζ₃ : Sigs} {sig : Sig} (pre₁ : Sigs.Prefix ζ₁ ζ₂)
    (pre₂ : Sigs.Prefix ζ₂ ζ₃) (η : Head ζ₁ sig) :
    (η.map pre₁).map pre₂ = η.map (pre₁.trans pre₂) := rfl

end Head

end Metalean
