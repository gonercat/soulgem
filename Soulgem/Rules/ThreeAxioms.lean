module

public import Soulgem.Rules.LeanRules
import all Init.Prelude

/-! The statements of the three axioms and of the types they speak about. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)

/-- `E` declares the block `B`, however the universe levels of the fields are written: `l i` is the level of the `i`-th field. -/
def Declares (E : Env) (B : (Nat → Level) → Block) : Prop := ∃ l, .induct (B l) ∈ E

/-- `structure Iff (a b : Prop) : Prop where (mp : a → b) (mpr : b → a)` -/
def iffBlock (l : Nat → Level) : Block where
  univs := 0
  params := [sort .zero, sort .zero]
  level := .zero
  own := [{ name := `Iff, indices := [], hasProj := true, hasEta := true,
            ctors := [⟨`Iff.intro, [⟨pi (var 2) (var 2), l 0, none⟩, ⟨pi (var 2) (var 4), l 1, none⟩], []⟩] }]
  largeElim := true

/-- `inductive Nonempty (α : Sort u) : Prop | intro (val : α)` -/
def nonemptyBlock (l : Nat → Level) : Block where
  univs := 1
  params := [sort (.param 0)]
  level := .zero
  own := [{ name := `Nonempty, indices := [], ctors := [⟨`Nonempty.intro, [⟨var 1, l 0, none⟩], []⟩] }]
  largeElim := false

def propextType : Term := pis [sort .zero, sort .zero, apps (const `Iff []) [var 1, var 0]]
  (Quot.eq (.succ .zero) (sort .zero) (var 2) (var 1))

def choiceType : Term := pis [sort (.param 0), app (const `Nonempty [.param 0]) (var 0)] (var 1)

def soundType (older : Bool) : Term :=
  let u : Level := .param 0
  let mk (a : Term) : Term := apps (const `Quot.mk [u]) [var 4, var 3, a]
  pis [sort u, Quot.rel (var 0), var 1, var 2, apps (var 2) [var 1, var 0]]
    (Quot.eq (if older then u else .max (.succ .zero) u) (apps (const `Quot [u]) [var 4, var 3]) (mk (var 2)) (mk (var 1)))

/-- Propositional extensionality, choice or quotient soundness, over the standard `Eq`, `Iff`, `Nonempty`, `Quot`. -/
def StdAxiom (E : Env) (n : Nat) (A : Term) : Prop :=
  n = 0 ∧ A = propextType ∧ .induct eqBlock ∈ E ∧ Declares E iffBlock ∨
  n = 1 ∧ A = choiceType ∧ Declares E nonemptyBlock ∨
  n = 1 ∧ ∃ o, A = soundType o ∧ .induct eqBlock ∈ E ∧ .quot o ∈ E

/-- The environment has no axioms but the three. -/
def StdAxioms : Env → Prop
  | [] => True
  | .axiom _ n A :: E => StdAxiom E n A ∧ StdAxioms E
  | _ :: E => StdAxioms E

end OwnTheory
