module

public import Soulgem.Rules.ThreeAxioms
public import Soulgem.Rules.Heights

/-! The types of the library that a sentence of the claim can use. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term

def natT : Term := const `Nat []

def natBlock (l : Nat → Level) : Block where
  univs := 0
  params := []
  level := .succ .zero
  own := [{ name := `Nat, indices := [],
            ctors := [⟨`Nat.zero, [], []⟩, ⟨`Nat.succ, [⟨.var 0, l 0, some ([], 0, [])⟩], []⟩] }]
  largeElim := true

def falseBlock : Block where
  univs := 0
  params := []
  level := .zero
  own := [{ name := `False, indices := [], ctors := [] }]
  largeElim := true

end OwnTheory
