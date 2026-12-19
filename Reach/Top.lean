module

public meta import Reach.Window
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude
public import Lean.Declaration
public import Lean4Lean.Theory.VEnv
public import Soulgem.CoreModel
public import Soulgem.SpecK.Defs

@[expose] public section

/-! # The top statement's log: the export without axioms outside the core -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

def keptEntry (e : KDecl) : Bool :=
  match e.decl with
  | .axiomDecl v => (Core.coreEnv.constants v.name).isSome
  | _ => true

def keepCoreAxioms (E : List KDecl) : List KDecl := E.filter keptEntry

theorem keepCoreAxioms_sublist (E : List KDecl) : (keepCoreAxioms E).Sublist E := List.filter_sublist

end Soulgem.SpecK.Transfer
