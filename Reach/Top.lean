import Reach.Window

/-! # The top statement's log: the export without axioms outside the core

Spec_K admits an axiom only as a core constant : `sorryAx` would make the environment
inconsistent. The whole-log theorem is therefore stated over `keepCoreAxioms E_full`, the export's log with every
axiom entry whose name is not a core constant removed, order kept. One definition serves the statement and the store
generator, so the generator's filter and the theorem's cannot drift.

Why nothing more needs filtering: every `AdmitsK` step translates the declaration's type and, for a definition,
theorem or opaque, its value (`DefImage` carries `TrK` of both), and `TrK.const` reads the constant from the
environment. A removed axiom is in neither the core base nor the filtered log, so `AcceptsK (keepCoreAxioms E_full)`
already says that no kept entry reads it, so every kept declaration's closure uses only the core's axioms. -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-- An entry the statement keeps: anything but an axiom whose name is not a core constant. -/
def keptEntry (e : KDecl) : Bool :=
  match e.decl with
  | .axiomDecl v => (Core.coreEnv.constants v.name).isSome
  | _ => true

def keepCoreAxioms (E : List KDecl) : List KDecl := E.filter keptEntry

theorem keepCoreAxioms_sublist (E : List KDecl) : (keepCoreAxioms E).Sublist E := List.filter_sublist

end Soulgem.SpecK.Transfer
