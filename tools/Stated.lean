import Lean

/-! Prints each constant of the compiled module STATEMENT that is not defined and proved there: an axiom, a use of an axiom beside the standard
three, an opaque or unsafe constant. Lean marks all that a notation or a macro declares as `meta`; those but `proof_omitted` are printed too. -/

open Lean

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `STATEMENT }] {}
  let some i := env.getModuleIdx? `STATEMENT | throw (.userError "STATEMENT is not there")
  let foreign (c : Name) := !standard.contains c && (env.find? c).any (·.isAxiom)
  for c in env.header.moduleData[i]!.constNames do
    let some info := env.find? c | throw (.userError s!"{c} is not there")
    let hidden := info matches .opaqueInfo _ || info.isUnsafe && !c.isInternal
    let writes := isMarkedMeta env c && !c.toString.contains "termProof_omitted"
    if hidden || writes || foreign c || info.getUsedConstantsAsSet.any foreign then IO.println c
