module

public import Lean
public import LeanExport.Parse
public import Sgcheck.Decode

@[expose] public section

namespace Sgcheck
open Lean

def dumpPinSrc (src out : System.FilePath) : IO Unit := do
  let E ← IO.FS.withFile src .read fun h => LeanExport.parseStream (.ofHandle h)
  unless E.constOrder.size == E.constMap.size do
    throw (IO.userError s!"dumpPinSrc: {E.constOrder.size} names in order, {E.constMap.size} constants")
  let consts := E.constOrder.map fun n => Rd.byteLitNorm E.constMap[n]!
  let inds := consts.filterMap fun | .inductInfo I => some I | _ => none
  let noLarge := (inds.filter (!·.hasLargeElim)).map (·.name)
  let d : ModuleData := { isModule := false, imports := #[], constNames := E.constOrder,
                          constants := consts, extraConstNames := noLarge, entries := #[] }
  saveModuleData out `PinSrc d
  IO.eprintln s!"dumpPinSrc: {E.constOrder.size} constants, {inds.size} flag records, {noLarge.size} small"

/-- The Meta environment of a pin generator: the toolchain's Init when `PIN_EXPORT_GITHASH` (the export's Lean commit) is
this toolchain's, else `PIN_EXPORT`'s PinSrc; without `PIN_EXPORT`, the toolchain's Init. Refused under
`PIN_MODE=k436`: a 3.1.0 source carries no Meta data, and the toolchain's Init is not 4.36.0's. -/
def pinEnvironment : IO Environment := do
  if (← IO.getEnv "PIN_MODE") == some "k436" then
    throw (IO.userError "pinEnvironment: PIN_MODE=k436 has no Meta environment (4.36.0's Init is an export here)")
  initSearchPath (← findSysroot)
  match ← IO.getEnv "PIN_EXPORT" with
  | some p =>
    if (← IO.getEnv "PIN_EXPORT_GITHASH") == some Lean.githash then
      return ← importModules #[{ module := `Init }] {}
    let f : System.FilePath := p
    unless f.fileName == some "PinSrc.olean" do
      throw (IO.userError s!"PIN_EXPORT {p}: expected a file named PinSrc.olean")
    searchPathRef.modify (f.parent.getD "." :: ·)
    importModules #[{ module := `PinSrc }] {}
  | none => importModules #[{ module := `Init }] {}

end Sgcheck
