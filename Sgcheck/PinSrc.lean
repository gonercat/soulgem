module

public import Sgcheck.PinDump
public import Soulgem.SpecK.Defs
public import Soulgem.Model.CoreBase438

@[expose] public section

namespace Sgcheck
open Lean Soulgem.SpecK

abbrev PinEnv := Std.HashMap Name ConstantInfo

def PinEnv.find? (e : PinEnv) (n : Name) : Option ConstantInfo := e[n]?

def PinEnv.contains (e : PinEnv) (n : Name) : Bool := Std.HashMap.contains e n

structure PinSrc where
  env : PinEnv
  order : Array Name := #[]
  mode : KMode
  core : Lean4Lean.VEnv
  label : String

/-- `PIN_EXPORT` set: a `dumpPinSrc` file, read under k438 with `Sgcheck.Dec.kmode`'s rule, or under k436 when
`PIN_MODE` is `k436` (a 3.1.0 export: its flags are placeholders k436 does not read); else the toolchain's Init. -/
def loadPinSrc : IO PinSrc := do
  match ← IO.getEnv "PIN_EXPORT" with
  | some path =>
    let (d, _) ← readModuleData path
    let m := d.constants.foldl (init := ({} : PinEnv)) fun m c => m.insert c.name c
    let small := d.extraConstNames.foldl (init := ({} : NameSet)) NameSet.insert
    let label := (← IO.getEnv "PIN_LABEL").getD path
    if (← IO.getEnv "PIN_MODE") == some "k436" then
      IO.eprintln s!"PinSrc: {m.size} constants from {label}, k436"
      return { env := m, mode := KMode.k436, core := Soulgem.Core.coreEnv, label }
    IO.eprintln s!"PinSrc: {m.size} constants, {small.size} small types from {label}"
    return { env := m, order := d.constNames, mode := ⟨.k438, fun n => !small.contains n⟩,
             core := Soulgem.Core.coreEnvK .k438, label }
  | none =>
    if (← IO.getEnv "PIN_MODE") == some "k436" then
      throw (IO.userError "loadPinSrc: PIN_MODE=k436 needs PIN_EXPORT (4.36.0's Init is not this toolchain's)")
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := `Init }] {}
    let m := env.constants.fold (init := ({} : PinEnv)) fun m n c => m.insert n c
    IO.eprintln s!"PinSrc: {m.size} constants from the toolchain's Init"
    return { env := m, mode := KMode.k436, core := Soulgem.Core.coreEnv, label := "the toolchain's Init" }

end Sgcheck
