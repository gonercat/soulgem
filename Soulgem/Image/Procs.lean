import Soulgem.Image.Compiled
import Soulgem.Compiler.Split

namespace Soulgem.C.Fin
open R Lean Elab Command

/-- `check_procs f g` checks `f` and `g`, `check_procs but f g` the other procedures of the proved part, `check_procs own` the loader and the search. -/
elab "check_procs " all:("but ")? fs:ident* : command => do
  let names := fs.toList.map (·.getId.toString)
  let want : R.Fn → Bool
    | .own _ => names.contains "own" && all.isNone
    | f => names.contains (fname f) != all.isSome
  let env ← getEnv
  let some (c, tbl, hints) := built.getState env | throwError "nothing compiled"
  let D : Prg := { L := lay, code := fun i => if BASE ≤ i then c[i - BASE]? else none, fn := fun f => (tbl.find? (·.1 = f)).map (·.2), stop := STOP, back := BASE + 1, quit := QUIT, P := withOwn (ownTexts.getState env) }
  let mut kernel := 0
  for ((f, F), (_, h)) in tbl.zip hints do
    unless want f do continue
    let n ← liftTermElabM <| Split.run D (mkConst ``Soulgem.C.Fin.D) f F 100000 h (`Soulgem.C.Fin ++ .mkSimple (fname f)) 400
    kernel := kernel + n.2
    if n.2 > 10000 then logInfo m!"{fname f}: {n.2} ms"
  logInfo m!"kernel {kernel} ms"

end Soulgem.C.Fin
