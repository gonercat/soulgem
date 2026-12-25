import Soulgem.Image.Compiled
import Soulgem.Compiler.Split

namespace Soulgem.C.Fin
open R Lean Elab Command

/-- `check_procs f g` checks `f` and `g`, `check_procs but f g` all other procedures. -/
elab "check_procs " all:("but ")? fs:ident* : command => do
  let want (f : R.Fn) : Bool := fs.any (·.getId.toString = fname f) != all.isSome
  match build with
  | .error e => throwError String.ofList (e.toList.take 3000)
  | .ok (c, tbl, hints) =>
    let D : Prg := { L := lay, code := fun i => if BASE ≤ i then c[i - BASE]? else none, fn := fun f => (tbl.find? (·.1 = f)).map (·.2), stop := STOP, back := BASE + 1, quit := QUIT, P := P }
    let mut kernel := 0
    for ((f, F), (_, h)) in tbl.zip hints do
      unless want f do continue
      let n ← liftTermElabM <| Split.run D (mkConst ``Soulgem.C.Fin.D) f F 100000 h (`Soulgem.C.Fin ++ .mkSimple (fname f)) 400
      kernel := kernel + n.2
      if n.2 > 10000 then logInfo m!"{fname f}: {n.2} ms"
    logInfo m!"kernel {kernel} ms"

end Soulgem.C.Fin
