import Soulgem.Compiler.Lower
import Soulgem.Compiler.Lit
import Soulgem.Checker.Evaluate.Names
import Soulgem.Search.Cells
import Soulgem.Search.Tables
import Soulgem.Search.Lines
import Soulgem.Search.Runs
import Soulgem.Search.Lists
import Soulgem.Search.View
import Soulgem.Search.Steps
import Soulgem.Search.Again
import Soulgem.Search.Blocks
import Soulgem.Search.Rows

/-! The texts of the loader and of the search, read from `Soulgem/Search`. The proofs hold for any texts that pass `Stmt.acts`. -/

namespace Soulgem.R.Own

open Lean Elab Command
open Front Lower

def last (s : String) : String := (s.splitOn ".").getLast!
def columns : List (String × Col) := (ctors% Col).map fun c => (last (toString (repr c)), c)
/-- `W_f` calls the checked procedure `f`. -/
def checked : List (String × Fn) := allFn.map fun f => ("W_" ++ last (toString (repr f)), f)

/-- A unit's procedures, the first one numbered `n`: it fills the cells that are not zero at the start, once, and calls `root`. -/
def unit (texts : List String) (root : String) (r : Room) (n : Nat) : Except String (List (String × Stmt) × Room) := do
  let (l, data, free) ← Lower.lower (← parse texts) columns (fun s => checked.lookup s) r (n + 1)
  let some main := l.find? (·.name = root) | throw s!"no {root}"
  let filled := Exp.lit free.z4
  let fill := data.foldr (fun (c, i, v) s => Stmt.seq (.store c (.lit i) (.lit v)) s) (.store .z4 filled (.lit 1))
  let boot := Stmt.seq (.ite (.eq (.load .z4 filled) (.lit 0)) fill .skip) (.call 0 (.own main.id) ((List.range main.params).map .var))
  return ((root, boot) :: l.map fun o => (o.name, o.body), { free with z4 := free.z4 + 16 })

open Search in
def units : Except String (List (String × Stmt) × List (String × Stmt)) := do
  let (a, r) ← unit [cells, tables, lines, runs, lists] "loader" ⟨2 ^ 28, 16, 16⟩ 0
  let (b, _) ← unit [cells, view, steps, again, blocks, rows] "search" r a.length
  return (a, b)

elab "own_texts" : command => liftCoreM do
  let (a, b) ← ofExcept units
  let add (n : String) (t v : Expr) : CoreM Unit := addDecl <| .defnDecl
    { name := `Soulgem.R ++ .mkSimple n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
  for ((_, s), i) in (a ++ b).zipIdx do
    modifyEnv (C.ownTexts.addEntry · s)
    add s!"text{i}" (mkConst ``Stmt) (toExpr s)
  add "texts" (mkApp (mkConst ``Tab) (mkConst ``Stmt)) (Tab.expr (mkConst ``Stmt) ((Array.range (a.length + b.length)).map fun i => (i, mkConst (`Soulgem.R ++ .mkSimple s!"text{i}"))))
  addAndCompile <| .defnDecl { name := `Soulgem.R.nloader, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit a.length, hints := .abbrev, safety := .safe }
  add "nown" (mkConst ``Nat) (mkRawNatLit (a.length + b.length))
  add "ownNames" (toTypeExpr (List String)) (toExpr ((a ++ b).map (·.1)))
  logInfo m!"{a.length} + {b.length} procedures"

own_texts

end Soulgem.R.Own

namespace Soulgem.R

def LOADER : Fn := .own 0
def SEARCH : Fn := .own nloader

/-- The compiler takes the texts from `C.ownTexts`. -/
def unread (_ : Nat) : Stmt := .refuse
@[implemented_by unread] noncomputable def ownText (n : Nat) : Stmt := texts.get n

end Soulgem.R
