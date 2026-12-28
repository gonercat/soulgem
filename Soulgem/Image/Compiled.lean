import Soulgem.Image.Final
import Soulgem.Image.Codes

/-! The compiler's result as constants. -/

namespace Soulgem.C.Fin
open Lean Elab Command Meta
open X86 X86.Ops
open R (Fn Col)

def short (s : String) : String := (s.splitOn ".").getLast!
def fname : R.Fn → String | .own n => s!"own{n}" | f => short (reprStr f)
def LEAF : Nat := 16

partial def codesOf (n lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then mkApp2 (mkConst ``Codes.one) (mkRawNatLit (n + LEAF * lo)) (mkConst (`Soulgem.C.Fin ++ .mkSimple s!"c{lo}"))
  else let m := (lo + hi) / 2; mkApp3 (mkConst ``Codes.two) (mkRawNatLit (n + LEAF * m)) (codesOf n lo m) (codesOf n m hi)

elab "compile_all" : command => do
  let t0 ← IO.monoMsNow
  match build (ownTexts.getState (← getEnv)) with
  | .error e => throwError String.ofList (e.toList.take 3000)
  | .ok (c, tbl, hints) => liftCoreM do
    modifyEnv (built.addEntry · (c, tbl, hints))
    let add (n : String) (t v : Expr) : CoreM Unit := addDecl <| .defnDecl
      { name := `Soulgem.C.Fin ++ .mkSimple n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
    let k := (c.size + LEAF - 1) / LEAF
    for i in [0:k] do add s!"c{i}" (toTypeExpr (List I)) (toExpr (c.extract (LEAF * i) (LEAF * (i + 1))).toList)
    add "code" (mkConst ``Codes) (codesOf BASE 0 k)
    let tbl := tbl.toArray.qsort fun x y => x.1.no < y.1.no
    add "tbl" (toTypeExpr (List (R.Fn × FnI))) (toExpr tbl.toList)
    let α := toTypeExpr (R.Fn × FnI)
    add "tree" (mkApp (mkConst ``Tab) α) (Tab.expr α (tbl.map fun x => (x.1.no, toExpr x)))
    for (f, h) in hints do add s!"h_{fname f}" (mkConst ``H) (toExpr h)
    logInfo m!"{BASE} + {c.size} items, {tbl.size} procedures, {(← IO.monoMsNow) - t0} ms"

set_option maxRecDepth 100000 in
compile_all

noncomputable def fn (f : R.Fn) : Option FnI := let x := tree.get f.no; (Nat.beq x.1.no f.no).rec (motive := fun _ => Option FnI) none (some x.2)
noncomputable def D : Prg := { L := lay, code := code.get, fn, stop := STOP, back := BASE + 1, quit := QUIT, P := P }

end Soulgem.C.Fin
