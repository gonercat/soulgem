import Soulgem.Image.Final
import Soulgem.Image.Codes

/-! The compiler's result as constants. -/

namespace Soulgem.C.Fin
open Lean Elab Command Meta
open X86 X86.Ops
open R (Fn Col)

def short (s : String) : String := (s.splitOn ".").getLast!
def fname (f : R.Fn) : String := short (reprStr f)
def LEAF : Nat := 16

partial def codesOf (n lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then mkApp2 (mkConst ``Codes.one) (mkRawNatLit (n + LEAF * lo)) (mkConst (`Soulgem.C.Fin ++ .mkSimple s!"c{lo}"))
  else let m := (lo + hi) / 2; mkApp3 (mkConst ``Codes.two) (mkRawNatLit (n + LEAF * m)) (codesOf n lo m) (codesOf n m hi)

elab "compile_all" : command => do
  let t0 ← IO.monoMsNow
  match build with
  | .error e => throwError String.ofList (e.toList.take 3000)
  | .ok (c, tbl, hints) => liftCoreM do
    let add (n : String) (t v : Expr) : CoreM Unit := addDecl <| .defnDecl
      { name := `Soulgem.C.Fin ++ .mkSimple n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
    let k := (c.size + LEAF - 1) / LEAF
    for i in [0:k] do add s!"c{i}" (toTypeExpr (List I)) (toExpr (c.extract (LEAF * i) (LEAF * (i + 1))).toList)
    add "code" (mkConst ``Codes) (codesOf BASE 0 k)
    add "tbl" (toTypeExpr (List (R.Fn × FnI))) (toExpr tbl)
    for (f, h) in hints do add s!"h_{fname f}" (mkConst ``H) (toExpr h)
    logInfo m!"{BASE} + {c.size} items, {tbl.length} procedures, {(← IO.monoMsNow) - t0} ms"

compile_all

noncomputable def fn (f : R.Fn) : Option FnI := (tbl.find? (·.1 = f)).map (·.2)
noncomputable def D : Prg := { L := lay, code := code.get, fn, stop := STOP, back := BASE + 1, quit := QUIT, P := P }

end Soulgem.C.Fin
