#!/usr/bin/env python3
"""census.py: the compiled checker's trusted base, computed from its IR.

Walks the compiled program's IR from a root declaration (the executable's `main`) through every call (`fap`, `pap`)
in every reached function body, across all imported modules (Init, Std, Lean, the project), and prints:

  FOUND  <kind> <decl> <detail>   a reached declaration whose compiled code is not its Lean definition:
           extern          compiled as a call to C code (detail: the C symbol); the C body is not walked
           implemented_by  reached as the implementation of another declaration (detail: `impl-of <decl>`):
                           the compiler substituted it for the declaration the proofs read
           partial         a `partial def`: compiled from its unsafe `_unsafe_rec` sibling, so no termination proof
           partial_fixpoint a definition by `partial_fixpoint` (its value goes through `Lean.Order.fix`)
           unsafe          the reached constant is `unsafe`
         `computed_field` overrides and `withPtrEq`-style substitutions are `implemented_by` rows.
  ABSENT <kind>                   a kind searched for in every reached declaration and found in none
  NOTOBS <decl> <why>             reached by a call, but no IR declaration exists for it (not walked)
  DENOM  reached <n> of <m> IR declarations in the environment; <k> distinct C symbols

The walk reads the IR the compiler stored in each module's .olean (`Lean.IR.findEnvDecl`), so it sees what the
code generator emits after LCNF, including substitutions made by `implemented_by`. It does not see inside C code
(the runtime, GMP, the C compiler's own transformations): those are NOTOBS by construction and listed by symbol.

Usage (in a built Lake project, on the host that built it):
  census.py run --module Sgcheck.U.Main [--root main] [--out FILE]
  census.py selftest      plants an extern, an implemented_by, an unsafe and a partial on main's path and an extern
                          and an implemented_by off it; expects the first four FOUND and the last two absent.
Exit 0 on success; 1 on a failed selftest or a Lean error (its output is printed).
"""
import argparse
import os
import subprocess
import sys
import tempfile

sys.stdout.reconfigure(encoding="utf-8", newline="\n")

# The walk itself, in Lean. `partial` is fine here: the census's correctness is shown by the planted selftest, and
# no theorem reads this code.
WALK = r'''
open Lean IR in
partial def censusCallees (b : FnBody) (acc : Array Name) : Array Name :=
  match b with
  | .vdecl _ _ e k =>
    let acc := match e with
      | .fap f _ | .pap f _ => acc.push f
      | _ => acc
    censusCallees k acc
  | .jdecl _ _ v k => censusCallees k (censusCallees v acc)
  | .case _ _ _ alts => alts.foldl (fun a alt => censusCallees alt.body a) acc
  | .ret _ | .jmp .. | .unreachable => acc
  | other => censusCallees other.body acc

open Lean IR in
def censusRun (root : Name) : CoreM Unit := do
  let env ← getEnv
  -- implementation -> the declarations it implements, from every module's `implemented_by` entries and this file's
  let mut implOf : Std.HashMap Name (Array Name) := {}
  for i in [0:env.header.moduleNames.size] do
    for (d, g) in Compiler.implementedByAttr.ext.getModuleEntries env i do
      implOf := implOf.insert g ((implOf.getD g #[]).push d)
  for (d, g) in (Compiler.implementedByAttr.ext.getState env).2 do
    implOf := implOf.insert g ((implOf.getD g #[]).push d)
  -- Two walks from `root`, run together. `ir`: the calls in each reached function's IR (what the code generator
  -- emitted). `ref`: the constants in each reached definition's Lean value, following an `implemented_by` to its
  -- implementation and stopping at externs and theorems; it sees what inlining hides from the IR (an implementation
  -- or a partial body inlined into its caller) and over-approximates the rest (constants used only in types).
  let mut via : Std.HashMap Name String := {}
  let mut todo : Array (Name × String) := #[(root, "ir"), (root, "ref")]
  let mut notobs : Array String := #[]
  let mut csyms : NameSet := {}
  while h : todo.size > 0 do
    let (n, w) := todo[todo.size - 1]
    todo := todo.pop
    match via[n]? with
    | some v => if v == w || v == "both" then continue else via := via.insert n "both"
    | none => via := via.insert n w
    if w == "ir" then
      match findEnvDecl env n with
      | some (.fdecl _ _ _ body _) => todo := todo ++ (censusCallees body #[]).map (·, "ir")
      | some (.extern ..) => pure ()
      | none => notobs := notobs.push s!"NOTOBS\t{n}\tno IR declaration"
    else
      if isExtern env n then continue
      -- a `partial def` is an opaque constant compiled from its `_unsafe_rec` sibling (v4.36, no attribute)
      let rec_ := n.str "_unsafe_rec"
      match Compiler.getImplementedBy? env n with
      | some g => todo := todo.push (g, "ref")
      | none =>
        if env.contains rec_ then todo := todo.push (rec_, "ref")
        else
          match env.find? n with
          | some (.defnInfo v) => todo := todo ++ v.value.getUsedConstants.map (·, "ref")
          | some (.opaqueInfo v) => todo := todo ++ v.value.getUsedConstants.map (·, "ref")
          | _ => pure ()
  let mut kinds : Std.HashMap String Nat := {}
  let mut rows : Array String := #[]
  for (n, w) in via.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    if let some ds := implOf[n]? then
      for d in ds do
        let k := if (n.toString.splitOn "_unsafe_rec").length > 1 then "partial" else "implemented_by"
        rows := rows.push s!"FOUND\t{k}\t{n}\timpl-of {d}\t{w}"
        kinds := kinds.insert k 1
    -- every compiled recursive definition has an `_unsafe_rec` sibling in v4.36 (`List.map`); a `partial def` is the
    -- one whose constant is opaque, so no equation ties the compiled body to its logical value
    if env.contains (n.str "_unsafe_rec") && (env.find? n matches some (.opaqueInfo _)) then
      rows := rows.push s!"FOUND\tpartial\t{n}\tcompiled from {n.str "_unsafe_rec"}\t{w}"
      kinds := kinds.insert "partial" 1
    if let some (.defnInfo v) := env.find? n then
      if v.value.getUsedConstants.contains ``Lean.Order.fix then
        rows := rows.push s!"FOUND\tpartial_fixpoint\t{n}\t-\t{w}"
        kinds := kinds.insert "partial_fixpoint" 1
    if let some ci := env.find? n then
      if ci.isUnsafe then
        rows := rows.push s!"FOUND\tunsafe\t{n}\t-\t{w}"
        kinds := kinds.insert "unsafe" 1
    if let some data := getExternAttrData? env n then
      let syms := data.entries.filterMap fun
        | .standard _ s | .inline _ s => some s
        | .adhoc _ => some s!"(adhoc: the C name is derived from {n})"
        | .opaque .. => some "(opaque extern entry)"
      let syms := if syms.isEmpty then [s!"(no C symbol: {data.entries.length} entries)"] else syms
      for s in syms do
        csyms := csyms.insert (.mkSimple s)
        rows := rows.push s!"FOUND\textern\t{n}\t{s}\t{w}"
      kinds := kinds.insert "extern" 1
  for l in rows do IO.println l
  for k in ["extern", "implemented_by", "partial", "partial_fixpoint", "unsafe"] do
    unless kinds.contains k do IO.println s!"ABSENT\t{k}"
  for l in notobs do IO.println l
  let total := (getDecls env).length +
    (List.range env.header.moduleNames.size).foldl (fun a i => a + (declMapExt.getModuleEntries env i).size) 0
  let nir := via.fold (fun a _ w => if w != "ref" then a + 1 else a) 0
  let nref := via.fold (fun a _ w => if w != "ir" then a + 1 else a) 0
  IO.println s!"DENOM\tir walk reached {nir} of {total} IR declarations; ref walk reached {nref} constants; {csyms.size} distinct C symbols"
'''

PLANT = r'''
@[extern "census_plant_on"] opaque plantOn : Nat → Nat
@[extern "census_plant_off"] opaque plantOff : Nat → Nat
def implOn (n : Nat) : Nat := n + 1
def implOff (n : Nat) : Nat := n + 2
@[implemented_by implOn] def specOn (n : Nat) : Nat := n
@[implemented_by implOff] def specOff (n : Nat) : Nat := n
unsafe def unsOn (n : Nat) : Nat := n
@[implemented_by unsOn] def safeOn (n : Nat) : Nat := n
partial def loopOn (n : Nat) : Nat := if n = 0 then 0 else loopOn (n - 1)
def offPath (n : Nat) : Nat := plantOff (specOff n)
def main : IO Unit := IO.println (plantOn (specOn (safeOn (loopOn 3))))
'''


def lean_file(imports: list[str], body: str, root: str) -> str:
    head = "import Lean\n" + "".join(f"import {m}\n" for m in imports)
    return head + body + WALK + f"\n#eval censusRun `{root}\n"


def run_lean(text: str) -> str:
    """Run `lake env lean` on `text` from the current directory (a built Lake project); fail loudly."""
    fd, path = tempfile.mkstemp(suffix=".lean", prefix=".census-", dir=".")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        p = subprocess.run(["lake", "env", "lean", path], capture_output=True, check=False)
    finally:
        os.unlink(path)
    out = p.stdout.decode("utf-8", "replace").replace("\r", "")
    err = p.stderr.decode("utf-8", "replace").replace("\r", "")
    if p.returncode != 0 or not any(l.startswith("DENOM") for l in out.splitlines()):
        sys.stderr.write(f"census: lean failed (rc {p.returncode}); output:\n{out}\n{err}\n")
        sys.exit(1)
    return out


def selftest() -> int:
    out = run_lean(lean_file([], PLANT, "main"))
    rows = [l.split("\t") for l in out.splitlines() if l.startswith(("FOUND", "ABSENT", "NOTOBS", "DENOM"))]
    found = {(r[1], r[2]) for r in rows if r[0] == "FOUND"}
    text = "\n".join("\t".join(r) for r in rows)
    expect_on = [("extern", "plantOn"), ("implemented_by", "implOn"), ("unsafe", "unsOn"),
                 ("implemented_by", "unsOn")]
    fails = [f"missing FOUND {k} {d}" for k, d in expect_on if (k, d) not in found]
    if ("partial", "loopOn") not in found:
        fails.append("missing FOUND partial loopOn")
    if any(k == "partial" and d in ("List.map", "Nat.toDigitsCore") for k, d in found):
        fails.append("a structurally recursive definition reported partial")
    for d in ("plantOff", "implOff", "specOff", "offPath"):
        if any(r[0] == "FOUND" and r[2] == d for r in rows):
            fails.append(f"off-path {d} reported FOUND")
    if any(r[0] == "FOUND" and r[1] == "extern" and r[3] == "census_plant_off" for r in rows):
        fails.append("off-path C symbol census_plant_off reported")
    print(text)
    if fails:
        print("SELFTEST FAIL: " + "; ".join(fails))
        return 1
    print(f"SELFTEST PASS: {len(expect_on) + 1} planted on-path items found, 4 off-path items absent")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="census of a built module's program from its root declaration")
    r.add_argument("--module", required=True, help="the executable's root module, e.g. Sgcheck.U.Main")
    r.add_argument("--root", default="main", help="the root declaration (default main)")
    r.add_argument("--out", help="also write the report here")
    sub.add_parser("selftest", help="planted items on and off the path")
    a = ap.parse_args()
    if a.cmd == "selftest":
        return selftest()
    out = run_lean(lean_file([a.module], "", a.root))
    rows = [l for l in out.splitlines() if l.startswith(("FOUND", "ABSENT", "NOTOBS", "DENOM"))]
    report = "\n".join(rows) + "\n"
    sys.stdout.write(report)
    if a.out:
        with open(a.out, "w", encoding="utf-8", newline="\n") as f:
            f.write(report)
    return 0


if __name__ == "__main__":
    sys.exit(main())
