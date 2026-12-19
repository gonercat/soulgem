import Sgcheck.U.Driver

/-! # `soulgem-claim`: claim binary with no argument overrides -/

open Sgcheck.U.Sweep

def main (args : List String) : IO UInt32 := do
  match args with
  | [f, o] | ["claim", f, o] | ["usweep", f, o] =>
    let outc ← runExport .claim f o none defaultCap
    return outc.code
  | _ =>
    let outc := Outcome.decline (.invalidCli
      s!"soulgem-claim accepts no override flags; usage: soulgem-claim [claim|usweep] FILE OUT (got {args})")
    IO.eprintln outc.summary
    IO.println outc.summary
    return outc.code
