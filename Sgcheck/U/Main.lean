import Sgcheck.U.Driver

/-! # `sgcheck-u`: untyped checker CLI with typed `Outcome` exit codes -/

open Sgcheck.U.Sweep

def main (args : List String) : IO UInt32 := do
  match args with
  | ["claim", f, o] =>
    let outc ← runExport .claim f o none defaultCap
    return outc.code
  | "claim" :: _ =>
    let outc := Outcome.decline (.invalidCli
      "claim: no flags or overrides are permitted; usage: sgcheck-u claim FILE OUT")
    IO.eprintln outc.summary
    IO.println outc.summary
    return outc.code
  | "usweep" :: f :: o :: rest => do
    let arg (key : String) : Option String :=
      (rest.find? (·.startsWith (key ++ "="))).map fun a => (a.drop (key.length + 1)).toString
    let refuse (msg : String) : IO UInt32 := do
      let outc := Outcome.decline (.invalidCli msg)
      IO.eprintln outc.summary
      IO.println outc.summary
      return outc.code
    let keys := ["limit", "cap", "policy"]
    if let some a := rest.find? (fun a => !keys.any (fun k => a.startsWith (k ++ "="))) then
      return ← refuse s!"usweep: unknown or forbidden argument {a}; allowed: {keys.map (· ++ "=")}"
    if let some k := keys.find? (fun k => (rest.filter (·.startsWith (k ++ "="))).length > 1) then
      return ← refuse s!"usweep: {k}= given more than once"
    if let some k := ["limit", "cap"].find? (fun k => (arg k).any (·.toNat?.isNone)) then
      return ← refuse s!"usweep: {k}= is not a number"
    if (arg "policy").any (· != "off") then
      return ← refuse "usweep: policy= takes only off"
    let mode := if arg "policy" == some "off" then RunMode.arena else RunMode.claim
    let limit? := (arg "limit").bind String.toNat?
    let cap := ((arg "cap").bind String.toNat?).getD defaultCap
    let outc ← runExport mode f o limit? cap
    return outc.code
  | _ =>
    let outc := Outcome.decline (.invalidCli
      "usage: sgcheck-u claim FILE OUT | sgcheck-u usweep FILE OUT [cap=N] [limit=N] [policy=off]")
    IO.eprintln outc.summary
    IO.println outc.summary
    return outc.code
