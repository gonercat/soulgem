import Sgcheck.U.SweepRun
import Sgcheck.U.Link
import Policy.Run

/-! The checker's executable: the untyped-conversion sweep, and in the same run P over the export and the
link between R's parse and the decoder's log, so the binary a claim cites carries no other route's code. The
other modes stay in `sgcheck`. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | "usweep" :: f :: o :: rest => do
    let arg (key : String) : Option String :=
      (rest.find? (·.startsWith (key ++ "="))).map fun a => (a.drop (key.length + 1)).toString
    let nat (key : String) (d : Nat) := ((arg key).bind String.toNat?).getD d
    -- Every argument is read or refused: a misspelt flag gave exit 0 with a check silently skipped, and a malformed
    -- number fell back to the default.
    let keys := ["limit", "cap", "phased", "policy", "plant"]
    if let some a := rest.find? (fun a => !keys.any (fun k => a.startsWith (k ++ "="))) then
      IO.eprintln s!"usweep: unknown argument {a}; this mode reads {keys.map (· ++ "=")}"; return 2
    -- `arg` reads a key's first occurrence, so a repeated key would drop the rest (`limit=300 limit=5O`).
    if let some k := keys.find? (fun k => (rest.filter (·.startsWith (k ++ "="))).length > 1) then
      IO.eprintln s!"usweep: {k}= given more than once"; return 2
    if let some k := ["limit", "cap"].find? (fun k => (arg k).any (·.toNat?.isNone)) then
      IO.eprintln s!"usweep: {k}= is not a number"; return 2
    if (arg "policy").any (· != "off") || (arg "plant").any (· != "link") then
      IO.eprintln "usweep: policy= takes only off, plant= only link"; return 2
    -- the sequential fold of `entryRow` (SweepRows.lean), the run `usweep_sound` is about. The phased driver (parallel
    -- second phase, unproved) is not part of the claim.
    if arg "phased" |>.isSome then
      IO.eprintln "usweep: phased= is not available in this build (see the comment above)"; return 2
    -- The policy and the two-parser link in this run: P over this export (P reads the export and the
    -- pinned literal only) and the link between R's parse and the decoder's log (Sgcheck/U/Link.lean), both unless
    -- `policy=off`, which prints that they did not run. Each prints its exit line; the run exits 0 only when the sweep
    -- ran to its end (with `limit=N`, its first N entries) and P and the link hold. Exit 0 carries no admission verdict:
    -- The verdict is the rows, and a reader takes the policy's and the link's evidence from the lines (exactly one
    -- `POLICY ` line and one `LINK exit` line, reading `exit 0`; no `POLICY off`).
    let off := arg "policy" == some "off"
    if off then
      IO.println "POLICY off (policy=off)"
      IO.println "LINK off (policy=off)"
    -- The decoder runs first: its objects live through the sweep, and allocated while R's map was alive they shared
    -- its heap pages, so the map's memory stayed with the process after the link.
    -- R's map is dropped after the link, before the sweep.
    let dec ← Sgcheck.decodeFile f
    let E? ← if off then pure none else Soulgem.Policy.Run.parseE f
    let pRc ← match E? with
      | some E => Soulgem.Policy.Run.evalOn E.constMap none
      | none => pure (if off then 0 else 3)
    unless off do IO.println s!"POLICY exit {pRc}"
    let lRc ← match E? with
      | some E => Sgcheck.U.Link.report dec.out E.constMap (arg "plant" == some "link")
      | none => pure (if off then 0 else 3)
    unless off do IO.println s!"LINK exit {lRc}"
    -- by reference, so the sweep owns the Dec (SweepRun.lean, `run`)
    let decR ← IO.mkRef dec
    let rc ← IO.FS.withFile o .write fun h => Sgcheck.U.Sweep.run decR (nat "limit" 1000000000) (nat "cap" 10000000) h
    return (if rc != 0 then rc else if pRc != 0 then 10 + pRc else if lRc != 0 then 20 + lRc else 0)
  | _ => IO.eprintln "usage: sgcheck-u usweep FILE OUT [limit=N] [cap=N] [policy=off] [plant=link]"; return 2
