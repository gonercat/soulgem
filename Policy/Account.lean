import Lean
import LeanExport.Parse

/-!
# `account`: observing that every safe name of E is held by R's final environment

Runs R's replay exactly as `checkExport` does (src/LeanChecker.lean:64-89 at 4.36: the three quotient targets erased
from the map, `Kernel.Environment.replay`, then the quotient post-check), and lists every safe, non-partial name of E's
parse that R's final kernel environment lacks or holds with a different record (`ConstantInfo`'s `==`, the equality
Replay compares constructors and recursors with), per declaration kind.

For honest exports only (inputs meant to be accepted). This instrument sends E to the kernel; it is
never run on a mutant or a plant. Mutants go to `mutants`, which runs no kernel.

`account E.ndjson` prints `ACCOUNT R accepts; ...` with per-kind counts, or `ACCOUNT R REJECTS: ...`.
-/

open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "defn" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def main (args : List String) : IO UInt32 := do
  let [f] := args | IO.eprintln "usage: account E.ndjson"; return 2
  let E ← IO.FS.withFile f .read fun h => LeanExport.parseStream (.ofHandle h)
  let env ← mkEmptyEnvironment
  let quotTargets := [`Quot.mk, `Quot.lift, `Quot.ind]
  let m := quotTargets.foldl (init := E.constMap) (·.erase ·)
  let kenv ← try env.toKernelEnv.replay m catch e => do
    IO.println s!"ACCOUNT R REJECTS: {e}"; return 1
  for q in `Quot :: quotTargets do
    if let some info := E.constMap[q]? then
      if kenv.find? q != some info then
        IO.println s!"ACCOUNT R REJECTS: quotient post-check on {q}"; return 1
  let mut perKind : Std.HashMap String (Nat × Nat × Nat) := {}
  let mut missing : Array Name := #[]
  let mut differ : Array Name := #[]
  for (nm, ci) in E.constMap.toList do
    if ci.isUnsafe || ci.isPartial then continue
    let k := kindOf ci
    let (s, a, d) := perKind.getD k (0, 0, 0)
    match kenv.find? nm with
    | none =>
      missing := missing.push nm
      perKind := perKind.insert k (s + 1, a + 1, d)
    | some ci' =>
      if ci == ci' then
        perKind := perKind.insert k (s + 1, a, d)
      else
        differ := differ.push nm
        perKind := perKind.insert k (s + 1, a, d + 1)
  let kinds := perKind.toList.toArray.qsort (fun a b => a.1 < b.1)
  for (k, (s, a, d)) in kinds do
    IO.println s!"ACCOUNT kind {k}: safe non-partial {s}, absent {a}, differing {d}"
  let safe := kinds.foldl (fun t (_, (s, _, _)) => t + s) 0
  IO.println s!"ACCOUNT R accepts; safe non-partial {safe}; absent from R's env {missing.size} {missing.toList.take 10}; record differing from R's {differ.size} {differ.toList.take 10}"
  return 0
