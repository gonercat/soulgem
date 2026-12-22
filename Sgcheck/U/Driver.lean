module

public import Sgcheck.U.ArenaRun
public import Sgcheck.U.Link
public import Policy.Run
public import LeanExport.Parse
import all Init.Data.Array.Basic
import all Init.Data.Array.QSort.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Format.Basic
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Iterate
import all Init.Data.String.Legacy
import all Init.Data.String.Modify
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.ToString.Basic
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.System.IO
import all Init.System.IOError
import all Init.System.ST
import all Init.Util
import all Init.WFExtrinsicFix
import all Init.While
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all Lean.Data.Json.Parser
import all Lean.Data.Json.Printer
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Data.NameMap.Basic
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Lean.Util.FoldConsts
import all LeanExport.Parse
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
import all Std.Data.DHashMap.RawDef
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String

@[expose] public section

/-! # Shared checker driver for `sgcheck-u` and `soulgem-claim` -/

namespace Sgcheck.U.Sweep

/-- The pipeline: decode, Policy and Link in `.claim` mode, the sweep. `runExport` below catches what escapes it. -/
def runExportCore (mode : RunMode) (filePath outPath : String) (limit? : Option Nat) (cap : Nat) : IO Outcome := do
  let dec ← match ← decodeFileOutcome filePath with
    | .ok d => pure d
    | .error dr =>
      let outc := Outcome.decline dr
      IO.eprintln outc.summary
      IO.println outc.summary
      return outc
  let (pRc, lRc) ←
    match mode with
    | .arena =>
      IO.println "POLICY off (policy=off)"
      IO.println "LINK off (policy=off)"
      pure ((0 : UInt32), (0 : UInt32))
    | .claim =>
      if dec.profile.statedFlags then
        let E? : Except String LeanExport.ExportedEnv ← try
          pure (.ok (← IO.FS.withFile filePath .read fun h => LeanExport.parseStream (.ofHandle h)))
        catch e =>
          pure (.error (toString e))
        match E? with
        | .error msg =>
          let outc := Outcome.decline (.decodeError s!"policy parseE: {msg}")
          IO.eprintln outc.summary
          IO.println outc.summary
          return outc
        | .ok E =>
          IO.println "POLICY exit 3 (P is stated over v4.36.0 data; this export is read under v4.38.0-rc1)"
          let lRc ← Sgcheck.U.Link.report dec.out (E.constMap.map fun _ c => Sgcheck.Rd.byteLitNorm c)
          IO.println s!"LINK exit {lRc}"
          let outc := Outcome.decline (.policyNotEvaluated 3)
          IO.println outc.summary
          return outc
      else
        let E? : Except String Soulgem.Policy.LeanExport.ExportedEnv ← try
          pure (.ok (← Soulgem.Policy.Run.parseE filePath))
        catch e =>
          pure (.error (toString e))
        match E? with
        | .error msg =>
          let outc := Outcome.decline (.decodeError s!"policy parseE: {msg}")
          IO.eprintln outc.summary
          IO.println outc.summary
          return outc
        | .ok E =>
          let pRc ← Soulgem.Policy.Run.evalOn E.constMap none
          IO.println s!"POLICY exit {pRc}"
          let lRc ← Sgcheck.U.Link.report dec.out (E.constMap.map fun _ c => Sgcheck.U.Link.ofPolicy436 c)
          IO.println s!"LINK exit {lRc}"
          pure (pRc, lRc)
  let decR ← IO.mkRef (some (⟨dec, trivial⟩ : {d : Dec // True}))
  try
    let outc ← IO.FS.withFile outPath .write fun h => (·.1) <$> runSweep decR mode limit? cap pRc lRc h
    IO.println outc.summary
    return outc
  catch e =>
    let outc := Outcome.decline (.ioError s!"output {outPath}: {e}")
    IO.eprintln outc.summary
    IO.println outc.summary
    return outc

def runExport (mode : RunMode) (filePath outPath : String) (limit? : Option Nat) (cap : Nat) : IO Outcome := do
  try
    runExportCore mode filePath outPath limit? cap
  catch e =>
    let outc := Outcome.decline (.ioError s!"uncaught: {e}")
    try IO.eprintln outc.summary catch _ => pure ()
    return outc

end Sgcheck.U.Sweep
