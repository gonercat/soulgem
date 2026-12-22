module

public import Sgcheck.U.ArenaRun
public import Sgcheck.U.ArenaStrict
public import Sgcheck.U.ArenaAx
public import Sgcheck.U.ArenaLit
public import Sgcheck.U.ArenaShape
public import Sgcheck.U.ArenaDense
public import Sgcheck.U.ArenaRead

@[expose] public section

/-! # `sgarena`: the `usweep ... policy=off` branch of `sgcheck-u` (Main, runExport). -/

namespace Sgcheck.U.Sweep

def strictShown : Nat := 5

/-- `Rd.record`'s and `Rd.at!`'s index errors. -/
def indexError (m : String) : Bool :=
  (lineError? m).any fun (_, b) => ["name ", "level ", "expr "].any (b.startsWith ·) &&
    (b.endsWith " out of order" || b.endsWith " not yet defined")

def runDecoded (filePath : String) (dec0 : {d : Dec // DecodedOK d}) (outPath : String) (limit? : Option Nat)
    (cap capPar : Nat) : IO (Option ArenaOut) := do
  let dec := dec0.1
  IO.println s!"PROFILE {if dec.profile.statedFlags then "k438" else "k436"} flags {dec.iflags.size}"
  if let some (n, names) := dupLevels? dec then
    let outc := ArenaOut.reject (.kernelSim n names .dupLevels dec.profile)
    IO.println outc.1.summary
    return some outc
  if let some (n, names) := typeNotType? dec then
    let outc := ArenaOut.reject (.kernelSim n names .typeNotType dec.profile)
    IO.println outc.1.summary
    return some outc
  if let some (n, names, c) := blockClause? dec then
    let outc := ArenaOut.reject (.kernelSim n names c dec.profile)
    IO.println outc.1.summary
    return some outc
  let (indSites, flag) ← recordSites filePath dec
  if let some (n, names, c) := flag then
    let outc := ArenaOut.reject (.kernelSim n names c dec.profile)
    IO.println outc.1.summary
    return some outc
  if let some (n, names) := projNoFlag? dec then
    let outc := ArenaOut.reject (.kernelSim n names .projFlag dec.profile)
    IO.println outc.1.summary
    return some outc
  let sites := kernelSites dec ++ indSites
  let strict := sites[0]?.map fun (k, w) => s!"{k} {w}"
  IO.println s!"STRICT {strict.getD "none"}"
  let groups := sites.foldl (init := (#[] : Array (String × Nat × Array String))) fun g (k, w) =>
    match g.findIdx? (·.1 == k) with
    | some i => g.modify i fun (k, c, ws) => (k, c + 1, if ws.size < strictShown then ws.push w else ws)
    | none => g.push (k, 1, #[w])
  for (k, c, ws) in groups do IO.println s!"STRICTSITES {c} {k}: {ws}"
  IO.println "POLICY off (policy=off)"
  IO.println "LINK off (policy=off)"
  let ⟨dec, hb⟩ ← match h : realizeByteLits dec with
    | .ok d => pure (⟨d, h⟩ : {d // realizeByteLits dec0.1 = .ok d})
    | .error e =>
      let outc := ArenaOut.decline (.decodeError e)
      IO.eprintln outc.1.summary
      IO.println outc.1.summary
      return some outc
  let cand := axCandidates dec
  let decIn := dec
  let dec := realizeAxioms dec
  let realized := realizedNames dec cand
  let assumed := assumedNames dec cand
  IO.println s!"AXIOMS realized {realized.filter (!assumed.contains ·)}"
  IO.println s!"AXIOMS assumed {assumed.length} {assumed}"
  let unsafeAxs := unsafeAxioms decIn
  IO.println s!"AXIOMS unsafe {unsafeAxs.length} {unsafeAxs}"
  let lastRealized : Option (Nat × Lean.Name) := if realized.isEmpty then none else
    ((runLog dec).foldl (init := (0, none)) fun (i, acc) (k, _) => (i + 1, match k.decl with
      | .opaqueDecl v => if realized.contains v.name then some (i, v.name) else acc
      | _ => acc)).2
  let realizedRows : List Nat := ((runLog dec).foldl (init := (0, [])) fun (i, acc) (k, _) => (i + 1, match k.decl with
      | .opaqueDecl v => if realized.contains v.name then i :: acc else acc
      | _ => acc)).2
  let fault : Option ArenaOut := if strict.isSome then
    (projFault? decIn).map fun (n, names) => ArenaOut.reject (.kernelSim n names .projProp decIn.profile) else none
  let postR ← IO.mkRef (fault, lastRealized, realizedRows)
  let decR ← IO.mkRef (some (⟨dec, dec0.1, decIn, dec0.2, hb, rfl, rfl⟩ : {d : Dec // ArenaDec assumed d}))
  try
    let outc : Option ArenaOut ← IO.FS.withFile outPath .write fun h =>
      (·.map ArenaOut.ofRun) <$> runSweepPar decR .arena limit? cap capPar 0 0 h assumed
    let (fault, lastRealized, realizedRows) ← postR.get
    match (outc.map Subtype.val : Option Outcome), strict with
    | some (.accept _), some what =>
      let outc := fault.getD (ArenaOut.decline (.kernelClause what))
      IO.println outc.1.summary
      return some outc
    | some (.reject (.entryFailed idx names detail)), _ =>
      let ownRow := realizedRows.contains idx && !missingConst detail
      let some (_, ax) := lastRealized.filter (fun r => idx ≤ r.1 && !ownRow) | do
        if let some o := outc then IO.println o.1.summary
        return outc
      let outc := ArenaOut.decline (.axiomOrder idx names ax)
      IO.println outc.1.summary
      return some outc
    | _, _ =>
      if let some o := outc then IO.println o.1.summary
      return outc
  catch e =>
    let outc := ArenaOut.decline (.ioError s!"output {outPath}: {e}")
    IO.eprintln outc.1.summary
    IO.println outc.1.summary
    return some outc

/-- The line of a decode error left tagged `malformed` (`errText`). -/
def malformedLine? (m : String) : Option Nat :=
  (lineError? m).bind fun (n, b) => if b.startsWith malformedTag then some n else none

/-- The profile the header line names: `k438` for format 3.2.0, else `k436`. -/
def headerProfile (path : String) : IO Soulgem.Spec.KProfile := do
  let l ← (← IO.FS.Handle.mk path .read).getLine
  return if (l.splitOn "\"format\":{\"version\":\"3.2.0\"}").length > 1 then .k438 else .k436

def shapeOutcome (path : String) (dr : DeclineReason) : IO ArenaOut := do
  if let .decodeError m := dr then
    if let some n := malformedLine? m then return ArenaOut.reject (.kernelSim n [] .malformed (← headerProfile path))
  return ((← shapeReject? path).map ArenaOut.reject).getD (ArenaOut.decline dr)

def decodeArena (filePath : String) : IO (Except ArenaOut (String × {d : Dec // DecodedOK d})) := do
  match ← decodeFileA filePath with
  | .ok d => return .ok (filePath, d)
  | .error dr@(.decodeError m) =>
    let some copy ← (if indexError m then renumbered? filePath else pure none)
      | return .error (← shapeOutcome filePath dr)
    IO.println s!"RENUMBERED {filePath} -> {copy}"
    match ← decodeFileA copy.toString with
    | .ok d => return .ok (copy.toString, d)
    | .error dr' => try return .error (← shapeOutcome copy.toString dr') finally IO.FS.removeFile copy
  | .error dr => return .error (ArenaOut.decline dr)

/-- `none`: a row of the chunked run reached `capPar`; the caller reruns with `capPar = 0` (`runSweep`). -/
def runArenaCore (filePath0 outPath : String) (limit? : Option Nat) (cap capPar : Nat) :
    IO (Option ArenaOut) := do
  let (filePath, dec) ← match ← decodeArena filePath0 with
    | .ok r => pure r
    | .error outc =>
      IO.eprintln outc.1.summary
      IO.println outc.1.summary
      return some outc
  if filePath == filePath0 then runDecoded filePath dec outPath limit? cap capPar
  else try runDecoded filePath dec outPath limit? cap capPar finally IO.FS.removeFile filePath

def watchReserveKB : Nat := 84_000

def watchPollMs : UInt32 := 100

def readNatFile (p : System.FilePath) : IO (Option Nat) := do
  try return (← IO.FS.readFile p).trimAscii.toString.toNat? catch _ => return none

/-- The number after `key` on the first line of `s` that starts with it. -/
def fieldNat (s key : String) : Option Nat :=
  (s.splitOn "\n").findSome? fun l =>
    if l.startsWith key then ((l.drop key.length).trimAscii.toString.takeWhile Char.isDigit).toNat? else none

def memRoomKB : IO (Option Nat) := do
  let avail ← try pure (fieldNat (← IO.FS.readFile "/proc/meminfo") "MemAvailable:") catch _ => pure none
  let cg ← try
      let some p := ((← IO.FS.readFile "/proc/self/cgroup").splitOn "\n").findSome? (·.dropPrefix? "0::" |>.map (·.toString))
        | pure none
      let d : System.FilePath := System.FilePath.mk "/sys/fs/cgroup" / (p.dropWhile (· == '/')).toString
      let file := (fieldNat (← IO.FS.readFile (d / "memory.stat")) "file ").getD 0
      match ← readNatFile (d / "memory.max"), ← readNatFile (d / "memory.current") with
      | some m, some c => pure (some ((m + file - c) / 1024))
      | _, _ => pure none
    catch _ => pure none
  return match avail, cg with
    | some a, some c => some (min a c)
    | a, c => a <|> c

partial def watchMem : IO Unit := do
  IO.sleep watchPollMs
  if ← IO.checkCanceled then return
  let some r ← memRoomKB | return
  if r < watchReserveKB then
    let outc := Outcome.decline (.ioError s!"memory: {r} kB left, under {watchReserveKB} kB, rss {← rssKB} kB")
    IO.eprintln outc.summary
    IO.println outc.summary
    (← IO.getStdout).flush
    IO.Process.exit 2
  watchMem

def runArenaUnwatched (filePath outPath : String) (limit? : Option Nat) (cap capPar : Nat) : IO ArenaOut := do
  try
    match ← runArenaCore filePath outPath limit? cap capPar with
    | some outc => return outc
    | none => return (← runArenaCore filePath outPath limit? cap 0).getD (ArenaOut.decline (.ioError "rerun returned none"))
  catch e =>
    let outc := ArenaOut.decline (.ioError s!"uncaught: {e}")
    try IO.eprintln outc.1.summary catch _ => pure ()
    return outc

def runArena (filePath outPath : String) (limit? : Option Nat) (cap capPar : Nat) : IO ArenaOut := do
  let w ← IO.asTask watchMem .dedicated
  try runArenaUnwatched filePath outPath limit? cap capPar finally IO.cancel w

end Sgcheck.U.Sweep

@[extern "sg_commit_verdict"] opaque commitVerdict (code : UInt32) : UInt32

open Sgcheck.U.Sweep in
def mainCore (args : List String) : IO UInt32 := do
  let refuse (msg : String) : IO UInt32 := do
    let outc := Outcome.decline (.invalidCli msg)
    IO.eprintln outc.summary
    IO.println outc.summary
    return outc.code
  match args with
  | "usweep" :: f :: o :: rest => do
    let arg (key : String) : Option String :=
      (rest.find? (·.startsWith (key ++ "="))).map fun a => (a.drop (key.length + 1)).toString
    let keys := ["limit", "cap", "parcap", "policy"]
    if let some a := rest.find? (fun a => !keys.any (fun k => a.startsWith (k ++ "="))) then
      return ← refuse s!"usweep: unknown or forbidden argument {a}; allowed: {keys.map (· ++ "=")}"
    if let some k := keys.find? (fun k => (rest.filter (·.startsWith (k ++ "="))).length > 1) then
      return ← refuse s!"usweep: {k}= given more than once"
    if let some k := ["limit", "cap", "parcap"].find? (fun k => (arg k).any (·.toNat?.isNone)) then
      return ← refuse s!"usweep: {k}= is not a number"
    if (arg "policy").any (· != "off") then
      return ← refuse "usweep: policy= takes only off"
    if arg "policy" != some "off" then
      return ← refuse "sgarena runs policy=off only; claim mode is sgcheck-u's"
    let limit? := (arg "limit").bind String.toNat?
    let cap := ((arg "cap").bind String.toNat?).getD defaultCap
    let capPar := ((arg "parcap").bind String.toNat?).getD parCap
    let outc ← runArena f o limit? cap capPar
    return outc.1.code
  | ["renumber", i, o] => do
    let some p ← renumbered? i | return 2
    try IO.FS.writeBinFile o (← IO.FS.readBinFile p) finally IO.FS.removeFile p
    return 0
  | ["classes"] => do
    for l in rejectMeaningLines do IO.println l
    return 0
  | _ => refuse ("usage: sgarena usweep FILE OUT [cap=N] [parcap=N] [limit=N] policy=off" ++
      " | sgarena classes | sgarena renumber IN OUT")

def main (args : List String) : IO UInt32 := do
  return commitVerdict (← mainCore args)
