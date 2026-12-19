module

public import Sgcheck.U.SweepRows
public import Sgcheck.U.Outcome
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Lex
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
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.System.IO
import all Init.System.ST
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # `sgcheck usweep`: the untyped checker over a whole export, returning a typed `Outcome` -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

namespace Sgcheck.U.Sweep

def droppedAt (d : Dec) : Array (Nat × KDecl × Array Nat) := Id.run do
  let mut acc := #[]
  let mut c := 0
  for (e, eid) in d.out.toList.zip d.eids.toList do
    if keptEntry e then c := c + 1 else acc := acc.push (c, e, eid)
  return acc

/-- A dropped axiom's type is a type in the kept prefix before it (`tyRun`); `none` when it is. -/
def droppedAxiomFault (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : Option DeclineReason :=
  match e.decl, eid[0]? with
  | .axiomDecl v, some tyS =>
    match (tyRun (st.tcxV cfg v.levelParams) tyS st.ts).1 with
    | .ok _ => none
    | .error m => some (.kernelClause s!"axiom {v.name}: type not shown a type ({m})")
  | _, _ => some (.kernelClause s!"dropped entry {declNamesK e} is not an axiom with a type id")

def runSweep (dR : IO.Ref Dec) (mode : RunMode) (limit? : Option Nat) (cap : Nat)
    (policyRc linkRc : UInt32) (out : IO.FS.Handle) (axs : List Name := []) : IO Outcome := do
  let d ← dR.modifyGet fun d => (d, {})
  let headerOk := d.header
  let totalDecls := d.out.size
  let dropped0 := droppedAxioms d
  let dropAt := droppedAt d
  let all := (runLog d).toArray
  let full := all.size
  let kept := match limit? with
    | some lim => all.extract 0 lim
    | none => all
  let memoR ← IO.mkRef ({} : Search.MemoTbl)
  let zI := mkZ (kept.toList.flatMap (declNamesK ·.1))
  let .ok (cfg, st0) := initSt d cap memoR zI axs | do
    let outc := Outcome.decline (.initFailed "initSt failed")
    IO.println "STOP initial state"
    return outc
  let n := kept.size
  let t0 ← IO.monoMsNow
  let mut tLast := t0
  let mut st : SwSt := st0
  let mut fold := true
  let mut checked := 0
  let mut droppedDeps := dropped0
  let mut firstDecline : Option DeclineReason := none
  let mut firstReject : Option RejectReason := none
  let mut cnt : Std.HashMap String Nat := {}
  let mut tKind : Std.HashMap String Nat := {}
  out.putStrLn "#k\tkind\tname\tresult\tus\tsteps\tstore\tsrc"
  let mut ai := 0
  for k in [0:n] do
    while h : ai < dropAt.size do
      let (c, ea, eida) := dropAt[ai]
      if c != k then break
      if let some dr := droppedAxiomFault cfg st ea eida then
        if firstDecline.isNone then firstDecline := some dr
      ai := ai + 1
    let some (e, eid) := kept[k]? | break
    if k % 2000 == 0 || (← IO.monoMsNow) - tLast > 60000 then
      tLast ← IO.monoMsNow
      IO.println s!"PROGRESS {k} {tLast - t0} ms store {st.ts.u.s.size} src {st.ts.src.size} rss {← rssKB} kB"
      (← IO.getStdout).flush
    let tw ← IO.monoNanosNow
    let (ok, st', tr) := entryRow cfg st e eid
    let us := ((← IO.monoNanosNow) - tw) / 1000
    tKind := tKind.insert (kindOf e.decl) (tKind.getD (kindOf e.decl) 0 + us)
    let names := declNamesK e
    let mut stop := false
    for l0 in tr do
      let l := (l0.replace "@K@" (toString k)).replace "@US@" (toString us)
      if l.startsWith "#cnt " then cnt := bump cnt (l.drop 5).toString
      else if l.startsWith "#row " then
        out.putStrLn s!"{k}\t{l.drop 5}"; out.flush
      else
        IO.println l
        if l.startsWith "STOP" then stop := true
    checked := checked + 1
    unless ok do
      fold := false
      IO.println s!"ENTRYFAIL {k} {names}"
      let (cls, dropped') := classifyRowFailure st'.ts.src droppedDeps k e eid tr
      droppedDeps := dropped'
      match cls with
      | .error dr => if firstDecline.isNone then firstDecline := some dr
      | .ok rr => if firstReject.isNone then firstReject := some rr
    st := st'
    if stop then break
  let isFull := limit?.isNone && checked == full
  if isFull then
    for (_, ea, eida) in dropAt.extract ai dropAt.size do
      if let some dr := droppedAxiomFault cfg st ea eida then
        if firstDecline.isNone then firstDecline := some dr
  IO.println s!"FOLD {if isFull then toString fold else "partial"}"
  IO.println s!"DONE {checked} entries in {(← IO.monoMsNow) - t0} ms store {st.ts.u.s.size} src {st.ts.src.size} rss {← rssKB} kB"
  IO.println s!"KIND-MS {tKind.toList.map fun (k, v) => (k, v / 1000)}"
  for (kk, v) in cnt.toList do IO.println s!"COUNT {kk} {v}"
  let outcome := mkSweepOutcome mode headerOk totalDecls full limit? policyRc linkRc checked fold firstDecline firstReject
  return outcome

end Sgcheck.U.Sweep
