import Sgcheck.U.SweepRows

/-! # `sgcheck usweep`: the untyped checker over a whole export, as a printer over the pure fold

The checks are `entryRow` (SweepRows.lean): this file prints. `run` walks `runLog d` (by definition `claimLog d`,
`runLog_eq_claimLog` in SweepRunLog.lean) from `initSt`'s own `(cfg, st0)`, calls `entryRow` once per entry, and prints
each row's trace: a line `#row ...` is a TSV row (prefixed by the entry's index, `@US@` replaced by the entry's
microseconds), `#cnt KEY` bumps a counter, the rest is printed as is. After the log it prints `FOLD b`, the conjunction of
the entries' verdicts: the loop is `foldRows`' (`p.1 && r.1`, the state threaded), so `FOLD true` reads
`(foldRows cfg (claimLog d) st0).1 = true`, the hypothesis `hacc` of `usweep_sound_final` (the
rows carry neither `templRow`'s nor `litRow`'s conjunct, so they are no reading of it). Under `limit=` it prints
`FOLD partial`; a `STOP` returns before the line. `ENTRYFAIL k names` marks each refused entry of the log.
Then the controls, after the fold so their terms are interned in no state the fold reads (all must come out as stated,
else the run is void): `PlantV` (a value `Type 1`) refused, `PlantI` (a field above its block's level) refused, the image
of `Prop Prop` refused. -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

namespace Sgcheck.U.Sweep



/-- The claim's log, `claimLog`'s body (SweepUsweep.lean, a proof module this executable does not import); the two are
equal by `rfl` (`runLog_eq_claimLog`). -/
def runLog (d : Dec) : List (KDecl × Array Nat) :=
  (d.out.toList.zip d.eids.toList).filter fun p => keptEntry p.1

def run (dR : IO.Ref Dec) (limit : Nat) (cap : Nat) (out : IO.FS.Handle) : IO UInt32 := do
  -- Taken out of the Ref, the Dec is owned here and dropped after `initSt`, leaving the source store the only
  -- owner of `d.exprs` and `d.snodes` (its `v` and `nodes`). Passed as a plain argument it was borrowed, the
  -- caller kept it alive through the sweep, and the store's first push copied both arrays.
  let d ← dR.modifyGet fun d => (d, {})
  let all := (runLog d).toArray
  let full := all.size
  let kept := all.extract 0 limit
  -- the value plant: the first universe-monomorphic definition with value `Type 1` (its type is not `Type 1`)
  let isD : KDecl × Array Nat → Bool := fun (e, _) => match e.decl with
    | .defnDecl v => v.levelParams.isEmpty && v.type != .sort (.succ (.succ .zero))
    | _ => false
  let some (ed, eidD) := kept.find? isD | IO.println "STOP no definition to plant"; return 1
  let .defnDecl v := ed.decl | return 1
  let pv : Expr := .sort (.succ .zero)
  let plantV : KDecl := ⟨.defnDecl { v with name := `PlantV, value := pv }, []⟩
  let memoR ← IO.mkRef ({} : Search.MemoTbl)
  let zI := mkZ ((kept.toList.flatMap (declNamesK ·.1)) ++ declNamesK plantI ++ declNamesK plantV)
  -- `initSt`'s state as it is: the start `usweep_sound_final` names (the plants' terms are interned after the fold)
  let .ok (cfg, st0) := initSt d cap memoR zI | IO.println "STOP initial state"; return 1
  let n := kept.size + 2
  let t0 ← IO.monoMsNow
  let mut tLast := t0
  let mut st : SwSt := st0
  let mut cfgW : Cfg := cfg
  let mut fold := true
  let mut plants : Array (KDecl × Array Nat) := #[]
  let mut trPlant := 0
  let mut cnt : Std.HashMap String Nat := {}
  let mut tKind : Std.HashMap String Nat := {}
  out.putStrLn "#k\tkind\tname\tresult\tus\tsteps\tstore\tsrc"
  for k in [0:n] do
    if k == kept.size then
      IO.println s!"FOLD {if kept.size == full then toString fold else "partial"}"
      -- the plants' terms go into the source store; each declaration's derived source nodes are dropped after it
      -- (`SStore.truncate`) down to the store the plants start from
      let (pvId, ts1) := runTM st.ts (TM.ofE pv)
      let .ok pvId := pvId | IO.println "STOP plant"; return 1
      let (trP, ts2) := runTM ts1 (TM.ofE (.app (.sort .zero) (.sort .zero)))
      let .ok trP := trP | return 1
      st := { st with ts := ts2 }
      cfgW := { cfg with srcBase := ts2.src.size }
      plants := #[(plantI, #[]), (plantV, #[eidD[0]!, pvId])]
      trPlant := trP
    let some (e, eid) := (if k < kept.size then kept[k]? else plants[k - kept.size]?) | break
    if k % 2000 == 0 || (← IO.monoMsNow) - tLast > 60000 then
      tLast ← IO.monoMsNow
      IO.println s!"PROGRESS {k} {tLast - t0} ms store {st.ts.u.s.size} src {st.ts.src.size} rss {← rssKB} kB"
      (← IO.getStdout).flush
    let tw ← IO.monoNanosNow
    -- `st` has no later use: the call owns it, so the row's writes are in place
    let plantTcx := if (declNamesK e).any (· == `PlantV) then some (st.tcx cfgW []) else none
    let (ok, st', tr) := entryRow cfgW st e eid
    let us := ((← IO.monoNanosNow) - tw) / 1000
    tKind := tKind.insert (kindOf e.decl) (tKind.getD (kindOf e.decl) 0 + us)
    let names := declNamesK e
    let isPlantI := names.any (· == `PlantI)
    let mut stop := false
    for l0 in tr do
      let l := (l0.replace "@K@" (toString k)).replace "@US@" (toString us)
      if l.startsWith "#cnt " then cnt := bump cnt (l.drop 5).toString
      else if l.startsWith "#row " then
        unless isPlantI do out.putStrLn s!"{k}\t{l.drop 5}"; out.flush
      else
        IO.println l
        if l.startsWith "STOP" then stop := true
    if k < kept.size then
      fold := fold && ok
      unless ok do IO.println s!"ENTRYFAIL {k} {names}"
    if names.any (· == `PlantV) then
      IO.println s!"CONTROL PlantV {if ok then "pass" else "fail"} (expect fail)"
      let (r, _) := runTM (fresh st'.ts) (TM.tr (plantTcx.getD (st'.tcx cfgW [])) M.depth 0 trPlant)
      IO.println s!"CONTROL img-plant refused {r matches .error _} (expect true)"
    if isPlantI then IO.println s!"CONTROL PlantI wf {ok} (expect false)"
    st := st'
    if stop then return 1
  IO.println s!"DONE {n} entries in {(← IO.monoMsNow) - t0} ms store {st.ts.u.s.size} src {st.ts.src.size} rss {← rssKB} kB"
  IO.println s!"KIND-MS {tKind.toList.map fun (k, v) => (k, v / 1000)}"
  for (kk, v) in cnt.toList do IO.println s!"COUNT {kk} {v}"
  return 0

end Sgcheck.U.Sweep
