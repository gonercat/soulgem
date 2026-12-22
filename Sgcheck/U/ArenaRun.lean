module

public import Sgcheck.U.ArenaParCert
public import Sgcheck.U.ArenaLit

@[expose] public section

/-! # The sweep runners: each verdict carries `RunCert`, the hypotheses of the outcome theorems. -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

namespace Sgcheck.U.Sweep

/-- Code 0 only when every row of `d`'s run log passes (`runCert_sound`). -/
def RunCert (d : Dec) (axs : List Name) (mode : RunMode) (policyRc linkRc : UInt32) (o : Outcome) : Prop :=
  o.code = 0 → ∃ (cap : Nat) (memoR : IO.Ref Search.MemoTbl) (zI : NT Unit) (cfg : Cfg) (st0 : SwSt) (checked : Nat)
    (dc : Option DeclineReason) (rj : Option RejectReason), initSt d cap memoR zI axs = .ok (cfg, st0) ∧
    ((∃ (mask : ByteArray) (capOf : Cfg → SwSt → KDecl → Array Nat → Nat),
        AllPassR (entryRowV capOf) cfg (runLog d) (st0.freeSrc mask) ∧
        (mkSweepOutcome mode d.header d.out.size (runLog d).length none policyRc linkRc checked true dc rj).code = 0) ∨
      (mkSweepOutcome mode d.header d.out.size (runLog d).length none policyRc linkRc checked
        (foldRows cfg (runLog d) st0).1 dc rj).code = 0)

abbrev OutC (d : Dec) (axs : List Name) (mode : RunMode) (policyRc linkRc : UInt32) :=
  {o : Outcome // RunCert d axs mode policyRc linkRc o}

def OutC.decline {d : Dec} {axs : List Name} {mode : RunMode} {policyRc linkRc : UInt32} (dr : DeclineReason) :
    OutC d axs mode policyRc linkRc :=
  ⟨.decline dr, fun h => absurd h (by simp [Outcome.code])⟩

/-- Code 0 holds a certificate for some decoded export with property `P`. -/
def RunOK (P : Dec → Prop) (axs : List Name) (mode : RunMode) (policyRc linkRc : UInt32) (o : Outcome) : Prop :=
  o.code = 0 → ∃ d, P d ∧ RunCert d axs mode policyRc linkRc o

abbrev OutP (P : Dec → Prop) (axs : List Name) (mode : RunMode) (policyRc linkRc : UInt32) :=
  {o : Outcome // RunOK P axs mode policyRc linkRc o}

def OutP.decline {P : Dec → Prop} {axs : List Name} {mode : RunMode} {policyRc linkRc : UInt32} (dr : DeclineReason) :
    OutP P axs mode policyRc linkRc :=
  ⟨.decline dr, fun h => absurd h (by simp [Outcome.code])⟩

def OutC.lift {P : Dec → Prop} {d : Dec} {axs : List Name} {mode : RunMode} {policyRc linkRc : UInt32} (hd : P d)
    (o : OutC d axs mode policyRc linkRc) : OutP P axs mode policyRc linkRc :=
  ⟨o.1, fun _ => ⟨d, hd, o.2⟩⟩

def runSweep {P : Dec → Prop} (dR : IO.Ref (Option {d // P d})) (mode : RunMode) (limit? : Option Nat) (cap : Nat)
    (policyRc linkRc : UInt32) (out : IO.FS.Handle) (axs : List Name := []) :
    IO (OutP P axs mode policyRc linkRc) := do
  let some ⟨d, hd⟩ ← dR.modifyGet fun o => (o, none) | return OutP.decline (.ioError "no decoded export")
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
  match hinit : initSt d cap memoR zI axs with
  | .error _ =>
    IO.println "STOP initial state"
    return OutP.decline (.initFailed "initSt failed")
  | .ok (cfg, st0) =>
  let n := kept.size
  let t0 ← IO.monoMsNow
  let mut tLast := t0
  let mut sc : SerialC cfg (runLog d) st0 := SerialC.init cfg (runLog d) st0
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
      if let some dr := droppedAxiomFault cfg sc.st ea eida then
        if firstDecline.isNone then firstDecline := some dr
      ai := ai + 1
    let some _ := kept[k]? | break
    let some ⟨x, hx⟩ := all[sc.k]?.attach | break
    let e := x.1
    if k % 2000 == 0 || (← IO.monoMsNow) - tLast > 60000 then
      tLast ← IO.monoMsNow
      IO.println s!"PROGRESS {k} {tLast - t0} ms store {sc.st.ts.u.s.size} src {sc.st.ts.src.size} rss {← rssKB} kB"
      (← IO.getStdout).flush
    let tw ← IO.monoNanosNow
    let (sc', ok, st', tr) := sc.step x (List.getElem?_toArray.symm.trans hx)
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
    unless ok do
      IO.println s!"ENTRYFAIL {k} {names}"
      let (cls, dropped') := classifyRowFailure st'.ts.src droppedDeps k e x.2 tr
      droppedDeps := dropped'
      (firstDecline, firstReject) := noteFailure firstDecline firstReject cls
    sc := sc'
    if stop then break
  let isFull := limit?.isNone && sc.k == full
  if isFull then
    for (_, ea, eida) in dropAt.extract ai dropAt.size do
      if let some dr := droppedAxiomFault cfg sc.st ea eida then
        if firstDecline.isNone then firstDecline := some dr
  IO.println s!"FOLD {if isFull then toString sc.ok else "partial"}"
  IO.println s!"DONE {sc.k} entries in {(← IO.monoMsNow) - t0} ms store {sc.st.ts.u.s.size} src {sc.st.ts.src.size} rss {← rssKB} kB"
  IO.println s!"KIND-MS {tKind.toList.map fun (k, v) => (k, v / 1000)}"
  for (kk, v) in cnt.toList do IO.println s!"COUNT {kk} {v}"
  let outcome := mkSweepOutcome mode headerOk totalDecls full limit? policyRc linkRc sc.k sc.ok firstDecline firstReject
  return OutC.lift hd ⟨outcome, fun h0 => by
    have h1 : (mkSweepOutcome mode d.header d.out.size (runLog d).length limit? policyRc linkRc sc.k sc.ok
        firstDecline firstReject).code = 0 := by rw [← List.size_toArray]; exact h0
    have hl := (mkSweepOutcome_code_zero h1).2.1
    subst hl
    exact ⟨cap, memoR, zI, cfg, st0, sc.k, firstDecline, firstReject, hinit, Or.inr (SerialC.code_zero sc h1)⟩⟩

structure RowsC (P : Nat → Prop) where
  slot : Array (Option (RowC P))
  okB : ByteArray
  fuel : Std.HashSet Nat := {}
  redo : Bool := false

def RowsC.empty {P : Nat → Prop} (n : Nat) : RowsC P :=
  { slot := Array.replicate n none, okB := ByteArray.mk (Array.replicate ((n + 7) / 8) 0) }

def RowsC.put {P : Nat → Prop} (rs : RowsC P) (a : Array (KDecl × Array Nat)) (capC : Nat) (rc : RowC P) : RowsC P :=
  { slot := rs.slot.set! rc.k (some rc)
    okB := if rc.r.ok then bitSet rs.okB rc.k else bitClr rs.okB rc.k
    fuel := if !rc.r.ok && !(a[rc.k]?).any (rowFailsBelow capC ·.1 rc.r.tr) then rs.fuel.insert rc.k else rs.fuel.erase rc.k
    redo := rs.redo || rc.r.redo }

def FoldC.halt {P : Nat → Prop} (fc : FoldC P) : FoldC P := ⟨{ fc.f with halt := true }, fc.hc, fc.hp⟩

def parBusyC {α : Type} (ts : Array (Nat × Nat × Task (α × Option β))) : BaseIO (Nat × List (Task (α × Option β))) := do
  let mut live := []
  let mut held := 0
  for (_, _, t) in ts do
    if ← IO.hasFinished t then
      if t.get.2.isSome then held := held + 1
    else live := t :: live
  return (held + live.length, live)

section Par

variable {cfg : Cfg} {cap : Nat} {log : Log} {stF : SwSt}

/-- Rows from `f.cur` up to `lim` folded in index order, `#row` lines written, slots freed. -/
def drainC (kc : KeptC log) (faults : Array (Nat × DeclineReason)) (out : IO.FS.Handle) (lim : Nat)
    (rs : RowsC (RowPass cfg cap log stF)) (fc : FoldC (RowPass cfg cap log stF)) :
    IO (RowsC (RowPass cfg cap log stF) × FoldC (RowPass cfg cap log stF)) := do
  let mut rs := rs
  let mut fc := fc
  while fc.f.cur < lim && !fc.f.stop && !fc.f.halt do
    let k := fc.f.cur
    let some (some rc) := rs.slot[k]? | break
    fc := fc.faults faults k
    let some (e, eid) := kc.a[k]? | fc := fc.halt; break
    rs := { rs with slot := rs.slot.set! k none }
    match fc.row e eid rc with
    | none => fc := fc.halt; break
    | some (fc', rowLines) =>
      for l in rowLines do out.putStrLn l
      fc := fc'
  return (rs, fc)

/-- Collects finished segments; reruns each stopped row alone at `cap`, respawning the rest from its state. -/
def recheckRoundC (kc : KeptC log) (capC : Nat) (segs : Array (Nat × Nat × Task (ChunkC cfg cap log stF)))
    (rows : RowsC (RowPass cfg cap log stF)) (full : Std.HashSet Nat) :
    IO (RowsC (RowPass cfg cap log stF) × Std.HashSet Nat × Array (Nat × Nat × Task (ChunkC cfg cap log stF))) := do
  let mut rows := rows
  let mut full := full
  let mut stopped : Array (StopC cfg log stF) := #[]
  for (_, _, t) in segs do
    let (rs, s?) := t.get
    for rc in rs do rows := rows.put kc.a capC rc
    if let some sc := s? then stopped := stopped.push sc
  let mut next : Array (Nat × Nat × Task (ChunkC cfg cap log stF)) := #[]
  for sc in stopped do
    if hk : kc.lo ≤ sc.k0 then
      match recheckC cfg cap log stF kc sc hk with
      | none => break
      | some (rc, sp) =>
        IO.println s!"PAR recheck {sc.ks} at cap {cap}"
        rows := rows.put kc.a capC rc
        full := full.insert sc.ks
        if sc.ks + 1 < sc.k0 + sc.len then
          let len := sc.k0 + sc.len - (sc.ks + 1)
          if h : sp.k = sc.ks + 1 ∧ kc.lo ≤ sc.ks + 1 ∧ sc.ks + 1 + len ≤ log.length then
            next := next.push (sc.ks + 1, len,
              Task.spawn fun _ => chunkC cfg cap log stF kc (sc.ks + 1) len sp.st (h.1 ▸ sp.h) h.2.1 h.2.2)
          else break
    else break
  return (rows, full, next)

end Par

def runSweepPar {P : Dec → Prop} (dR : IO.Ref (Option {d // P d})) (mode : RunMode) (limit? : Option Nat)
    (cap capPar : Nat) (policyRc linkRc : UInt32) (out : IO.FS.Handle) (axs : List Name := []) :
    IO (Option (OutP P axs mode policyRc linkRc)) := do
  if limit?.isSome || capPar == 0 || ((← dR.get).map (·.1.out.size)).getD 0 < parMinEntries then
    return some (← runSweep dR mode limit? cap policyRc linkRc out axs)
  let some ⟨d, hd⟩ ← dR.modifyGet fun o => (o, none) | return some (OutP.decline (.ioError "no decoded export"))
  let headerOk := d.header
  let totalDecls := d.out.size
  let dropped0 := droppedAxioms d
  let dropAt := droppedAt d
  let log := runLog d
  let mut kc : KeptC log := KeptC.init log
  let memoR ← IO.mkRef ({} : Search.MemoTbl)
  let zI := mkZ (kc.a.toList.flatMap (declNamesK ·.1))
  let capC := min cap capPar
  match hinit : initSt d capC memoR zI axs with
  | .error _ =>
    IO.println "STOP initial state"
    return some (OutP.decline (.initFailed "initSt failed"))
  | .ok (cfg, st0) =>
  let nb := cfg.srcBase
  let km := keepBits st0.ts.src nb (kc.a ++ dropAt.map fun (_, ea, eida) => (ea, eida))
  IO.println s!"FREE {nb - countBits km nb} of {nb} source nodes theorem-only"
  let mask := ByteArray.mk (km.data.map (~~~ ·))
  let stF := st0.freeSrc mask
  let n := kc.a.size
  have hn : n = log.length := List.size_toArray
  let b := (n + parChunks - 1) / parChunks
  IO.println s!"PAR chunks {(n + b - 1) / b} of {b} entries"
  let t0 ← IO.monoMsNow
  let mut tasks : Array (Nat × Nat × Task (ChunkC cfg cap log stF)) := #[]
  let mut faults : Array (Nat × DeclineReason) := #[]
  let mut sp : SpineC cfg log stF := SpineC.init cfg log stF
  let mut ai := 0
  let mut rows : RowsC (RowPass cfg cap log stF) := RowsC.empty n
  let mut fo : FoldC (RowPass cfg cap log stF) := FoldC.init _ dropped0
  let mut full : Std.HashSet Nat := {}
  out.putStrLn "#k\tkind\tname\tresult\tus\tsteps\tstore\tsrc"
  for k in [0:n] do
    while h : ai < dropAt.size do
      let (c, ea, eida) := dropAt[ai]
      if c != k then break
      if (droppedAxiomFault cfg sp.st ea eida).isSome then
        for (_, _, t) in tasks do let _ ← IO.wait t
        if let some dr := droppedAxiomFault { cfg with cap } sp.st ea eida then faults := faults.push (k, dr)
      ai := ai + 1
    let some _ := kc.a[k]? | break
    if k % b == 0 then
      let mut busy ← parBusyC tasks
      while parWindow ≤ busy.1 do
        if h : 0 < busy.2.length then
          let _ ← IO.waitAny busy.2 h
        else
          let r ← recheckRoundC kc capC tasks rows full
          rows := r.1; full := r.2.1; tasks := r.2.2
        busy ← parBusyC tasks
      IO.println s!"SPAWN {k} at {(← IO.monoMsNow) - t0} ms rss {← rssKB} kB busy {busy.1}"
      (← IO.getStdout).flush
      let mut live : Array (Nat × Nat × Task (ChunkC cfg cap log stF)) := #[]
      for (k0, len, t) in tasks do
        if (← IO.hasFinished t) && t.get.2.isNone then
          for rc in t.get.1 do rows := rows.put kc.a capC rc
        else live := live.push (k0, len, t)
      tasks := live
      if rows.redo then
        for (_, _, t) in tasks do let _ ← IO.wait t
        IO.println "PAR redo"
        return none
      (rows, fo) ← drainC kc faults out k rows fo
      kc := kc.strip rows.okB (tasks.foldl (fun m (k0, _, _) => min m k0) k)
      let len := min b (n - k)
      if h : sp.k = k ∧ kc.lo ≤ k ∧ k + len ≤ log.length then
        tasks := tasks.push (k, len, Task.spawn fun _ => chunkC cfg cap log stF kc k len sp.st (h.1 ▸ sp.h) h.2.1 h.2.2)
      else return some (OutP.decline (.ioError s!"chunked run: spine at {sp.k} for entry {k}"))
    let some ⟨x, hx⟩ := kc.a[k]?.attach | break
    if h : sp.k = k ∧ kc.lo ≤ k then
      sp := sp.step x (by rw [h.1, ← kc.h k h.2]; exact hx)
    else return some (OutP.decline (.ioError s!"chunked run: spine at {sp.k} for entry {k}"))
  for (_, ea, eida) in dropAt.extract ai dropAt.size do
    if (droppedAxiomFault cfg sp.st ea eida).isSome then
      for (_, _, t) in tasks do let _ ← IO.wait t
      if let some dr := droppedAxiomFault { cfg with cap } sp.st ea eida then faults := faults.push (n, dr)
  IO.println s!"SPINE {n} entries in {(← IO.monoMsNow) - t0} ms rss {← rssKB} kB"
  while !tasks.isEmpty do
    let r ← recheckRoundC kc capC tasks rows full
    rows := r.1; full := r.2.1; tasks := r.2.2
    (rows, fo) ← drainC kc faults out n rows fo
  if rows.redo then
    IO.println "PAR redo"
    return none
  if capC < cap && rows.fuel.toList.any (!full.contains ·) then
    IO.println s!"PAR fuel at cap {capC}: rerun at cap {cap}"
    return none
  (rows, fo) ← drainC kc faults out n rows fo
  for l in fo.f.lines do IO.println l
  let mut firstDecline := fo.f.firstDecline
  if !fo.f.stop then
    for (_, dr) in faults.extract fo.f.fi faults.size do
      if firstDecline.isNone then firstDecline := some dr
  out.flush
  let isFull := fo.f.checked == n
  IO.println s!"FOLD {if isFull then toString fo.f.fold else "partial"}"
  IO.println s!"DONE {fo.f.checked} entries in {(← IO.monoMsNow) - t0} ms rss {← rssKB} kB"
  for (kk, v) in fo.f.cnt.toList do IO.println s!"COUNT {kk} {v}"
  let outcome := mkSweepOutcome mode headerOk totalDecls n none policyRc linkRc fo.f.checked fo.f.fold firstDecline
    fo.f.firstReject
  return some <| OutC.lift hd ⟨outcome, fun h0 => by
    have h1 : (mkSweepOutcome mode d.header d.out.size log.length none policyRc linkRc fo.f.checked fo.f.fold
        firstDecline fo.f.firstReject).code = 0 := by rw [← hn]; exact h0
    have hf := (mkSweepOutcome_code_zero h1).2.2.2.1
    have h2 : (mkSweepOutcome mode d.header d.out.size log.length none policyRc linkRc fo.f.checked true
        firstDecline fo.f.firstReject).code = 0 := hf ▸ h1
    exact ⟨capC, memoR, zI, cfg, st0, fo.f.checked, firstDecline, fo.f.firstReject, hinit,
      Or.inl ⟨mask, capMix cap, FoldC.code_zero fo h1, h2⟩⟩⟩

/-- `d` is `realizeAxioms` of the byte-literal pass of a decoded export, and `axs` its assumed axioms. -/
def ArenaDec (axs : List Name) (d : Dec) : Prop :=
  ∃ d0 dB, DecodedOK d0 ∧ realizeByteLits d0 = .ok dB ∧ d = realizeAxioms dB ∧ axs = assumedNames d (axCandidates dB)

def ArenaOK (o : Outcome) : Prop :=
  o.code = 0 → ∃ axs mode policyRc linkRc, RunOK (ArenaDec axs) axs mode policyRc linkRc o

abbrev ArenaOut := {o : Outcome // ArenaOK o}

def ArenaOut.reject (r : RejectReason) : ArenaOut := ⟨.reject r, fun h => absurd h (by simp [Outcome.code])⟩

def ArenaOut.decline (dr : DeclineReason) : ArenaOut := ⟨.decline dr, fun h => absurd h (by simp [Outcome.code])⟩

def ArenaOut.ofRun {axs : List Name} {mode : RunMode} {policyRc linkRc : UInt32}
    (o : OutP (ArenaDec axs) axs mode policyRc linkRc) : ArenaOut :=
  ⟨o.1, fun hz => ⟨axs, mode, policyRc, linkRc, o.2⟩⟩

end Sgcheck.U.Sweep
