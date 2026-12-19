module

public import Sgcheck.U.SweepRun

@[expose] public section

/-! # `sgarena`'s chunked sweep: `entryRowT` rows from an `entryRowS` spine. -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

namespace Sgcheck.U.Sweep

abbrev ValueRowFn := Cfg → SwSt → KDecl → SpS → Name → List Name → Nat → Nat → Bool × SwSt × Tr

def entryRowWith (vr : ValueRowFn) (cfg : Cfg) (st0 : SwSt) (e : KDecl) (eid : Array Nat) : Bool × SwSt × Tr :=
  let spP := st0.sp
  let st1 := preRow st0 e
  let (okT, st2, trT) := templRow st1 e eid
  let (ok, st3, tr) :=
    if coreLikeB cfg.base e.decl then coreRow cfg st2 e spP
    else
      let (st3, trN) := natRow st2
      let (okL, st4, trL) := litRow cfg st3 e eid
      let (ok, st5, trK) :=
        match valParts e eid with
        | some (nm, lps, tyS, valS) => vr cfg st4 e spP nm lps tyS valS
        | none =>
          match e.decl with
          | .inductDecl lps nps tys false =>
            let st4' := freezeTs st4
            if !notNestedP st4'.ix.np nps tys then nestedRow cfg st4' e spP lps nps tys else plainRow cfg st4' e spP lps nps tys
          | _ => (false, st4, #[s!"STOP kind {kindOf e.decl} at @K@"])
      (okL && ok, st5, trN ++ trL ++ trK)
  (okT && ok, st3, trT ++ tr)

/-- `valueRow`'s verdict (`valueRowOk_eq`). -/
def valueRowOk (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name) (tyS valS : Nat) :
    Bool × Tr :=
  let okS := valSpecS st.ts.src spP e.decl nm tyS valS && namesAbsentB st.ix cfg.base [nm]
  let tcx := st.tcxV cfg lps
  match tyRunK e.decl tcx tyS st.ts with
  | (.error _, _) => (false, #[])
  | (.ok tyI, ts1) =>
    match valRun tcx valS tyI ts1 with
    | (valR, ts2) =>
      let keepV := match e.decl with | .defnDecl _ => true | _ => false
      let roots := match valR, keepV with | .ok vi, true => #[tyI, vi] | _, _ => #[tyI]
      let line := valRowLine e nm valR ts2
      match dropScratch cfg ts2 st.ts.u.s.size roots with
      | none => (false, #["STOP compaction"])
      | some _ => (okS && valR matches .ok _,
          bumpT #[] s!"{kindOf e.decl}-{if valR matches .ok _ then "pass" else "fail"}" ++ #[line])

/-- Evaluates `v` before `st` is next written in place. -/
@[noinline] def okThen (v : Bool × Tr) (st : SwSt) : (Bool × Tr) × SwSt := (v, st)

/-- `valueTablesWith` storing the value through `th` in the definition index. -/
def valueTablesWithT (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (tsF : TSt) (tyI' : Nat)
    (ent : Option (Nat × Nat × Nat)) (dfOpt : Option (Thunk (Option VDefEq))) (th : Thunk Expr) : SwSt :=
  let tyT := lazyTy st lps (valTerms e.decl).1
  let ix' := { st.ix.addEWith e th with con := st.ix.con.insert nm { uvars := lps.length, type := .bvar 0 } }
  let lz' := st.lz.insert nm (lps.length, tyT)
  let env' := withLazy (reix cfg.base ix'.con cfg.base) lz'
  match st with
  | ⟨_, _, sp, _, rs, Erev, kenv, shapes, cty, defs, rules, etas, projs, dfsV, _, rulesV, etasV, fams, litIn, litPend, natIn, rcl, rclOK, litOn⟩ =>
    let dfs' := match dfOpt with | some th => dfsV.insert nm th | none => dfsV
    ⟨tsF, ix', sp, env', rs, Erev, kenv, shapes, cty.insert nm (lps.length, tyI'), insOpt defs nm ent,
      rules, etas, projs, dfs', lz', rulesV, etasV, fams, litIn, litPend, natIn, rcl, rclOK, litOn⟩

def valueCommitT (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (th : Thunk Expr) : SwSt :=
  let s := valueTablesWithT cfg st e nm lps ts3 tyI' none none th
  { s with fams := certNow cfg s nm }

theorem valueCommitT_eq {cfg : Cfg} {st : SwSt} {e : KDecl} {nm : Name} {lps : List Name} {ts3 : TSt} {tyI' : Nat}
    {th : Thunk Expr} (h : th.get = kValE e) :
    valueCommitT cfg st e nm lps ts3 tyI' th = valueCommit cfg st e nm lps ts3 tyI' none := by
  simp only [valueCommitT, valueCommit, valueTables, valueTablesWithT, valueTablesWith, Ix.addEWith_eq _ _ h]

theorem valueCommitT_ts (cfg : Cfg) (st : SwSt) (t : TSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt)
    (tyI' : Nat) (th : Thunk Expr) :
    valueCommitT cfg { st with ts := t } e nm lps ts3 tyI' th = valueCommitT cfg st e nm lps ts3 tyI' th := rfl

/-- A theorem's value for the definition index, rebuilt from the source node table when forced. -/
def thmThunk (a : NTab) (i : Nat) : Thunk Expr :=
  let a' : NTab := if a.top.size = 0 then ⟨a.base, #[]⟩ else a
  Thunk.mk fun _ => (a'.exprOf i).getD default

theorem thmThunk_tab (a : NTab) : (if a.top.size = 0 then (⟨a.base, #[]⟩ : NTab) else a) = a := by
  split
  · rename_i h; cases a with
    | mk b t => simp only at h; rw [Array.eq_empty_of_size_eq_zero h]
  · rfl

def thmRowS (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name) (tyS valS : Nat) :
    Bool × SwSt × Tr :=
  let okS := valSpecS st.ts.src spP e.decl nm tyS valS && namesAbsentB st.ix cfg.base [nm]
  let tcx := st.tcxV cfg lps
  let ts0 := st.ts
  let st0 : SwSt := { st with ts := TSt.blank }
  let mark := ts0.u.s.size
  let (mark, tyR, ts1) := tyRunWithMark mark e.decl tcx tyS ts0
  match tyR with
  | .error m =>
    let line := s!"#row {kindOf e.decl}\t{nm}\tfail:type {m}\t0\t{ts1.u.steps}\t{ts1.u.s.size}\t{ts1.src.size}"
    match dropScratch cfg ts1 mark #[] with
    | some (_, ts2) => (false, { st0 with ts := ts2 }, bumpT #[] "type-refused" ++ #[line])
    | none => (false, st0, #["STOP compaction"])
  | .ok tyI =>
    match dropScratch cfg ts1 mark #[tyI] with
    | none => (false, st0, #["STOP compaction"])
    | some (rs', ts3) => (okS, valueCommitT cfg st0 e nm lps ts3 rs'[0]! (thmThunk ts0.src.nodes valS), #[])

def thmRowT (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name) (tyS valS : Nat) :
    Bool × SwSt × Tr :=
  let (v, st) := okThen (valueRowOk cfg st e spP nm lps tyS valS) st
  let (ok, st', tr) := thmRowS cfg st e spP nm lps tyS valS
  (v.1 && ok, st', if !tr.isEmpty then tr else v.2)

def valueRowT : ValueRowFn := fun cfg st e spP nm lps tyS valS =>
  match e.decl with
  | .thmDecl _ => thmRowT cfg st e spP nm lps tyS valS
  | _ => valueRow cfg st e spP nm lps tyS valS

def valueRowS : ValueRowFn := fun cfg st e spP nm lps tyS valS =>
  match e.decl with
  | .thmDecl _ => thmRowS cfg st e spP nm lps tyS valS
  | _ => valueRow cfg st e spP nm lps tyS valS

def entryRowT (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : Bool × SwSt × Tr := entryRowWith valueRowT cfg st e eid
def entryRowS (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : Bool × SwSt × Tr := entryRowWith valueRowS cfg st e eid

def _root_.Sgcheck.U.TCx.withCap (tcx : TCx) (c : Nat) : TCx := { tcx with u := { tcx.u with cap := c } }

def valueRowOkV (cfg : Cfg) (capV : Nat) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name)
    (tyS valS : Nat) : Bool × Tr :=
  let okS := valSpecS st.ts.src spP e.decl nm tyS valS && namesAbsentB st.ix cfg.base [nm]
  let tcx := st.tcxV cfg lps
  match tyRunK e.decl tcx tyS st.ts with
  | (.error _, _) => (false, #[])
  | (.ok tyI, ts1) =>
    match valRun (tcx.withCap capV) valS tyI ts1 with
    | (valR, ts2) =>
      let keepV := match e.decl with | .defnDecl _ => true | _ => false
      let roots := match valR, keepV with | .ok vi, true => #[tyI, vi] | _, _ => #[tyI]
      let line := valRowLine e nm valR ts2
      match dropScratch cfg ts2 st.ts.u.s.size roots with
      | none => (false, #["STOP compaction"])
      | some _ => (okS && valR matches .ok _,
          bumpT #[] s!"{kindOf e.decl}-{if valR matches .ok _ then "pass" else "fail"}" ++ #[line])

def thmRowV (cfg : Cfg) (capV : Nat) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name)
    (tyS valS : Nat) : Bool × SwSt × Tr :=
  let (v, st) := okThen (valueRowOkV cfg capV st e spP nm lps tyS valS) st
  let (ok, st', tr) := thmRowS cfg st e spP nm lps tyS valS
  (v.1 && ok, st', if !tr.isEmpty then tr else v.2)

def valueRowV (capV : Nat) : ValueRowFn := fun cfg st e spP nm lps tyS valS =>
  match e.decl with
  | .thmDecl _ => thmRowV cfg capV st e spP nm lps tyS valS
  | _ => valueRow cfg st e spP nm lps tyS valS

/-- `entryRowT` with a theorem's value run at step cap `capOf cfg st e eid`. -/
def entryRowV (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) :
    Bool × SwSt × Tr :=
  entryRowWith (valueRowV (capOf cfg st e eid)) cfg st e eid

structure RowOut where
  ok : Bool
  tr : Tr
  src? : Option SStore

def chunkRows (cfg : Cfg) (xs : Array (KDecl × Array Nat)) : Nat → Nat → SwSt → Array RowOut → Array RowOut
  | _, 0, _, out => out
  | k, n + 1, st, out =>
    match xs[k]? with
    | none => out
    | some (e, eid) =>
      let (ok, st', tr) := entryRowT cfg st e eid
      chunkRows cfg xs (k + 1) n st' (out.push { ok, tr, src? := if ok then none else some st'.ts.src })

def valueCapOut (c : Nat) (tr : Tr) : Bool :=
  tr.any fun l => l.startsWith "#row " &&
    match (l.drop 5).toString.splitOn "\t" with
    | kind :: _ :: res :: _ :: steps :: _ =>
      kind == "thm" && res.startsWith "fail:" && !res.startsWith "fail:type " &&
        (res == "fail:fuel" || steps.toNat?.any (c ≤ ·))
    | _ => false

/-- `chunkRows` stopped before its first row whose theorem value ran out of `cfg.cap`; returns that row's index. -/
def chunkRowsSus (cfg : Cfg) (xs : Array (KDecl × Array Nat)) :
    Nat → Nat → SwSt → Array RowOut → Array RowOut × Option Nat
  | _, 0, _, out => (out, none)
  | k, n + 1, st, out =>
    match xs[k]? with
    | none => (out, none)
    | some (e, eid) =>
      let (ok, st', tr) := entryRowT cfg st e eid
      if !ok && valueCapOut cfg.cap tr then (out, some k)
      else chunkRowsSus cfg xs (k + 1) n st' (out.push { ok, tr, src? := if ok then none else some st'.ts.src })

def refold (cfg : Cfg) (xs : Array (KDecl × Array Nat)) : Nat → Nat → SwSt → SwSt
  | _, 0, st => st
  | k, n + 1, st =>
    match xs[k]? with
    | none => st
    | some (e, eid) => refold cfg xs (k + 1) n (entryRowS cfg st e eid).2.1

abbrev ChunkOut := Array RowOut × Option (Nat × SwSt)

def spawnChunk (cfg : Cfg) (xs : Array (KDecl × Array Nat)) (k n : Nat) (s : SwSt) : Task ChunkOut :=
  Task.spawn fun _ => let r := chunkRowsSus cfg xs k n s #[]; (r.1, r.2.map fun i => (i, s))

def parBusy (ts : Array (Nat × Nat × Task ChunkOut)) : BaseIO (Nat × List (Task ChunkOut)) := do
  let mut live := []
  let mut held := 0
  for (_, _, t) in ts do
    if ← IO.hasFinished t then
      if t.get.2.isSome then held := held + 1
    else live := t :: live
  return (held + live.length, live)

/-- A value line that failed on a message other than `fuel` within fewer than `c` steps. -/
def rowFailsBelow (c : Nat) (tr : Tr) : Bool :=
  tr.any fun l => l.startsWith "#row " &&
    match (l.drop 5).toString.splitOn "\t" with
    | kind :: _ :: res :: _ :: steps :: _ =>
      (kind == "thm" || kind == "defn" || kind == "opaq") && res.startsWith "fail:" &&
        !(res == "fail:fuel" || res.endsWith " fuel") && steps.toNat?.any (· < c)
    | _ => false

/-- Collects finished segments; reruns each stopped row alone at `cap`, respawning the rest from its state. -/
def recheckRound (cfg : Cfg) (kept : Array (KDecl × Array Nat)) (cap : Nat) (segs : Array (Nat × Nat × Task ChunkOut))
    (rows : Array (Option RowOut)) (full : Std.HashSet Nat) :
    IO (Array (Option RowOut) × Std.HashSet Nat × Array (Nat × Nat × Task ChunkOut)) := do
  let mut rows := rows
  let mut full := full
  let mut stopped : Array (Nat × Nat × Nat × SwSt) := #[]
  for (k0, len, t) in segs do
    let (rs, s?) := t.get
    for h : i in [0:rs.size] do rows := rows.set! (k0 + i) (some rs[i])
    if let some (ks, s) := s? then stopped := stopped.push (k0, len, ks, s)
  let mut next : Array (Nat × Nat × Task ChunkOut) := #[]
  for (k0, len, ks, s) in stopped do
    let stk := refold cfg kept k0 (ks - k0) s
    let some (e, eid) := kept[ks]? | break
    let (ok, st', tr) := entryRowV (fun _ _ _ _ => cap) cfg stk e eid
    IO.println s!"PAR recheck {ks} at cap {cap}"
    rows := rows.set! ks (some { ok, tr, src? := if ok then none else some st'.ts.src })
    full := full.insert ks
    if ks + 1 < k0 + len then next := next.push (ks + 1, k0 + len - (ks + 1), spawnChunk cfg kept (ks + 1) (k0 + len - (ks + 1)) st')
  return (rows, full, next)

@[inline] def bitGet (m : ByteArray) (i : Nat) : Bool := (m.get! (i / 8) >>> (i % 8).toUInt8) &&& 1 == 1
@[inline] def bitSet (m : ByteArray) (i : Nat) : ByteArray := m.set! (i / 8) (m.get! (i / 8) ||| ((1 : UInt8) <<< (i % 8).toUInt8))

def keepBits (s : SStore) (n : Nat) (roots : Array (KDecl × Array Nat)) : ByteArray := Id.run do
  let mut m := ByteArray.mk (Array.replicate ((n + 7) / 8) 0)
  for (e, eid) in roots do
    let skip := match e.decl with | .thmDecl _ => eid[1]? | _ => none
    for j in eid do
      if j < n && skip != some j then m := bitSet m j
  for h : i' in [0:n] do
    let i := n - 1 - i'
    let keep := bitGet m i
    match s.nodes.get? i with
    | some (.lam _ f a _) | some (.pi _ f a _) => m := bitSet m f; if keep then m := bitSet m a
    | some (.proj _ _ x) => m := bitSet m x
    | some (.app f a) => if keep then m := bitSet (bitSet m f) a
    | some (.letE _ t v b _) => if keep then m := bitSet (bitSet (bitSet m t) v) b
    | _ => pure ()
  return m

/-- `st` with base source ids hollowed at the set bits of `mask` (`SStore.free`). -/
def SwSt.freeSrc (st : SwSt) (mask : ByteArray) : SwSt := { st with ts := { st.ts with src := st.ts.src.free 0 mask } }

/-- Drops a theorem's value; the run reads it through the definition index's thunk. -/
def stripThm (e : KDecl) : KDecl :=
  match e.decl with
  | .thmDecl v => { e with decl := .thmDecl { v with value := default } }
  | _ => e

def parMinEntries : Nat := 8192
def parChunks : Nat := 64
/-- Unfinished plus stopped tasks at most (each holds a state): the runner's 8 vCPUs less the spine. -/
def parWindow : Nat := 7
def parCap : Nat := 4000000

def runSweepPar (dR : IO.Ref Dec) (mode : RunMode) (limit? : Option Nat) (cap capPar : Nat)
    (policyRc linkRc : UInt32) (out : IO.FS.Handle) (axs : List Name := []) : IO (Option Outcome) := do
  if limit?.isSome || capPar == 0 || (← dR.get).out.size < parMinEntries then
    return some (← runSweep dR mode limit? cap policyRc linkRc out axs)
  let d ← dR.modifyGet fun d => (d, {})
  let headerOk := d.header
  let totalDecls := d.out.size
  let dropped0 := droppedAxioms d
  let dropAt := droppedAt d
  let mut kept := (runLog d).toArray
  let memoR ← IO.mkRef ({} : Search.MemoTbl)
  let zI := mkZ (kept.toList.flatMap (declNamesK ·.1))
  let capC := min cap capPar
  let .ok (cfg, st0) := initSt d capC memoR zI axs | do
    let outc := Outcome.decline (.initFailed "initSt failed")
    IO.println "STOP initial state"
    return some outc
  let nb := cfg.srcBase
  let km := keepBits st0.ts.src nb (kept ++ dropAt.map fun (_, ea, eida) => (ea, eida))
  IO.println s!"FREE {nb - (List.range nb).countP (bitGet km ·)} of {nb} source nodes theorem-only"
  let st0 := st0.freeSrc (ByteArray.mk (km.data.map (~~~ ·)))
  let n := kept.size
  let b := (n + parChunks - 1) / parChunks
  IO.println s!"PAR chunks {(n + b - 1) / b} of {b} entries"
  let t0 ← IO.monoMsNow
  let mut tasks : Array (Nat × Nat × Task ChunkOut) := #[]
  let mut faults : Array (Nat × DeclineReason) := #[]
  let mut st := st0
  let mut ai := 0
  let mut rowsAt : Array (Option RowOut) := Array.replicate n none
  let mut full : Std.HashSet Nat := {}
  let mut stripTo := 0
  for k in [0:n] do
    while h : ai < dropAt.size do
      let (c, ea, eida) := dropAt[ai]
      if c != k then break
      if (droppedAxiomFault cfg st ea eida).isSome then
        for (_, _, t) in tasks do let _ ← IO.wait t
        if let some dr := droppedAxiomFault { cfg with cap } st ea eida then faults := faults.push (k, dr)
      ai := ai + 1
    let some (e, eid) := kept[k]? | break
    if k % b == 0 then
      let mut busy ← parBusy tasks
      while parWindow ≤ busy.1 do
        if h : 0 < busy.2.length then
          let _ ← IO.waitAny busy.2 h
        else
          let r ← recheckRound cfg kept cap tasks rowsAt full
          rowsAt := r.1; full := r.2.1; tasks := r.2.2
        busy ← parBusy tasks
      IO.println s!"SPAWN {k} at {(← IO.monoMsNow) - t0} ms rss {← rssKB} kB busy {busy.1}"
      (← IO.getStdout).flush
      let mut live : Array (Nat × Nat × Task ChunkOut) := #[]
      for (k0, len, t) in tasks do
        if (← IO.hasFinished t) && t.get.2.isNone then
          let rs := t.get.1
          for h : i in [0:rs.size] do rowsAt := rowsAt.set! (k0 + i) (some rs[i])
        else live := live.push (k0, len, t)
      tasks := live
      let r := tasks.foldl (fun m (k0, _, _) => min m k0) k
      for j in [stripTo:r] do
        if rowsAt[j]?.join.any (·.ok) then kept := kept.modify j fun (e, eid) => (stripThm e, eid)
      stripTo := max stripTo r
      tasks := tasks.push (k, min b (n - k), spawnChunk cfg kept k (min b (n - k)) st)
    st := (entryRowS cfg st e eid).2.1
  for (_, ea, eida) in dropAt.extract ai dropAt.size do
    if (droppedAxiomFault cfg st ea eida).isSome then
      for (_, _, t) in tasks do let _ ← IO.wait t
      if let some dr := droppedAxiomFault { cfg with cap } st ea eida then faults := faults.push (n, dr)
  IO.println s!"SPINE {n} entries in {(← IO.monoMsNow) - t0} ms rss {← rssKB} kB"
  while !tasks.isEmpty do
    let r ← recheckRound cfg kept cap tasks rowsAt full
    rowsAt := r.1; full := r.2.1; tasks := r.2.2
  if capC < cap && (Array.range n).any fun k =>
      !full.contains k && (rowsAt[k]?.join.any fun r => !r.ok && !rowFailsBelow capC r.tr) then
    IO.println s!"PAR fuel at cap {capC}: rerun at cap {cap}"
    return none
  let mut fold := true
  let mut checked := 0
  let mut droppedDeps := dropped0
  let mut firstDecline : Option DeclineReason := none
  let mut firstReject : Option RejectReason := none
  let mut cnt : Std.HashMap String Nat := {}
  let mut fi := 0
  let mut stop := false
  out.putStrLn "#k\tkind\tname\tresult\tus\tsteps\tstore\tsrc"
  for k in [0:n] do
    if stop then break
    let some (some r) := rowsAt[k]? | break
    do
      while h : fi < faults.size do
        if faults[fi].1 > k then break
        if firstDecline.isNone then firstDecline := some faults[fi].2
        fi := fi + 1
      let some (e, eid) := kept[k]? | break
      for l0 in r.tr do
        let l := (l0.replace "@K@" (toString k)).replace "@US@" "0"
        if l.startsWith "#cnt " then cnt := bump cnt (l.drop 5).toString
        else if l.startsWith "#row " then out.putStrLn s!"{k}\t{l.drop 5}"
        else
          IO.println l
          if l.startsWith "STOP" then stop := true
      checked := checked + 1
      unless r.ok do
        fold := false
        IO.println s!"ENTRYFAIL {k} {declNamesK e}"
        let (cls, dropped') := classifyRowFailure (r.src?.getD {}) droppedDeps k e eid r.tr
        droppedDeps := dropped'
        match cls with
        | .error dr => if firstDecline.isNone then firstDecline := some dr
        | .ok rr => if firstReject.isNone then firstReject := some rr
      if stop then break
  if !stop then
    for (_, dr) in faults.extract fi faults.size do
      if firstDecline.isNone then firstDecline := some dr
  out.flush
  let isFull := checked == n
  IO.println s!"FOLD {if isFull then toString fold else "partial"}"
  IO.println s!"DONE {checked} entries in {(← IO.monoMsNow) - t0} ms rss {← rssKB} kB"
  for (kk, v) in cnt.toList do IO.println s!"COUNT {kk} {v}"
  let outcome := mkSweepOutcome mode headerOk totalDecls n none policyRc linkRc checked fold firstDecline firstReject
  return some outcome

end Sgcheck.U.Sweep
