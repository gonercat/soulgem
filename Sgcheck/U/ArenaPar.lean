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

/-- Evaluates `v` before `st` is next written in place. -/
@[noinline] def okThen (v : Bool × Tr) (st : SwSt) : (Bool × Tr) × SwSt := (v, st)

def valueTablesWithT (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (tsF : TSt) (tyI' : Nat)
    (ent : Option (Nat × Nat × Nat)) (dfOpt : Option (Thunk (Option VDefEq))) (th : Thunk Expr) : SwSt :=
  let tyT := lazyTy cfg.km st lps (valTerms e.decl).1
  let ix' : Ix := { st.ix.addEWith e th with con := st.ix.con.insert nm { uvars := lps.length, type := .bvar 0 } }
  let lz' : Lazy := st.lz.insert nm (lps.length, tyT)
  let sn' : Snap ix'.con ix'.dv lz' := (st.sn.addK e th).insVal nm _ _
  let env' := envOf cfg.base ix'.con ix'.dv lz' sn'
  match st with
  | ⟨_, _, sp, _, rs, rsF, hF, Erev, kenv, shapes, cty, defs, rules, etas, projs, dfsV, _, _, rulesV, etasV, fams, litIn, litPend, natIn, rclP, rcl, rclOK, litOn, chr⟩ =>
    let dfs' := match dfOpt with | some th => dfsV.insert nm th | none => dfsV
    ⟨tsF, ix', sp, env', rs, rsF, hF, Erev, kenv, shapes, cty.insert nm (lps.length, tyI'), insOpt defs nm ent,
      rules, etas, projs, dfs', lz', sn', rulesV, etasV, fams, litIn, litPend, natIn, rclP, rcl, rclOK, litOn, chr⟩

def valueCommitT (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (th : Thunk Expr) : SwSt :=
  let s := valueTablesWithT cfg st e nm lps ts3 tyI' none none th
  { s with fams := certNow cfg s nm }

theorem valueCommitT_eq {cfg : Cfg} {st : SwSt} {e : KDecl} {nm : Name} {lps : List Name} {ts3 : TSt} {tyI' : Nat}
    {th : Thunk Expr} (h : th.get = kValE e) :
    valueCommitT cfg st e nm lps ts3 tyI' th = valueCommit cfg st e nm lps ts3 tyI' none := by
  have hp : th = Thunk.pure (kValE e) := Thunk.ext' h
  subst hp; rfl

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
  let (mark, tyR, ts1) := tyRunWithMark cfg.km.prof mark e.decl tcx tyS ts0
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

def _root_.Sgcheck.U.TCx.withCap (tcx : TCx) (c : Nat) : TCx := { tcx with u := { tcx.u with cap := c } }

def valueRowOkV (cfg : Cfg) (capV : Nat) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name)
    (tyS valS : Nat) : Bool × Tr :=
  let okS := valSpecS st.ts.src spP e.decl nm tyS valS && namesAbsentB st.ix cfg.base [nm]
  let tcx := st.tcxV cfg lps
  match tyRunK cfg.km.prof e.decl tcx tyS st.ts with
  | (.error _, _) => (false, #[])
  | (.ok tyI, ts1) =>
    match valRun cfg.km.prof (tcx.withCap capV) valS tyI ts1 with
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

/-- The images of the row's type and, for a definition, its value, translated without a typing check; `none` when one
has a `let` or a projection. -/
def imgTM (kp : Soulgem.Spec.KProfile) (tcx : TCx) (d : Declaration) (tyS valS : Nat) :
    TM (Option (Nat × Option Nat)) := do
  match ← TM.trP kp tcx M.depth tyS with
  | none => return none
  | some ty =>
    match d with
    | .defnDecl _ =>
      match ← TM.trP kp tcx M.depth valS with
      | none => return none
      | some v => return some (ty, some v)
    | _ => return some (ty, none)

/-- `imgTM`'s run: the images and the state holding them, the state without the partial images, or a failure. -/
inductive ImgRun where
  | img (r : Nat × Option Nat) (ts : TSt)
  | slow (ts : TSt)
  | bad (ts : TSt)

/-- Takes `mark` and `src` out of `ts` before the run, so the run owns the store. -/
@[noinline] def imgTMWith (kp : Soulgem.Spec.KProfile) (mark : Nat) (src : SStore) (tcx : TCx) (d : Declaration)
    (tyS valS : Nat) (ts : TSt) : Nat × SStore × Except String (Option (Nat × Option Nat)) × TSt :=
  (mark, src, runTM (fresh ts) (imgTM kp tcx d tyS valS))

def imgRun (cfg : Cfg) (tcx : TCx) (d : Declaration) (tyS valS : Nat) (ts : TSt) : ImgRun :=
  match imgTMWith cfg.km.prof ts.u.s.size ts.src tcx d tyS valS ts with
  | (_, src, .ok (some r), ts1) => .img r { fresh ts1 with src }
  | (mark, src, .ok none, ts1) =>
    match runTM ts1 (TM.u (M.compactTo mark #[])) with
    | (.ok _, ts2) => .slow { u := ts2.u, src }
    | (.error _, ts2) => .bad ts2
  | (_, _, .error _, ts1) => .bad ts1

def imgCommit (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (valS : Nat) (r : Nat × Option Nat)
    (ts3 : TSt) : SwSt :=
  match e.decl with
  | .thmDecl _ =>
    let th := thmThunk ts3.src.nodes valS
    valueCommitT cfg st e nm lps ts3 r.1 th
  | _ => valueCommit cfg st e nm lps ts3 r.1 r.2

structure RowOut where
  ok : Bool
  tr : Tr
  src? : Option SStore

/-- The trace of a row whose failure changes later states: `runSweep` repeats the run. -/
def redoTr : Tr := #["#redo"]

def RowOut.redo (r : RowOut) : Bool := !r.ok && r.tr.contains "#redo"

/-- The checks of a row whose images `r` are in `ts3`: the checked translation yields the same ids. -/
def imgOk (cfg : Cfg) (capV : Nat) (st : SwSt) (ts3 : TSt) (r : Nat × Option Nat) (e : KDecl) (spP : SpS) (nm : Name)
    (lps : List Name) (tyS valS : Nat) : Bool × Tr :=
  let okS := valSpecS ts3.src spP e.decl nm tyS valS && namesAbsentB st.ix cfg.base [nm]
  let tcx := st.tcxV cfg lps
  match tyRunK cfg.km.prof e.decl tcx tyS ts3 with
  | (.error _, _) => (false, redoTr)
  | (.ok tyI, ts1) =>
    let (valR, ts2) := if axRowB cfg e nm tyS valS then (.ok tyI, ts1) else
      valRun cfg.km.prof (tcx.withCap capV) valS tyI ts1
    let okV := match valR, r.2 with | .ok vi, some v => vi == v | .ok _, none => true | .error _, _ => false
    let ok := okS && tyI == r.1 && okV
    (ok, if ok || (tyI == r.1 && e.decl matches .thmDecl _) then
        bumpT #[] s!"{kindOf e.decl}-{if valR matches .ok _ then "pass" else "fail"}" ++ #[valRowLine e nm valR ts2]
      else redoTr)

/-- `entryRowT`'s state after a value row; the row's checks run in `valueRowV`. -/
def valueRowS : ValueRowFn := fun cfg st e spP nm lps tyS valS =>
  let tcx := st.tcxV cfg lps
  let ts0 := st.ts
  let st0 : SwSt := { st with ts := TSt.blank }
  match imgRun cfg tcx e.decl tyS valS ts0 with
  | .img r ts3 => (true, imgCommit cfg st0 e nm lps valS r ts3, #[])
  | .slow ts3 =>
    match e.decl with
    | .thmDecl _ => thmRowS cfg { st0 with ts := ts3 } e spP nm lps tyS valS
    | _ => valueRow cfg { st0 with ts := ts3 } e spP nm lps tyS valS
  | .bad ts3 => (false, { st0 with ts := ts3 }, redoTr)

/-- A value row with a theorem's value checked at the cap `capV`. -/
def valueRowV (capV : Nat) : ValueRowFn := fun cfg st e spP nm lps tyS valS =>
  let tcx := st.tcxV cfg lps
  let ts0 := st.ts
  let st0 : SwSt := { st with ts := TSt.blank }
  match imgRun cfg tcx e.decl tyS valS ts0 with
  | .img r ts3 =>
    let (v, st3) := okThen (imgOk cfg capV st0 ts3 r e spP nm lps tyS valS) { st0 with ts := ts3 }
    (v.1, imgCommit cfg st3 e nm lps valS r st3.ts, v.2)
  | .slow ts3 =>
    match e.decl with
    | .thmDecl _ => thmRowV cfg capV { st0 with ts := ts3 } e spP nm lps tyS valS
    | _ => valueRow cfg { st0 with ts := ts3 } e spP nm lps tyS valS
  | .bad ts3 => (false, { st0 with ts := ts3 }, redoTr)

def valueRowT : ValueRowFn := fun cfg => valueRowV cfg.cap cfg

def entryRowT (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : Bool × SwSt × Tr := entryRowWith valueRowT cfg st e eid
def entryRowS (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : Bool × SwSt × Tr := entryRowWith valueRowS cfg st e eid

def entryRowV (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) :
    Bool × SwSt × Tr :=
  entryRowWith (valueRowV (capOf cfg st e eid)) cfg st e eid

def chunkRows (cfg : Cfg) (xs : Array (KDecl × Array Nat)) : Nat → Nat → SwSt → Array RowOut → Array RowOut
  | _, 0, _, out => out
  | k, n + 1, st, out =>
    match xs[k]? with
    | none => out
    | some (e, eid) =>
      let (ok, st', tr) := entryRowT cfg st e eid
      chunkRows cfg xs (k + 1) n st' (out.push { ok, tr, src? := if ok then none else some st'.ts.src })

def valueCapOut (c : Nat) (e : KDecl) (tr : Tr) : Bool :=
  e.decl matches .thmDecl _ && tr.any fun l => (rowResult? e l).any fun (res, steps) =>
    res.startsWith "fail:" && !res.startsWith "fail:type " && (res == "fail:fuel" || c ≤ steps)

/-- `chunkRows` stopped before its first row whose theorem value ran out of `cfg.cap`; returns that row's index. -/
def chunkRowsSus (cfg : Cfg) (xs : Array (KDecl × Array Nat)) :
    Nat → Nat → SwSt → Array RowOut → Array RowOut × Option Nat
  | _, 0, _, out => (out, none)
  | k, n + 1, st, out =>
    match xs[k]? with
    | none => (out, none)
    | some (e, eid) =>
      let (ok, st', tr) := entryRowT cfg st e eid
      if !ok && valueCapOut cfg.cap e tr then (out, some k)
      else chunkRowsSus cfg xs (k + 1) n st' (out.push { ok, tr, src? := if ok then none else some st'.ts.src })

def refold (cfg : Cfg) (xs : Array (KDecl × Array Nat)) : Nat → Nat → SwSt → SwSt
  | _, 0, st => st
  | k, n + 1, st =>
    match xs[k]? with
    | none => st
    | some (e, eid) => refold cfg xs (k + 1) n (entryRowS cfg st e eid).2.1

def rowFailsBelow (c : Nat) (e : KDecl) (tr : Tr) : Bool :=
  (e.decl matches .thmDecl _ | .defnDecl _ | .opaqueDecl _) && tr.any fun l => (rowResult? e l).any fun (res, steps) =>
    res.startsWith "fail:" && !(res == "fail:fuel" || res == "fail:type fuel") && steps < c

@[inline] def bitGet (m : ByteArray) (i : Nat) : Bool := (m.get! (i / 8) >>> (i % 8).toUInt8) &&& 1 == 1
@[inline] def bitSet (m : ByteArray) (i : Nat) : ByteArray := m.set! (i / 8) (m.get! (i / 8) ||| ((1 : UInt8) <<< (i % 8).toUInt8))
@[inline] def bitClr (m : ByteArray) (i : Nat) : ByteArray := m.set! (i / 8) (m.get! (i / 8) &&& ~~~((1 : UInt8) <<< (i % 8).toUInt8))

/-- The output fold over rows `0..cur-1`; stdout lines are held until the run is known not to rerun. -/
structure Fold where
  cur : Nat := 0
  fi : Nat := 0
  stop : Bool := false
  halt : Bool := false
  checked : Nat := 0
  fold : Bool := true
  dropped : Std.HashSet Name
  firstDecline : Option DeclineReason := none
  firstReject : Option RejectReason := none
  cnt : Std.HashMap String Nat := {}
  lines : Array String := #[]

def countBits (m : ByteArray) (n : Nat) : Nat := Nat.fold n (fun i _ c => if bitGet m i then c + 1 else c) 0

theorem countBits_eq (m : ByteArray) (n : Nat) : countBits m n = (List.range n).countP (bitGet m ·) := by
  induction n with
  | zero => simp only [countBits, Nat.fold_zero, List.range_zero, List.countP_nil]
  | succ n ih =>
    simp only [countBits, Nat.fold_succ] at ih ⊢
    rw [ih, List.range_succ, List.countP_append]
    by_cases h : bitGet m n <;> simp [h]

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

end Sgcheck.U.Sweep
