import Sgcheck.U.Sweep
import Sgcheck.U.SweepTab
import Sgcheck.U.TabClosed

/-! # The sweep as a pure fold

The claim is a fold over the kept log, not an IO loop: `SwSt` is `Sweep.run`'s locals, each row a pure function of the
state that returns a verdict, the next state and a trace (printed by the shell). A row that fails keeps the walk going
(every refusal is counted); the claim needs every verdict true. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-- Trace lines; a line `#cnt KEY` is a counter bump. -/
abbrev Tr := Array String

structure Cfg where
  base : VEnv
  cap : Nat
  /-- the id of `String`'s type in the store -/
  strTP : Nat
  /-- the store's source size at the walk's start: a row's derived source nodes are dropped after it -/
  srcBase : Nat
  /-- the search memo of the family certification (speed only: a memo never changes an answer) -/
  memoR : IO.Ref Search.MemoTbl
  /-- the log's declared names (`mkZ`), read by `stepNestedT` -/
  zI : NT Unit

/-- `Sweep.run`'s locals. -/
structure SwSt where
  ts : TSt
  ix : Ix
  sp : SpS
  env : VEnv
  rs : List RBlock
  Erev : List KDecl
  kenv : Search.KEnv
  shapes : Std.HashMap Name Search.RecShape
  cty : Std.HashMap Name (Nat × Nat)
  defs : Std.HashMap Name (Nat × Nat × Nat)
  rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))
  etas : Std.HashMap Name (Nat × Nat × Nat)
  projs : Std.HashMap Name (Nat × Array (Option Nat))
  dfsV : Std.HashMap Name (Thunk (Option VDefEq))
  lz : Lazy
  rulesV : Std.HashMap Name (Array VDefEq)
  etasV : Std.HashMap Name VDefEq
  fams : List NatOps.NumFam
  litIn : Std.HashSet String
  litPend : Array String
  natIn : Bool
  /-- Every record of `rs` passed `recClB` (its iota rules and projection functions are closed), so the value
  rows' translation may lower nodes with projections (`TCx.cl`, `TOK.cl`) -/
  rcl : Bool
  /-- `rcl`'s meaning, carried with the state so each step that extends `rs` proves it where it acts -/
  rclOK : rcl = true → ∀ r ∈ rs, recClB r = true
  /-- a literal-bearing entry has been reached (the IO shell's `litStart.isSome`): the template-free stage check runs -/
  litOn : Bool

/-- Extending the records keeps `rclOK` when the flag also takes the new records' check. -/
theorem rclOK_append {rs xs : List RBlock} {a : Bool} (h : a = true → ∀ r ∈ rs, recClB r = true) :
    (a && xs.all recClB) = true → ∀ r ∈ rs ++ xs, recClB r = true := by
  intro hb r hr
  rw [Bool.and_eq_true] at hb
  rcases List.mem_append.1 hr with hr | hr
  · exact h hb.1 r hr
  · exact List.all_eq_true.1 hb.2 r hr

theorem coreRecK_eq (d : Declaration) (rs : List RBlock) : coreRecK d rs = rs ++ coreRecK d [] := by
  unfold coreRecK; split <;> simp

def SwSt.famL (st : SwSt) : List NatOps.NumFam := if st.natIn then NatOps.NumFam.lit :: st.fams else st.fams

/-- The checker's view of the state's tables. -/
def SwSt.cx (st : SwSt) (cfg : Cfg) : Cx :=
  cxOf st.cty st.defs st.rules st.etas st.kenv st.shapes st.famL cfg.cap st.projs

def bumpT (tr : Tr) (key : String) : Tr := tr.push s!"#cnt {key}"

/-- A value row's parts. -/
def valParts (e : KDecl) (eid : Array Nat) : Option (Name × List Name × Nat × Nat) :=
  match e.decl, eid[0]?, eid[1]? with
  | .defnDecl v, some ti, some vi => some (v.name, v.levelParams, ti, vi)
  | .thmDecl v, some ti, some vi => some (v.name, v.levelParams, ti, vi)
  | .opaqueDecl v, some ti, some vi => some (v.name, v.levelParams, ti, vi)
  | _, _, _ => none

/-- A definition's, theorem's or opaque's stated type and value. -/
def valTerms (d : Declaration) : Expr × Expr :=
  match d with
  | .defnDecl v => (v.type, v.value) | .thmDecl v => (v.type, v.value) | .opaqueDecl v => (v.type, v.value)
  | _ => (default, default)

/-- The lazy exact type of a definition: `TrK`'s image of its stated type, read by `trF` from the tables as they are
before the row (a thunk keeps the environment it was made in). -/
def lazyTy (st : SwSt) (lps : List Name) (tyE : Expr) : Thunk (Option VExpr) :=
  let (lk, kvk, envk, rsk) := (st.ix.look, st.ix.kv, st.env, st.rs)
  -- `shareCommon'` (the identity): a forced type is kept for the rest of the run; see `rulesVAdd`
  Thunk.mk fun _ => ShareCommon.shareCommon' (trF lk kvk (typeOfEnvV kvk.small envk) rsk lps linkFuel [] tyE)

/-- The equations the search is offered, by name: ι rules (`_rule`/`_iota` by position), η rules, definitions and literals. -/
def SwSt.dsNow (st : SwSt) : Name → Option VDefEq := fun c => match c with
  | .num (.str r "_rule") i | .num (.str r "_iota") i => (st.rulesV.getD r #[])[i]?
  | .str k "_eta" => st.etasV[k]?
  | _ => (st.dfsV[c]?).bind (·.get)

/-- The environment the family certification runs in: the sweep's constants (the only thing the
certification reads of its environment) with the equations it is offered, so that `Conv.Sound` holds of its search by
construction and the certified families' facts are those of this environment, which every chain environment extends. -/
def certEnv (cfg : Cfg) (st : SwSt) : VEnv :=
  { st.env with defeqs := fun df => cfg.base.defeqs df ∨ ∃ c, st.dsNow c = some df }

/-- The search context over the tables as they now are, and the conversion the certification runs. -/
def certConv (cfg : Cfg) (st : SwSt) : NatOps.Conv :=
  let (ixc, lzc) := (st.ix, st.lz)
  let cxS : Search.Ctx :=
    { Search.replayCtx st.kenv st.dsNow
        (fun c => match lzc.find? c with | some (u, th) => (th.get).map fun ty => ⟨u, ty⟩ | none => ixc.con.find? c)
        (fun c => st.shapes[c]?) with
      fams := [], etaMajor := true, kRed := true, cmpEta := true, majEta := true, whnfMaj := true,
      majDep := true, whnfMemo := true, pirrFirst := true, cycleCut := true, failMemo := true, okMemo := true,
      o2 := true, memoRef := some cfg.memoR }
  let c0 := Search.ctxConv cxS
  { c0 with
    cap := 10000, fams := [], holes := NatOps.fuelDivModHoles, bitsHoles := NatOps.fuelBitsHoles
    gcdHoles := NatOps.fuelGcdHoles }

/-- The family certification after a definition `nm` joins. -/
def certNow (cfg : Cfg) (st : SwSt) (nm : Name) : List NatOps.NumFam :=
  NatOps.certifyFams (certEnv cfg st) (certConv cfg st) st.fams nm

/-- A refused type or value row: the scratch nodes are dropped and the constant stays out. -/
def dropScratch (cfg : Cfg) (ts : TSt) (mark : Nat) (roots : Array Nat) : Option (Array Nat × TSt) :=
  match runTM ts (TM.u (M.compactTo mark roots)) with
  | (.ok rs, ts1) => some (rs, ts1.truncSrc cfg.srcBase)
  | (.error _, _) => none

/-- The tables after a value row whose runs passed (`vI` is the kept value image of a passing definition): the
constant's type id, a definition's equation, the lazy exact type, the families certified over the new tables. -/
def insOpt (defs : Std.HashMap Name (Nat × Nat × Nat)) (nm : Name) : Option (Nat × Nat × Nat) → Std.HashMap Name (Nat × Nat × Nat)
  | none => defs
  | some w => defs.insert nm w

/-- The tables once the row's state is `tsF`: the constant's type id, the optional equation, the definition's thunk, the
index's constant (the store's own term), the lazy exact type, the log. -/
def valueTablesWith (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (tsF : TSt) (tyI' : Nat)
    (ent : Option (Nat × Nat × Nat)) (dfs' : Std.HashMap Name (Thunk (Option VDefEq))) : SwSt :=
  let tyT := lazyTy st lps (valTerms e.decl).1
  let ix' := { st.ix.addE e with con := st.ix.con.insert nm { uvars := lps.length, type := tsF.u.s.tm tyI' } }
  let lz' := st.lz.insert nm (lps.length, tyT)
  { st with ts := tsF, cty := st.cty.insert nm (lps.length, tyI'), defs := insOpt st.defs nm ent, dfsV := dfs', ix := ix', lz := lz', env := withLazy (reix cfg.base ix'.con cfg.base) lz', Erev := e :: st.Erev }

/-- A definition's equation, built on demand. The closure holds only the prefix's tables it reads (`lk`, `kvk`, `envk`,
`rsk`), never the walk's state: a closure over `st` kept every earlier state's source store alive, so each store write
copied it (2x on Init's first 3000 entries). -/
def dfThunk (lk : Name → Option (List Name × Expr)) (kvk : RecView) (envk : VEnv) (rsk : List RBlock) (nm : Name)
    (lps : List Name) (tyT : Thunk (Option VExpr)) (valE : Expr) : Thunk (Option VDefEq) :=
  -- `shareCommon'` (the identity): a forced equation is kept for the rest of the run, so it is shared; see
  -- `rulesVAdd`
  Thunk.mk fun _ => ShareCommon.shareCommon'
    (match tyT.get, trF lk kvk (typeOfEnvV kvk.small envk) rsk lps linkFuel [] valE with
    | some ty, some x => some ⟨lps.length, .const nm (ownLevels lps.length), x, ty⟩
    | _, _ => none)

def valueTables (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (vI : Option Nat) : SwSt :=
  let (tyE, valE) := valTerms e.decl
  let tyT := lazyTy st lps tyE
  match vI with
  | none => valueTablesWith cfg st e nm lps ts3 tyI' none st.dfsV
  | some v =>
    match runTM ts3 (TM.u (M.ofV (.const nm (ownLevels lps.length)))) with
    | (.ok lhs, ts4) =>
      valueTablesWith cfg st e nm lps ts4 tyI' (some (lps.length, lhs, v)) (st.dfsV.insert nm (dfThunk st.ix.look st.ix.kv st.env st.rs nm lps tyT valE))
    | (.error _, _) => valueTablesWith cfg st e nm lps ts3 tyI' none st.dfsV

/-- The tables after a value row: `valueTables`, the families certified over them. -/
def valueCommit (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (vI : Option Nat) : SwSt :=
  let s := valueTables cfg st e nm lps ts3 tyI' vI
  { s with fams := certNow cfg s nm }

/-- The tables after a row do not read the state's translation state (it is replaced by the row's). -/
theorem valueCommit_ts (cfg : Cfg) (st : SwSt) (t : TSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (vI : Option Nat) : valueCommit cfg { st with ts := t } e nm lps ts3 tyI' vI = valueCommit cfg st e nm lps ts3 tyI' vI := rfl

/-- A value row's TSV line (after `k`): the run's verdict, step count, store and source sizes. -/
def valRowLine (e : KDecl) (nm : Name) (valR : Except String Nat) (ts2 : TSt) : String :=
  s!"#row {kindOf e.decl}\t{nm}\t{match valR with | .ok _ => "pass" | .error m => s!"fail:{m}"}\t@US@\t{ts2.u.steps}\t{ts2.u.s.size}\t{ts2.src.size}"

/-- The empty translation state: what a failed compaction leaves in the row's result (the row's verdict is false and the
sweep stops). -/
def TSt.blank : TSt := { u := {}, src := {} }

/-- A value row after its value run: the compaction to the row's start (`mark`) keeping the type image and a definition's
value image, the tables, the verdict. `st` carries no translation state (`TSt.blank`): the row's stores have one owner
while they are written, so the compaction's `truncate` and the runs write in place (a second reference to the source
store would make each write copy its ids). The row's TSV line is built
before the compaction consumes `ts2`. -/
def valueTail (cfg : Cfg) (st : SwSt) (mark : Nat) (e : KDecl) (nm : Name) (lps : List Name) (okS : Bool) (tyI : Nat)
    (valR : Except String Nat) (ts2 : TSt) : Bool × SwSt × Tr :=
  let keepV := match e.decl with | .defnDecl _ => true | _ => false
  let roots := match valR, keepV with | .ok vi, true => #[tyI, vi] | _, _ => #[tyI]
  let line := valRowLine e nm valR ts2
  match dropScratch cfg ts2 mark roots with
  | none => (false, st, #["STOP compaction"])
  | some (rs', ts3) =>
    let vI : Option Nat := match valR, keepV with | .ok _, true => some rs'[1]! | _, _ => none
    (okS && valR matches .ok _, valueCommit cfg st e nm lps ts3 rs'[0]! vI,
      bumpT #[] s!"{kindOf e.decl}-{if valR matches .ok _ then "pass" else "fail"}" ++ #[line])

/-- The translation context of a value row. -/
def SwSt.tcx (st : SwSt) (cfg : Cfg) (lps : List Name) : TCx :=
  { look := st.ix.look, kv := st.ix.kv, env := st.env, recs := st.rs, Us := lps, natRec := st.natIn, u := st.cx cfg }

/-- A value row's translation context: `cl` from the records' check. -/
def SwSt.tcxV (st : SwSt) (cfg : Cfg) (lps : List Name) : TCx := { st.tcx cfg lps with cl := st.rcl }

/-- A definition, theorem or opaque row. `spP` is the log's Spec state before the row's declaration. The verdict is
true when the Spec checks, the type's and the value's runs all pass. The translation state is taken out of `st` before
the runs (see `valueTail`). -/
def valueRow (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name) (tyS valS : Nat) :
    Bool × SwSt × Tr :=
  let okS := valSpecS st.ts.src spP e.decl nm tyS valS && namesAbsentB st.ix cfg.base [nm]
  let mark := st.ts.u.s.size
  let tcx := st.tcxV cfg lps
  let ts0 := st.ts
  let st0 : SwSt := { st with ts := TSt.blank }
  match tyRun tcx tyS ts0 with
  | (.error m, ts1) =>
    let line := s!"#row {kindOf e.decl}\t{nm}\tfail:type {m}\t0\t{ts1.u.steps}\t{ts1.u.s.size}\t{ts1.src.size}"
    match dropScratch cfg ts1 mark #[] with
    | some (_, ts2) => (false, { st0 with ts := ts2 }, bumpT #[] "type-refused" ++ #[line])
    | none => (false, st0, #["STOP compaction"])
  | (.ok tyI, ts1) =>
    match valRun tcx valS tyI ts1 with
    | (valR, ts2) => valueTail cfg st0 mark e nm lps okS tyI valR ts2

/-! ## A declaration's string literals over the source store

`declLits` (Spec_K) walks a term as a tree; a theorem's value can be exponentially large as a tree. For a definition, theorem or
opaque the sweep walks the decoder's store instead, each node once (the visited set is keyed by node id, so no
reasoning rests on `Expr`'s native `BEq`); other declarations are small and use `declLits` itself. -/

/-- The literals under node `i`, each node once; `fuel` bounds the depth (a child's id is below its parent's). -/
def litsId (s : SStore) : Nat → Nat → Std.HashSet Nat × Array String → Std.HashSet Nat × Array String
  | 0, _, st => st
  | fuel + 1, i, st =>
    if st.1.contains i then st else
    let st : Std.HashSet Nat × Array String := (st.1.insert i, st.2)
    match s.nodes[i]? with
    | some (.lit (.strVal x)) => (st.1, st.2.push x)
    | some (.app f a) => litsId s fuel a (litsId s fuel f st)
    | some (.lam _ t b _) | some (.pi _ t b _) => litsId s fuel b (litsId s fuel t st)
    | some (.letE _ t w b _) => litsId s fuel b (litsId s fuel w (litsId s fuel t st))
    | some (.proj _ _ e) => litsId s fuel e st
    | _ => st

/-- The string literals of a declaration: a value declaration's type and value by their store ids, anything else by Spec_K's
`declLits`. -/
def declLitsS (s : SStore) (d : Declaration) (eid : Array Nat) : List String :=
  match d, eid[0]?, eid[1]? with
  | .defnDecl _, some a, some b | .thmDecl _, some a, some b | .opaqueDecl _, some a, some b =>
    (litsId s (b + 1) b (litsId s (a + 1) a ({}, #[]))).2.toList.eraseDups
  | _, _, _ => declLits d

end Sgcheck.U.Sweep
