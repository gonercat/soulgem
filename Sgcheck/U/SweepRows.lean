import Sgcheck.U.TabClosed
import Sgcheck.U.SweepCore
import Sgcheck.U.NestedExtra
import Sgcheck.U.NestedUserB

/-! # The block and core rows as pure functions

Each row is a pure function of the sweep's state `SwSt`: the verdict, the next state and a trace. A trace line is
printed by the shell as is; `#cnt KEY` bumps a counter; `#row ...` is a TSV row (the shell prefixes `k`, replaces
`@US@` by the entry's microseconds); `@K@` is the entry's index. A refused row keeps the declaration out of the tables
(`ix`, `env`, `rs`, `Erev` stay) and the walk goes on, as the value row does.

The generated declarations of a block are asked of U through `uOracle` (the oracle `checkWFU` uses), so its questions
carry `Oracle.Sound` and no scratch nodes. -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-- The checker's tables with a block's local overrides (constant types, recursor shapes, ι and η tables). -/
def SwSt.cxL (st : SwSt) (cfg : Cfg) (cty : Std.HashMap Name (Nat × Nat)) (shapes : Std.HashMap Name Search.RecShape)
    (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))) (etas : Std.HashMap Name (Nat × Nat × Nat)) : Cx :=
  cxOf cty st.defs rules etas st.kenv shapes st.famL cfg.cap st.projs

/-- The translation context with the checker tables replaced. -/
def _root_.Sgcheck.U.TCx.withU (t : TCx) (u : Cx) : TCx := { t with u := u }

/-- U's table entries for constants: their types interned. -/
def addTyAll (ts : TSt) (cty : Std.HashMap Name (Nat × Nat)) (cs : List (Name × VConstant)) :
    TSt × Std.HashMap Name (Nat × Nat) :=
  cs.foldl (fun (p : TSt × Std.HashMap Name (Nat × Nat)) c => addTyTS p.1 p.2 c.1 c.2) (ts, cty)

/-- One stated term of `trFold`. -/
def trStep (srcBase : Nat) (key tag : String) (p : Bool × TSt × Tr) (it : Name × TCx × Expr) : Bool × TSt × Tr :=
  let (b, ts1) := trStated p.2.1 srcBase it.2.1 it.2.2
  (p.1 && b, ts1, (bumpT p.2.2 s!"{key}-{b}") ++ (if b then #[] else #[s!"{tag} refused {it.1} at @K@"]))

/-- Each stated term translated and checked by `TM.tr` (`trStated`); a refusal is named in the trace. -/
def trFold (srcBase : Nat) (key tag : String) (items : List (Name × TCx × Expr)) (ts : TSt) : Bool × TSt × Tr :=
  items.foldl (trStep srcBase key tag) (true, ts, #[])

/-- An ι rule's table slot: its store ids when it translates and passes `detB` in the environment that holds its
constants, else `none` (the slot is kept, since `iotaName` indexes rules by position). -/
def ruleSlotP (envR : VEnv) (dq : VDefEq) (l r : Except String Nat) : Option (Nat × Nat × Nat) × Tr :=
  match l, r with
  | .ok l, .ok r =>
    if detB envR dq then (some (dq.uvars, l, r), #[]) else (none, #[s!"DETFAIL {vhead (lamBody dq.lhs)}"])
  | _, _ => (none, #[s!"RULESLOT {vhead (lamBody dq.lhs)}: no translation"])

/-- A rule's two sides interned. -/
def internPair (ts : TSt) (dq : VDefEq) : Except String Nat × Except String Nat × TSt :=
  let (l, ts1) := runTM ts (TM.u (M.ofV dq.lhs))
  let (r, ts2) := runTM ts1 (TM.u (M.ofV dq.rhs))
  (l, r, ts2)

/-! ## The pre-step and the core row -/

/-- Every entry's start: the search's environment, Spec's log state and the recursor shapes take the entry. -/
def preRow (st : SwSt) (e : KDecl) : SwSt :=
  { st with kenv := st.kenv.addDecl e, sp := st.sp.add e,
            shapes := (Search.recShapes e).foldl (fun m p => m.insert p.1 p.2) st.shapes }

/-- A core entry's tables before its typed images: its constants of `base` in U's table, the index and records with the entry. -/
def coreStA (cfg : Cfg) (st : SwSt) (e : KDecl) : SwSt :=
  let (tsA, ctyA) := addTyAll st.ts st.cty ((declNamesK e).filterMap fun nm => (cfg.base.constants nm).map (nm, ·))
  { st with ix := st.ix.addCore e, rs := coreRecK e.decl st.rs, Erev := e :: st.Erev, ts := tsA, cty := ctyA,rcl := st.rcl && (coreRecK e.decl []).all recClB,rclOK := fun hb => by rw [coreRecK_eq]; exact rclOK_append st.rclOK hb }

/-- `CoreMatches`' typed images: each stated type at the entry's prefix, with the entry's own constants in U's table. -/
def coreItems (cfg : Cfg) (st : SwSt) (e : KDecl) : List (Name × TCx × Expr) :=
  (declConsts e.decl).map fun (cn, cl, ce) => (cn, st.tcx cfg cl |>.withU ((coreStA cfg st e).cx cfg), ce)

/-- A core entry (`coreLikeB`): the Spec checks, the entry's constants into U's table, and `CoreMatches`' typed images
(each stated type through `TM.tr` at the entry's prefix, the entry's own constants in U's table). `spP` is the log's
Spec state before the entry. -/
def coreRow (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) : Bool × SwSt × Tr :=
  let okS := coreSpecB linkFuel st.ix spP st.env st.rs cfg.base e
  let st1 := coreStA cfg st e
  let (okT, tsB, trT) := trFold cfg.srcBase "core-typed" "CORETYPED" (coreItems cfg st e) st1.ts
  let tr := (bumpT (bumpT #[] s!"spec-core-{okS}") "core") ++ (if okS then #[] else #[s!"SPECFAIL core {declNamesK e} at @K@"]) ++ trT
  (okS && okT, { st1 with ts := tsB }, tr)

/-! ## `LetTyped`'s typed images and a block's generated declarations -/

/-- `LetTyped`'s first clause's items: each let-containing member type at the prefix's environment. -/
def letItems1 (cfg : Cfg) (st : SwSt) (lps : List Name) (ts : List InductiveType) : List (Name × TCx × Expr) :=
  ts.filterMap fun t => if hasLet t.type then some (t.name, st.tcx cfg lps, t.type) else none

/-- The translation context of the constructors' images: `b.withTypes env` with the block's types in U's table. -/
def letTcxC (cfg : Cfg) (st : SwSt) (lps : List Name) (envC : VEnv) (ctyA : Std.HashMap Name (Nat × Nat)) : TCx :=
  { st.tcx cfg lps with env := envC, u := st.cxL cfg ctyA st.shapes st.rules st.etas }

/-- `LetTyped`'s second clause's items: each let-containing constructor type. -/
def letItems2 (tcxC : TCx) (ts : List InductiveType) : List (Name × TCx × Expr) :=
  ts.flatMap fun t => t.ctors.filterMap fun c => if hasLet c.type then some (c.name, tcxC, c.type) else none

/-- `LetTyped`'s typed images: each let-containing stated type through `TM.tr`; member types at the prefix's
environment, constructor types at `b.withTypes env` with the block's types in U's table. -/
def letPhase (cfg : Cfg) (st : SwSt) (lps : List Name) (ts : List InductiveType) (b : SBlock) : Bool × TSt × Tr :=
  if ts.any (fun t => hasLet t.type || t.ctors.any fun c => hasLet c.type) then
    let (ok1, ts1, tr1) := trFold cfg.srcBase "let-typed" "LETTYPED" (letItems1 cfg st lps ts) st.ts
    match b.withTypes st.env with
    | some envC =>
      let (tsA, ctyA) := addTyAll ts1 st.cty (typeConsts b)
      let (ok2, ts2, tr2) := trFold cfg.srcBase "let-typed" "LETTYPED" (letItems2 (letTcxC cfg st lps envC ctyA) ts) tsA
      (ok1 && ok2, ts2, tr1 ++ tr2)
    | none => (ok1, ts1, tr1)
  else (true, st.ts, #[])

/-- A generated constant typed at its stage by U: its type is a type. -/
def genConstOk (ts : TSt) (pcx : Cx) (ci : VConstant) : Bool :=
  (uOracle pcx (fresh ts).u ci.uvars).isType [] ci.type

/-- A generated rule typed at its stage by U: both sides have the rule's type. -/
def genRuleOk (ts : TSt) (pcx : Cx) (dq : VDefEq) : Bool :=
  let o := uOracle pcx (fresh ts).u dq.uvars
  o.hasType [] dq.lhs dq.type && o.hasType [] dq.rhs dq.type

/-- The block-local state of the generated declarations' checks. -/
structure GenSt where
  ts : TSt
  cty : Std.HashMap Name (Nat × Nat)
  ok : Bool
  tr : Tr

/-- One generated constant: typed in the tables before it, then declared (its type interned). -/
def genConstStep (cfg : Cfg) (st : SwSt) (shapes : Std.HashMap Name Search.RecShape) (kind : String) (g : GenSt)
    (c : Name × VConstant) : GenSt :=
  let okI := genConstOk g.ts (st.cxL cfg g.cty shapes st.rules st.etas) c.2
  let (ts', cty') := addTyTS g.ts g.cty c.1 c.2
  { ts := ts', cty := cty', ok := g.ok && okI,
    tr := bumpT g.tr s!"gen-{kind}-{if okI then "pass" else "fail"}" ++ (if okI then #[] else #[s!"GENFAIL {kind} {c.1} at @K@"]) }

/-- Generated constants one at a time, each typed in the tables before it and then declared (its type interned). -/
def genConsts (cfg : Cfg) (st : SwSt) (shapes : Std.HashMap Name Search.RecShape) (kind : String) (g : GenSt)
    (cs : List (Name × VConstant)) : GenSt :=
  cs.foldl (genConstStep cfg st shapes kind) g

/-- One generated rule, typed at the fixed table. -/
def genRuleStep (kind : String) (ts : TSt) (pcx : Cx) (p : Bool × Tr) (dq : VDefEq) : Bool × Tr :=
  let okI := genRuleOk ts pcx dq
  (p.1 && okI, bumpT p.2 s!"gen-{kind}-{if okI then "pass" else "fail"}" ++
    (if okI then #[] else #[s!"GENFAIL {kind} {vhead (lamBody dq.lhs)} at @K@"]))

/-- Generated rules, each typed at one fixed table. -/
def genRules (kind : String) (ts : TSt) (pcx : Cx) (dqs : List VDefEq) : Bool × Tr :=
  dqs.foldl (genRuleStep kind ts pcx) (true, #[])

/-- The η rules of a plain block, in `addEta`'s order, each typed at its own stage: the block's ι rules and shapes and
the earlier η rules present (S1: `String.Slice.mk` types once `etaRuleS` is). -/
structure EtaSt where
  ts : TSt
  etas : Std.HashMap Name (Nat × Nat × Nat)
  etasV : Std.HashMap Name VDefEq
  ok : Bool
  tr : Tr

/-- One η rule. -/
def plainEtaStep (cfg : Cfg) (st : SwSt) (ctyI : Std.HashMap Name (Nat × Nat))
    (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))) (g : EtaSt) (dq : VDefEq) : EtaSt :=
  let okI := genRuleOk g.ts (st.cxL cfg ctyI st.shapes rules g.etas) dq
  let h := vhead (lamBody dq.rhs)
  let (l, r, ts2) := internPair g.ts dq
  { ts := ts2, ok := g.ok && okI,
    etasV := g.etasV.insert h dq,
    etas := match l, r with | .ok l, .ok r => g.etas.insert h (dq.uvars, l, r) | _, _ => g.etas,
    tr := bumpT g.tr s!"gen-eta-{if okI then "pass" else "fail"}" ++ (if okI then #[] else #[s!"GENFAIL eta {h} at @K@"]) }

def plainEtaRows (cfg : Cfg) (st : SwSt) (ctyI : Std.HashMap Name (Nat × Nat)) (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat))))
    (ts0 : TSt) (dqs : List VDefEq) : EtaSt :=
  -- `shareCommon'`: see `rulesVAdd` (the η rules are kept in `etasV`)
  (ShareCommon.shareCommon' dqs).foldl (plainEtaStep cfg st ctyI rules)
    { ts := ts0, etas := st.etas, etasV := st.etasV, ok := true, tr := #[] }

/-! ## A plain block -/

/-- The ι rules' table slots: one rule interned and offered under its recursor, typed at `envR` by `detB`. -/
def iotaStep (envR : VEnv) (p : TSt × Std.HashMap Name (Array (Option (Nat × Nat × Nat))) × Tr) (dq : VDefEq) :
    TSt × Std.HashMap Name (Array (Option (Nat × Nat × Nat))) × Tr :=
  let (l, r, ts2) := internPair p.1 dq
  let h := vhead (lamBody dq.lhs)
  let (slot, t) := ruleSlotP envR dq l r
  (ts2, p.2.1.insert h ((p.2.1.getD h #[]).push slot), p.2.2 ++ t)

/-- The ι rules' table slots: each rule interned and offered under its recursor, typed at `envR` by `detB`. -/
def iotaSlots (envR : VEnv) (ts : TSt) (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))) (dqs : List VDefEq) :
    TSt × Std.HashMap Name (Array (Option (Nat × Nat × Nat))) × Tr :=
  dqs.foldl (iotaStep envR) (ts, rules, #[])

/-- The equations the family search reads, by head. -/
def rulesVAdd (m : Std.HashMap Name (Array VDefEq)) (dqs : List VDefEq) : Std.HashMap Name (Array VDefEq) :=
  -- `shareCommon'` is the identity (`:= a`); at runtime it shares equal subterms. The exact rules of a structure with
  -- nested projections are trees with almost no sharing, so sharing them keeps the rules' memory small for the rest of
  -- the run
  (ShareCommon.shareCommon' dqs).foldl (fun m dq => let h := vhead (lamBody dq.lhs); m.insert h ((m.getD h #[]).push dq)) m

/-- A template's shape (the `Cx.projs` clause `projs`): its λ telescope ends in the former applied to the variables of the
telescope before it. The sweep's own template has it by construction; the check is what the soundness reads. -/
def projShapeB (S : Name) (u : Nat) (fe : VExpr) : Bool :=
  match (lamSplit fe).1.reverse with
  | [] => false
  | A :: cs => decide (A = (varsL cs.length).foldl .app (.const S ((List.range u).map .param)))

/-- A structure block's projection templates (`Cx.projs`): the field functions interned, kept when their
variables occur determinately (`detB`) and their levels are well formed, and the checker types them in the empty
context. `st` is the state with the block's constants, rules and shapes in its tables; `ts` the translation state to
extend. -/
def projIdStep (b : SBlock) (ps : PSite) (env₁ : VEnv) (p : Array (Option Nat) × TSt × Tr) (i : Nat) :
    Array (Option Nat) × TSt × Tr :=
  -- the binder annotations are stripped, as the recursor's own binders are (`detB` compares an argument's domain
  -- with the binder type); the template is the sweep's own choice, the soundness reads only its shape and typing
  let fe := Soulgem.Spec.lamTel (ps.tel.map Soulgem.Spec.consumeAnn) (ps.body i)
  let (j, ts1) := runTM p.2.1 (TM.u (M.ofV fe))
  match j with
  | .ok j =>
    if levelsWFB b.uvars fe && detB env₁ { uvars := b.uvars, lhs := fe, rhs := fe, type := default } &&
        projShapeB (b.types[0]!).name b.uvars fe then
      (p.1.push (some j), ts1, p.2.2)
    else (p.1.push none, ts1, p.2.2.push s!"PROJDETFAIL {b.recName 0} field {i}")
  | .error _ => (p.1.push none, ts1, p.2.2)

/-- One interned template checked: a failure of the check or of the compaction back to the mark leaves the state as it
was (the checker's state at a failure carries no guarantee). -/
def projChkStep (b : SBlock) (pcx : Cx) (mark : Nat) (p : Array (Option Nat) × TSt × Tr) (j? : Option Nat) :
    Array (Option Nat) × TSt × Tr :=
  match j? with
  | none => (p.1.push none, p.2.1, p.2.2)
  | some j =>
    let (r1, ts1) := runTM (fresh p.2.1) (TM.u (M.check pcx M.depth 0 j))
    match r1 with
    | .ok _ =>
      match runTM ts1 (TM.u (M.compactTo mark #[])) with
      | (.ok _, ts2) => (p.1.push (some j), ts2, p.2.2)
      | (.error m, _) => (p.1.push none, p.2.1, p.2.2.push s!"PROJCOMPACTFAIL {b.recName 0}: {m}")
    | .error m => (p.1.push none, p.2.1, p.2.2.push s!"PROJCHKFAIL {b.recName 0}: {m}")

def projPhase (cfg : Cfg) (st : SwSt) (ts : TSt) (b : SBlock) (env₁ : VEnv) : TSt × Std.HashMap Name (Nat × Array (Option Nat)) × Tr :=
  match siteOfBlock (b.types[0]!).name (RBlock.plain b) with
  | some (.block b' c') =>
    if (b.types[0]!).name != `Nonempty then
      let ps : PSite := .block b' c'
      let (ids, ts1, tr1) := (List.range ps.nfields).foldl (projIdStep b ps env₁) (#[], ts, #[])
      let mark := ts1.u.s.size
      let (ids', ts2, tr2) := ids.foldl (projChkStep b (st.cx cfg) mark) (#[], ts1, #[])
      if ids'.any (·.isSome) then
        (ts2, st.projs.insert (b.recName 0) (b.uvars, ids'), tr1 ++ tr2 ++ bumpT #[] "proj-templates")
      else (ts2, st.projs, tr1 ++ tr2)
    else (ts, st.projs, #[])
  | _ => (ts, st.projs, #[])

/-- The recursor constants' stage: the block's types and constructors in U's table, then each recursor typed. -/
def plainShapesNo (st1 : SwSt) (b : SBlock) : Std.HashMap Name Search.RecShape :=
  ((recConsts b).map (·.1)).foldl (fun m c => m.erase c) st1.shapes

@[inline] def plainG1 (cfg : Cfg) (st1 : SwSt) (tys : List InductiveType) (b : SBlock) : GenSt :=
  genConsts cfg st1 (plainShapesNo st1 b) "rec"
    { ts := (addTyAll st1.ts st1.cty (typeConsts b ++ ctorConsts b)).1, cty := (addTyAll st1.ts st1.cty (typeConsts b ++ ctorConsts b)).2,
      ok := plainRefusedB tys b, tr := #[] } (recConsts b)

/-- The ι rules typed at the table after the recursors. -/
@[inline] def plainIotaOk (cfg : Cfg) (st1 : SwSt) (tys : List InductiveType) (b : SBlock) : Bool × Tr :=
  genRules "iota" (plainG1 cfg st1 tys b).ts
    (st1.cxL cfg (plainG1 cfg st1 tys b).cty (plainShapesNo st1 b) st1.rules st1.etas) (iotaList b)

/-- The ι rules' table slots. -/
@[inline] def plainSlots (cfg : Cfg) (st1 : SwSt) (senv₁ : VEnv) (tys : List InductiveType) (b : SBlock) :=
  iotaSlots senv₁ (plainG1 cfg st1 tys b).ts st1.rules (iotaList b)

@[inline] def plainEtaG (cfg : Cfg) (st1 : SwSt) (senv₁ : VEnv) (tys : List InductiveType) (b : SBlock) : EtaSt :=
  plainEtaRows cfg st1 (plainG1 cfg st1 tys b).cty (plainSlots cfg st1 senv₁ tys b).2.1 (plainSlots cfg st1 senv₁ tys b).1
    (plainEtas tys b)

/-- The sweep's state after the block's constants, rules and tables (before the projection templates). -/
@[inline] def plainSt2 (cfg : Cfg) (st1 : SwSt) (e : KDecl) (senv₁ : VEnv) (tys : List InductiveType) (b : SBlock) : SwSt :=
  let r := RBlock.plain b
  -- no `addQ`: the sweep reads no equation from its index (`IxInvR` drops `dq`)
  let ix₀ := (st1.ix.addE e).addR r
  let ix' : Ix := { ix₀ with con := conAdd ix₀.con (plainEnvK tys b senv₁) (plainNames b) }
  let (tsC, ctyF) := addTyAll (plainEtaG cfg st1 senv₁ tys b).ts (plainG1 cfg st1 tys b).cty
    ((plainNames b).filterMap fun nm => (ix'.con.find? nm).map (nm, ·))
  { st1 with
    ts := tsC, ix := ix', env := withLazy (reix cfg.base ix'.con cfg.base) st1.lz, rs := st1.rs ++ [r],
    rcl := st1.rcl && [r].all recClB, rclOK := rclOK_append st1.rclOK,
    Erev := e :: st1.Erev, rulesV := rulesVAdd st1.rulesV (iotaList b ++ plainEtas tys b),
    rules := (plainSlots cfg st1 senv₁ tys b).2.1, etasV := (plainEtaG cfg st1 senv₁ tys b).etasV,
    etas := (plainEtaG cfg st1 senv₁ tys b).etas, cty := ctyF }

/-- A plain block whose index reads built `b`: the Spec checks, the freshness, the let-typed images, `SBlock.WF` by U,
the block added, its generated declarations typed at their stages by U, the tables extended. -/
def plainBlock (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (b : SBlock) : Bool × SwSt × Tr :=
  let names := tys.map (·.name)
  let okS := plainSpecB linkFuel st.ix spP st.env st.rs lps nps tys e.recs b
  let allNames := (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1)
  let okN := namesAbsentB st.ix cfg.base allNames && namesNodupB allNames && allNames.all (!isLitVB ·)
  let okF := !st.litOn || blockFreeB b
  -- the well-formedness check runs before the let-typed images: its types-typed facts give `MetaK` of the block's environment, which the images' soundness reads
  let okW := checkWFU b st.env (st.cx cfg) (fresh st.ts).u
  let (okL, ts1, trL) := letPhase cfg st lps tys b
  let st1 : SwSt := { st with ts := ts1 }
  let trPre := bumpT (bumpT (bumpT #[] s!"spec-plain-{okS}") s!"fresh-{okN}") s!"plain-wf-{okW}" ++
    (if okS then #[] else #[s!"SPECFAIL plain {names} at @K@"]) ++
    (if okN then #[] else #[s!"FRESHFAIL plain {names} at @K@"]) ++
    (if okF then #[] else #[s!"TEMPLFREE block refused {names} at @K@"]) ++ trL ++
    #[s!"#row plain\t{names}\t{if okW then "pass" else "fail"}\t@US@\t0\t{ts1.u.s.size}"]
  match b.add st1.env with
  | none =>
    (false, st1, bumpT trPre "SBlock.add-refused" ++ #[s!"#row plain\t{names}\tfail:SBlock.add\t@US@\t0\t{ts1.u.s.size}"])
  | some env₁ =>
    let refOk := plainRefusedB tys b
    let g1 := plainG1 cfg st1 tys b
    let (okIo, trIo) := plainIotaOk cfg st1 tys b
    let (_, _, trS) := plainSlots cfg st1 env₁ tys b
    let gE := plainEtaG cfg st1 env₁ tys b
    let st2 := plainSt2 cfg st1 e env₁ tys b
    let (tsD, projs', trP) := projPhase cfg st2 st2.ts b env₁
    let genOk := g1.ok && okIo && gE.ok
    let tr := trPre ++ (if refOk then #[] else #[s!"PLAINREFUSED {b.recName 0} at @K@: an etaRuleM rule or a π site"]) ++
      g1.tr ++ trIo ++ trS ++ gE.tr ++ trP ++
      #[s!"#row plain-gen\t{names}\t{if genOk then "pass" else "fail"}\t0\t0\t{g1.ts.u.s.size}"]
    (okS && okN && okF && okL && okW && genOk, { st2 with ts := tsD, projs := projs' }, tr)

/-- The sweep state with its store frozen (the block oracle then copies only what it adds). -/
def freezeTs (st : SwSt) : SwSt := { st with ts := (runTM st.ts (TM.u M.freeze)).2 }

/-- A plain inductive block: `buildK` at the sweep's index, then `plainBlock`. -/
def plainRow (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (lps : List Name) (nps : Nat) (tys : List InductiveType) :
    Bool × SwSt × Tr :=
  match buildK linkFuel st.ix.look st.ix.kv (typeOfEnvV st.ix.kv.small st.env) st.rs lps nps tys with
  | none =>
    (false, st, bumpT #[] "buildK-refused" ++ #[s!"#row plain\t{tys.map (·.name)}\tfail:buildK\t0\t0\t{st.ts.u.s.size}"])
  | some b => plainBlock cfg st e spP lps nps tys b


/-! ## A nested block -/

/-- The constants of the chain as the index and the base say (`IxDom`): the freshness test of `elimK`'s auxiliary names. The
sweep's lazily typed `env` lacks a constant whose type thunk fails, the chain's does not, so `env.constants` is not read. -/
def SwSt.idxP (st : SwSt) (cfg : Cfg) : Name → Bool := fun c => (st.ix.con.find? c).isSome || (cfg.base.constants c).isSome


/-! Spec's `nestedT`, `stepNestedT`, `stagesNestedB` and `nestedSpecB` with `elimK`'s freshness test `p` a parameter (each is
the original at `p := fun c => (env.constants c).isSome`, `rfl`). Editing the originals would rebuild all of Reach. -/

def stagesNestedBP (p : Name → Bool) (sp : SpS) (ix : Ix) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Bool :=
  match (elimK ix.ik.find? p lps nps tys (recOvK recs tys nps)).toOption with
  | some et => stagesNestedKP sp.ok et
  | none => false

def nestedSpecBP (p : Name → Bool) (n : Nat) (ix : Ix) (sp : SpS) (env : VEnv) (rs : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) (tr : Translated) (b : SBlock) (nuser : Nat) : Bool :=
  levelPinT n ix env rs lps tys b.level && nestedPinT n ix env rs lps nps tys recs tr b nuser &&
    uniformK lps nps tys && stagesNestedBP p sp ix lps nps tys recs && blockNamesNestedB tr b nuser

theorem nestedSpecBP_eq (n : Nat) (ix : Ix) (sp : SpS) (env : VEnv) (rs : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) (tr : Translated) (b : SBlock) (nuser : Nat) :
    nestedSpecB n ix sp env rs lps nps tys recs tr b nuser =
      nestedSpecBP (fun c => (env.constants c).isSome) n ix sp env rs lps nps tys recs tr b nuser := rfl

def nestedTP (p : Name → Bool) (ix : Ix) (env : VEnv) (rec : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) : Option (UDecl × Translated × SBlock × List Fam) := do
  let kv := ix.kv
  let typeOf := typeOfEnvV kv.small env
  let ud ← udOfK linkFuel ix.look kv typeOf rec lps nps tys
  let et ← (elimK ix.ik.find? p lps nps tys (recOvK recs tys nps)).toOption
  let b ← buildK linkFuel ix.look kv typeOf rec lps nps et.types
  guard (ud.types.length ≤ b.types.length)
  let (Ps, _) ← tys.head?.bind fun t => paramsK nps t.type
  let typeOf' : Name → Option (List Name × Expr) := fun c =>
    match et.types.find? (·.name == c) with
    | some t => some (lps, t.type)
    | none => typeOf c
  let aux ← et.aux.mapM fun (k, a) => do
    return ({ key := ← trF ix.look kv typeOf' rec lps linkFuel (Ps.map (·.2.1)).reverse k, name := a } : Aux)
  guard (aux.all fun a => match (headArgs a.key).1 with
    | .const C _ => (RBlock.find (ix.rl C) C).isSome
    | _ => false)
  let tr := trOfK ud b aux
  let certs ← et.aux.mapM fun (k, _) =>
    certK ix.look kv typeOf' rec lps linkFuel (Ps.map (·.2.1)).reverse tys tr b ud.types.length k
  return (ud, tr, b, familiesForK rec tr b ud.types.length fun g => (certs[g]?).bind id)

theorem nestedTP_eq (ix : Ix) (env : VEnv) (rec : List RBlock) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) :
    nestedT ix env rec lps nps tys recs = nestedTP (fun c => (env.constants c).isSome) ix env rec lps nps tys recs := rfl

def stepNestedTP (p : Name → Bool) (base : VEnv) (zI : NT Unit) (t : LT) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) : Option LT :=
  match nestedTP p t.ix t.s.env t.s.rs lps nps tys recs with
  | some (ud, tr, b, _) =>
    if !tr.aux.isEmpty && !notNestedP t.ix.np nps tys &&
        (b.types.take ud.types.length).map (·.name) == tys.map (·.name) && decide (ud.types.length ≤ b.ntypes) &&
        tys.all (fun ty =>
        goodF (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) ty.type &&
        ty.ctors.all fun c => goodF (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) c.type) &&
        indKClosedB (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) t.s.E &&
        auxRecsB (PAtBT zI t.ix t.s.env) tr then
      match addNested tr b ud.types.length t.s.env with
      | some env₁ =>
        let k : KDecl := ⟨.inductDecl lps nps tys false, recs⟩
        let r : RBlock := { b := b, nuser := ud.types.length, tr := tr }
        let env' := addCertified tr b ud.types.length t.s.rs [] env₁
        let ix₀ := ((t.ix.addE k).addR r).addQ (nestedIotas tr b ud.types.length)
        let ix' := { ix₀ with con := conAdd ix₀.con env' (nestedNames tr b ud.types.length) }
        let env₂ := reix base ix'.con env'
        if checkAtT zI ix' env₂ (rbNames r ++ checkNames) then
          some ⟨⟨t.s.E ++ [k], env₂, t.s.rs ++ [r], t.s.ds ++ nestedIotas tr b ud.types.length⟩, ix'⟩
        else none
      | none => none
    else none
  | none => none

theorem stepNestedTP_eq (base : VEnv) (zI : NT Unit) (t : LT) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) :
    stepNestedT base zI t lps nps tys recs =
      stepNestedTP (fun c => (t.s.env.constants c).isSome) base zI t lps nps tys recs := rfl

/-- A projection anywhere in the term. -/
def hasProjE : Expr → Bool
  | .proj .. => true
  | .app f a => hasProjE f || hasProjE a
  | .lam _ t b _ => hasProjE t || hasProjE b
  | .forallE _ t b _ => hasProjE t || hasProjE b
  | .letE _ t v b _ => hasProjE t || hasProjE v || hasProjE b
  | .mdata _ e => hasProjE e
  | _ => false

/-- `UDeclImage`'s items, as `LetTyped`'s without the filter: each stated member type at the prefix's environment. -/
def imgItems1 (cfg : Cfg) (st : SwSt) (lps : List Name) (tys : List InductiveType) : List (Name × TCx × Expr) :=
  tys.map fun t => (t.name, st.tcx cfg lps, t.type)

/-- Each stated constructor type, at `b.withTypes env` with the block's types in U's table (`letTcxC`). The post-`addNested`
environment cannot be the translation's: it is a stage of the walk only once `UDeclImage` holds. -/
def imgItems2 (tcxC : TCx) (tys : List InductiveType) : List (Name × TCx × Expr) :=
  tys.flatMap fun t => t.ctors.map fun c => (c.name, tcxC, c.type)

/-- `UDeclImage`'s typed images (a nested block's stated types), as `letPhase`. -/
def imgPhase (cfg : Cfg) (st : SwSt) (lps : List Name) (tys : List InductiveType) (b : SBlock) : Bool × TSt × Tr :=
  let (ok1, ts1, tr1) := trFold cfg.srcBase "ud-image" "UDIMAGE" (imgItems1 cfg st lps tys) st.ts
  match b.withTypes st.env with
  | some envC =>
    let (tsA, ctyA) := addTyAll ts1 st.cty (typeConsts b)
    let (ok2, ts2, tr2) := trFold cfg.srcBase "ud-image" "UDIMAGE" (imgItems2 (letTcxC cfg st lps envC ctyA) tys) tsA
    (ok1 && ok2, ts2, tr1 ++ tr2)
  | none => (false, ts1, tr1 ++ #["UDIMAGE refused: b.withTypes at @K@"])

/-- The block's user members only: the types of a nested declaration are typed in this block's environment (the added
environment `addNested` contains no auxiliary type). -/
def nUserBlk (b : SBlock) (nu : Nat) : SBlock := { b with types := b.types.take nu }

/-- Every constant a nested block declares, in `addNested`'s order. -/
def nConsts (tr : Translated) (b : SBlock) (nu : Nat) : List (Name × VConstant) :=
  nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts tr b nu

def nShapesNo (st1 : SwSt) (tr : Translated) (b : SBlock) (nu : Nat) : Std.HashMap Name Search.RecShape :=
  ((nRecConsts tr b nu).map (·.1)).foldl (fun m c => m.erase c) st1.shapes

/-- The block's constants typed in turn in U's table. -/
def nestedG1 (cfg : Cfg) (st1 : SwSt) (tr : Translated) (b : SBlock) (nu : Nat) : GenSt :=
  genConsts cfg st1 (nShapesNo st1 tr b nu) "nconst" { ts := st1.ts, cty := st1.cty, ok := true, tr := #[] } (nConsts tr b nu)

/-- The ι rules typed at the table after the constants. -/
def nestedIotaOk (cfg : Cfg) (st1 : SwSt) (tr : Translated) (b : SBlock) (nu : Nat) : Bool × Tr :=
  genRules "niota" (nestedG1 cfg st1 tr b nu).ts
    (st1.cxL cfg (nestedG1 cfg st1 tr b nu).cty (nShapesNo st1 tr b nu) st1.rules st1.etas) (nestedIotas tr b nu)

/-- The let-typed images of the stage environments (`LetTyped` at each `elimK` stage's types). -/
def nestedLetP (cfg : Cfg) (st : SwSt) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec)
    (b : SBlock) : Bool × TSt × Tr :=
  match elimK st.ix.ik.find? (st.idxP cfg) lps nps tys (recOvK recs tys nps) with
  | .ok et => letPhase cfg st lps et.types b
  | .error _ => (true, st.ts, #[])

/-- The sweep's state after the let-typed images. -/
def nestedSt0 (cfg : Cfg) (st : SwSt) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec)
    (b : SBlock) : SwSt := { st with ts := (nestedLetP cfg st lps nps tys recs b).2.1 }

/-- `UDeclImage`'s typed images. -/
def nestedImg (cfg : Cfg) (st : SwSt) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec)
    (b : SBlock) (nu : Nat) : Bool × TSt × Tr :=
  imgPhase cfg (nestedSt0 cfg st lps nps tys recs b) lps tys (nUserBlk b nu)

/-- The sweep's state before the block's constants are typed. -/
def nestedSt1 (cfg : Cfg) (st : SwSt) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec)
    (b : SBlock) (nu : Nat) : SwSt := { st with ts := (nestedImg cfg st lps nps tys recs b nu).2.1 }

/-- A nested block whose `nestedT` and step were built: its Spec checks, freshness, let-typed images, the generated
constants and ι rules typed at their stages by U, the tables extended. -/
def nestedGenRow (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (ud : UDecl) (tr : Translated) (b : SBlock) (nfams : List Fam) : Bool × TSt × Tr :=
  let names := tys.map (·.name)
  let nu := ud.types.length
  let okS := nestedSpecBP (st.idxP cfg) linkFuel st.ix spP st.env st.rs lps nps tys e.recs tr b nu
  -- every name the block declares (`b.add`, `addNested`) is absent from the chain and distinct
  let namesB := (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1)
  let okN := namesAbsentB st.ix cfg.base (namesB ++ (nConsts tr b nu).map (·.1)) && namesNodupB namesB &&
    namesNodupB ((nConsts tr b nu).map (·.1))
  let okV := (namesB ++ (nConsts tr b nu).map (·.1)).all fun x => !isLitVB x && !IsLitNameG x
  let okF := !st.litOn || nestFreeB tr b nu
  let okL := (nestedLetP cfg st lps nps tys e.recs b).1
  let okU := (nestedImg cfg st lps nps tys e.recs b nu).1
  let st1 := nestedSt1 cfg st lps nps tys e.recs b nu
  let genOk0 := (piGen tys { b, nuser := nu, tr : RBlock }).isEmpty && (certTypings tr b nu st.rs nfams).isEmpty
  let dataOk := nestedDataB tr b nu
  let auxOk := !b.large || Lean4Lean.VEnv.Glued.nestedAuxB tr b nu (Lean4Lean.VEnv.Glued.allConts st.rs)
  let uvOk := !b.large || userOkB tr b nu (st.cx cfg) (fresh st.ts).u
  -- controls of the two refusal arms (a nested-specific plant: the arm must refuse a sabotaged input of the same block):
  -- no container at all, and every field sort of the user view set to `Prop`
  let tamper : SBlock := { b with types := b.types.map fun t => { t with ctors := t.ctors.map fun c =>
    { c with fields := c.fields.map fun f => { f with sort := .zero } } } }
  let ctlAux := b.large && !Lean4Lean.VEnv.Glued.nestedAuxB tr b nu []
  let ctlUv := b.large && !userOkB tr tamper nu (st.cx cfg) (fresh st.ts).u
  let g1 := nestedG1 cfg st1 tr b nu
  let (okIo, trIo) := nestedIotaOk cfg st1 tr b nu
  -- `UDeclImage` (`imgPhase`) covers projection-free stated terms only: `udOfK` reads the block's raw types where `TrK`'s
  -- projection reads the image environment
  let okP := tys.all fun t => !hasProjE t.type && t.ctors.all fun c => !hasProjE c.type
  let genOk := genOk0 && dataOk && auxOk && uvOk && g1.ok && okIo && okP && okU
  let trAll := bumpT (bumpT (bumpT #[] s!"spec-nested-{okS}") s!"fresh-{okN}") s!"nested-data-{dataOk}" ++
    (if okS then #[] else #[s!"SPECFAIL nested {names} at @K@"]) ++
    (if okN then #[] else #[s!"FRESHFAIL nested {names} at @K@"]) ++
    (if okF then #[] else #[s!"TEMPLFREE nested refused {names} at @K@"]) ++
    (if okV then #[] else #[s!"LITVNAME nested refused {names} at @K@"]) ++
    (if okP then #[] else #[s!"UDPROJ nested refused {names} at @K@: a projection in a stated type"]) ++
    (nestedLetP cfg st lps nps tys e.recs b).2.2 ++ (nestedImg cfg st lps nps tys e.recs b nu).2.2 ++
    (if genOk0 then #[] else #[s!"NESTGEN refused at @K@: a π site or certified typings"]) ++
    (if dataOk then #[] else #[s!"NESTDATA refused at @K@"]) ++
    (if auxOk then #[] else #[s!"NESTAUX refused {names} at @K@"]) ++
    (if auxOk then #[] else (Lean4Lean.VEnv.Glued.nestedAuxWhy tr b nu (Lean4Lean.VEnv.Glued.allConts st.rs)).toArray.map fun w => s!"NESTAUXWHY {names} at @K@: {w}") ++
    (if b.large then #[s!"CONTROL nested-aux-no-container refused {ctlAux} (expect true) {names}", s!"CONTROL nested-uv-bad-sort refused {ctlUv} (expect true) {names}"] else #[]) ++
    (if uvOk then #[] else #[s!"NESTUV refused {names} at @K@"]) ++ g1.tr ++ trIo ++
    #[s!"#row nested-gen\t{names}\t{if genOk then "pass" else "fail"}\t0\t0\t{g1.ts.u.s.size}"]
  (okS && okN && okV && okF && okL && genOk, g1.ts, trAll)

/-- The sweep's environment after a nested step: the new index's constants, the lazy table. -/
def nestedEnv (cfg : Cfg) (st : SwSt) (t' : LT) : VEnv := withLazy (reix cfg.base t'.ix.con cfg.base) st.lz

/-- The entry's names in U's table, read from the sweep's new environment. -/
def nestedAdd (cfg : Cfg) (st : SwSt) (e : KDecl) (t' : LT) (ts1 : TSt) : TSt × Std.HashMap Name (Nat × Nat) :=
  addTyAll ts1 st.cty ((declNamesK e).filterMap fun nm => ((nestedEnv cfg st t').constants nm).map (nm, ·))

/-- The ι rules' table slots, each decided in the sweep's new environment. -/
def nestedSlots (cfg : Cfg) (st : SwSt) (e : KDecl) (t' : LT) (ts1 : TSt) :=
  iotaSlots (nestedEnv cfg st t') (nestedAdd cfg st e t' ts1).1 st.rules t'.s.ds

/-- The sweep's state after a nested declaration. -/
def nestedSt2 (cfg : Cfg) (st : SwSt) (e : KDecl) (t' : LT) (ts1 : TSt) : SwSt × Tr :=
  let st2 : SwSt := { st with ts := (nestedSlots cfg st e t' ts1).1, ix := t'.ix, env := nestedEnv cfg st t', rs := st.rs ++ t'.s.rs.drop st.rs.length, rcl := st.rcl && (t'.s.rs.drop st.rs.length).all recClB,rclOK := rclOK_append st.rclOK, Erev := e :: st.Erev, cty := (nestedAdd cfg st e t' ts1).2, rules := (nestedSlots cfg st e t' ts1).2.1, rulesV := rulesVAdd st.rulesV t'.s.ds }
  (st2, (nestedSlots cfg st e t' ts1).2.2)

/-- A nested inductive declaration: `nestedWFU` on the step's own translation, the step by `stepNestedT`, the generated
declarations, the tables extended with the step's constants and ι rules. -/
def nestedRow (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (lps : List Name) (nps : Nat) (tys : List InductiveType) :
    Bool × SwSt × Tr :=
  let names := tys.map (·.name)
  let nt := nestedTP (st.idxP cfg) st.ix st.env st.rs lps nps tys e.recs
  let wf := match nt with
    | some (ud, tr, b, fams) => nestedWFU tr b ud.types.length st.rs st.env ud fams (st.cx cfg) (fresh st.ts).u
    | none => false
  let trWf := bumpT #[] s!"nested-wf-{wf}" ++
    (if wf then #[] else #[s!"NESTWF {names} at @K@ fails: {match nt with
      | some (ud, tr, b, fams) => nestedWhy tr b ud.types.length st.rs st.env ud fams (st.cx cfg) (fresh st.ts).u
      | none => ["nestedT"]}"])
  match stepNestedTP (st.idxP cfg) cfg.base cfg.zI ⟨⟨st.Erev.reverse, st.env, st.rs, []⟩, st.ix⟩ lps nps tys e.recs with
  | none =>
    (false, st, trWf ++ bumpT #[] "nested-step-refused" ++
      #[s!"#row nested\t{names}\tfail:stepNestedT\t@US@\t0\t{st.ts.u.s.size}"])
  | some t' =>
    let trRow := trWf ++ #[s!"#row nested\t{names}\t{if wf then "pass" else "fail"}\t@US@\t0\t{st.ts.u.s.size}"]
    let (okG, ts1, trG) := match nt with
      | some (ud, tr, b, nfams) => nestedGenRow cfg st e spP lps nps tys ud tr b nfams
      | none => (false, st.ts, #[])
    let (st2, trS) := nestedSt2 cfg st e t' ts1
    (wf && okG, st2, trRow ++ trG ++ trS)

/-! ## The literal rows (a port of `Sweep.run`'s literal phase) -/

/-- At the first entry with a literal `TemplCore` must hold in the environment before it, and from there on every entry
declares template-free names. -/
def templAvail (st : SwSt) (d : VDefEq) : List VDefEq :=
  (st.rulesV.getD (vhead (lamBody d.lhs)) #[]).toList ++ (st.etasV[vhead (lamBody d.rhs)]?).toList ++
    (match st.dfsV[vhead (lamBody d.lhs)]? with | some th => th.get.toList | none => [])

/-- `TemplCore` as the sweep decides it: over its exact constants and the equations it holds. -/
def templChk (st : SwSt) : Bool := templCoreB st.env (templAvail st)

def templRow (st : SwSt) (e : KDecl) (eid : Array Nat) : Bool × SwSt × Tr :=
  let first := !st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty
  let okT := !first || templChk st
  let trT := if first then bumpT #[s!"TEMPLCORE {okT} at @K@"] s!"templ-core-{okT}" else #[]
  let st1 := { st with litOn := st.litOn || first }
  let okF := !st1.litOn || (declNamesK e).all templFreeB
  let trF := if st1.litOn then bumpT (if okF then #[] else #[s!"TEMPLFREE refused at @K@: {declNamesK e}"]) s!"templ-free-{okF}" else #[]
  (okT && okF, st1, trT ++ trF)

/-- The literals a declaration introduces (`LitsPre`, Reach's static route: `templRow` has checked `TemplCore`): each new
literal under `_lit` in the tables the checker reads, its constant of type `String` (the type's store id `cfg.strTP`). -/
def litIntro (cfg : Cfg) (st : SwSt) (sls : List String) : SwSt :=
  { st with
    litIn := sls.foldl (fun m sl => m.insert sl) st.litIn,
    litPend := sls.foldl (fun a sl => a.push sl) st.litPend,
    cty := sls.foldl (fun m sl => m.insert (litName sl) (0, cfg.strTP)) st.cty,
    ix := { st.ix with con := sls.foldl (fun m sl => m.insert (litName sl) { uvars := 0, type := strTy }) st.ix.con } }

/-- The literals introduced and the sweep's environment re-read from the index. -/
def litS2 (cfg : Cfg) (st : SwSt) (sls : List String) : SwSt :=
  let s1 := litIntro cfg st sls
  { s1 with env := withLazy (reix cfg.base s1.ix.con cfg.base) s1.lz }

/-- A ready literal's equation offered to the checker: `_lit s` unfolds to its expansion. -/
def litEquate (st : SwSt) (sl : String) : Bool × SwSt :=
  match runTM (fresh st.ts) (TM.u (M.intern (.const (litName sl) []))) with
  | (.ok l, ts1) =>
    match runTM ts1 (TM.u (M.ofV (strC sl))) with
    | (.ok rr, ts2) =>
      let s1 : SwSt := { st with ts := ts2, defs := st.defs.insert (litName sl) (0, l, rr) }
      (true, { s1 with dfsV := st.dfsV.insert (litName sl) (Thunk.pure (some (litRule sl))) })
    | (.error _, _) => (false, st)
  | (.error _, _) => (false, st)

/-- The largest literal (UTF-8 bytes) the sweep equates with its expansion. Equating interns the whole expansion (a
`String.mk` list, one `Char.ofNat` per character) and keeps it for the rest of the run, so a very large literal costs memory beyond any cap. A literal above the bound
stays pending, so its constant has no δ: the checker accepts less, never more. -/
def litEqMax : Nat := 65536

/-- Ready to be equated: it is within `litEqMax` and its expansion's constants are in the environment. The size test
comes first: `litRow` asks every pending literal at every row, and `litReadyGFast` builds the expansion, so a large
pending literal costs time at every row. -/
def litEquatable (env : VEnv) (sl : String) : Bool := decide (sl.utf8ByteSize ≤ litEqMax) && litReadyGFast env sl

/-- The literal phase of an entry: the new literals introduced, then each introduced literal now equatable equated by
`litRule`. -/
def litRow (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : Bool × SwSt × Tr :=
  let newLits := (declLitsS st.ts.src e.decl eid).filter (!st.litIn.contains ·)
  let s2 := litS2 cfg st newLits
  let ready := s2.litPend.filter (litEquatable s2.env ·)
  let s3 := { s2 with litPend := s2.litPend.filter (!litEquatable s2.env ·) }
  let (ok, s4) := ready.toList.foldl (fun (p : Bool × SwSt) sl => let (b, s) := litEquate p.2 sl; (p.1 && b, s)) (true, s3)
  (ok, s4, ready.toList.foldl (fun tr _ => bumpT tr "lit-equated") #[])

/-! ## An entry -/

/-- `NatRec` holds once the records hold the Nat block: the `lit` family joins (`AdmitsK.natIn`). -/
def natRow (st : SwSt) : SwSt × Tr :=
  if !st.natIn && decide (NatRec st.rs) then ({ st with natIn := true }, #["NATIN at @K@"]) else (st, #[])

/-- An entry of the kept log: the pre-step, the stage checks, then its kind's row. A definition, theorem or opaque is
`valueRow`; an inductive declaration is a plain or nested block; anything else stops the walk. `eid` is the decoder's
source ids of the entry's terms. -/
def entryRow (cfg : Cfg) (st0 : SwSt) (e : KDecl) (eid : Array Nat) : Bool × SwSt × Tr :=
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
        | some (nm, lps, tyS, valS) => valueRow cfg st4 e spP nm lps tyS valS
        | none =>
          match e.decl with
          | .inductDecl lps nps tys false =>
            let st4' := freezeTs st4
            if !notNestedP st4'.ix.np nps tys then nestedRow cfg st4' e spP lps nps tys else plainRow cfg st4' e spP lps nps tys
          | _ => (false, st4, #[s!"STOP kind {kindOf e.decl} at @K@"])
      (okL && ok, st5, trN ++ trL ++ trK)
  (okT && ok, st3, trT ++ tr)


/-! ## The start state -/

/-- The sweep's state before the first entry: the core's ι rules offered (each slot kept when `detB` or the translation
refuses), the core's equations for the family search, `String`'s type interned. Returns the id of `String`'s type. -/
def initSw (base : VEnv) (ts0 : TSt) : Option (SwSt × Nat) × Tr :=
  let (ts1, rules, tr) := iotaSlots base ts0 {} Soulgem.Core.coreDefeqs
  let (strTP, ts2) := runTM ts1 (TM.u (M.ofV strTy))
  match strTP with
  | .error _ => (none, tr.push "STOP String's type")
  | .ok strTP =>
    let shp : Std.HashMap Name Search.RecShape := ({} : Std.HashMap Name Search.RecShape).insert ``Quot.lift { nPre := 5, ni := 0, rules := [(``Quot.mk, 2, 1)] }
    let s0 : SwSt := { ts := ts2, ix := Ix.empty, sp := SpS.empty, env := base, rs := [], Erev := [], kenv := {}, shapes := shp, cty := {}, defs := {}, rules := rules, etas := {}, projs := {}, dfsV := {}, lz := .nil, rulesV := rulesVAdd {} Soulgem.Core.coreDefeqs, etasV := {}, fams := [], litIn := {}, litPend := #[], natIn := false, rcl := true,rclOK := fun _ r hr => by simp at hr, litOn := false }
    (some (s0, strTP), tr)


/-- The claim's start: the decoder's source store, the core's rules, `String`'s type; the log's names `zI` (read by
`stepNestedT`); `memoR` is the search's speed memo. No plants (they are the shell's controls). -/
def initSt (d : Dec) (cap : Nat) (memoR : IO.Ref Search.MemoTbl) (zI : NT Unit) : Except String (Cfg × SwSt) :=
  let base := Core.coreEnv
  match (initSw base { u := St.init {}, src := srcOf d }).1 with
  | none => .error "initial state"
  | some (st, strTP) => .ok ({ base, cap, strTP, srcBase := st.ts.src.size, memoR, zI }, st)

/-- The claim's fold: accepted iff every entry's verdict is true. -/
def foldRows (cfg : Cfg) (log : List (KDecl × Array Nat)) (st : SwSt) : Bool × SwSt :=
  log.foldl (fun (p : Bool × SwSt) x => let r := entryRow cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)) (true, st)

end Sgcheck.U.Sweep
