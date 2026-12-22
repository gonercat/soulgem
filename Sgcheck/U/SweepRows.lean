module

public import Sgcheck.U.TabClosed
public import Sgcheck.U.SweepCore
public import Sgcheck.U.NestedExtra
public import Sgcheck.U.NestedUserB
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
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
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

/-! # The block and core rows as pure functions -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-- The checker's tables with a block's local overrides (constant types, recursor shapes, ι and η tables). -/
def SwSt.cxL (st : SwSt) (cfg : Cfg) (cty : Std.HashMap Name (Nat × Nat)) (shapes : Std.HashMap Name Search.RecShape)
    (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))) (etas : Std.HashMap Name (Nat × Nat × Nat)) : Cx :=
  cxOf cty st.defs rules etas st.kenv shapes st.famL cfg.cap st.projs

def _root_.Sgcheck.U.TCx.withU (t : TCx) (u : Cx) : TCx := { t with u := u }

/-- U's table entries for constants: their types interned. -/
def addTyAll (ts : TSt) (cty : Std.HashMap Name (Nat × Nat)) (cs : List (Name × VConstant)) :
    TSt × Std.HashMap Name (Nat × Nat) :=
  cs.foldl (fun (p : TSt × Std.HashMap Name (Nat × Nat)) c => addTyTS p.1 p.2 c.1 c.2) (ts, cty)

/-- One stated term of `trFold`. -/
def trStep (kp : Soulgem.Spec.KProfile) (srcBase : Nat) (key tag : String) (p : Bool × TSt × Tr) (it : Name × TCx × Expr) : Bool × TSt × Tr :=
  let (b, ts1) := trStated kp p.2.1 srcBase it.2.1 it.2.2
  (p.1 && b, ts1, (bumpT p.2.2 s!"{key}-{b}") ++ (if b then #[] else #[s!"{tag} refused {it.1} at @K@"]))

/-- Each stated term translated and checked by `TM.tr` (`trStated`); a refusal is named in the trace. -/
def trFold (kp : Soulgem.Spec.KProfile) (srcBase : Nat) (key tag : String) (items : List (Name × TCx × Expr)) (ts : TSt) : Bool × TSt × Tr :=
  items.foldl (trStep kp srcBase key tag) (true, ts, #[])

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
  { st with ix := st.ix.addCore e, sn := st.sn.addCore e, rsRev := (coreRecK e.decl []).reverse ++ st.rsRev, rsF := st.rsF ++ coreRecK e.decl [], rsF_eq := (by rw [List.reverse_append, List.reverse_reverse, st.rsF_eq]), Erev := if isInductK e then e :: st.Erev else st.Erev, ts := tsA, cty := ctyA,rcl := st.rcl && (coreRecK e.decl []).all (recClB st.rclP),rclOK := rclOK_prepend st.rclOK }

/-- `CoreMatches`' typed images: each stated type at the entry's prefix, with the entry's own constants in U's table. -/
def coreItems (cfg : Cfg) (st : SwSt) (e : KDecl) : List (Name × TCx × Expr) :=
  (declConsts e.decl).map fun (cn, cl, ce) => (cn, st.tcx cfg cl |>.withU ((coreStA cfg st e).cx cfg), ce)

def coreRow (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) : Bool × SwSt × Tr :=
  let okS := coreSpecB cfg.km linkFuel st.ix spP st.env st.rs cfg.base e
  let st1 := coreStA cfg st e
  let (okT, tsB, trT) := trFold cfg.km.prof cfg.srcBase "core-typed" "CORETYPED" (coreItems cfg st e) st1.ts
  let tr := (bumpT (bumpT #[] s!"spec-core-{okS}") "core") ++ (if okS then #[] else #[s!"SPECFAIL core {declNamesK e} at @K@"]) ++ trT
  (okS && okT, { st1 with ts := tsB }, tr)

/-! ## `LetTyped`'s typed images and a block's generated declarations -/

/-- `LetTyped`'s first clause's items: each let-containing member type at the prefix's environment. -/
def letItems1 (cfg : Cfg) (st : SwSt) (lps : List Name) (ts : List InductiveType) : List (Name × TCx × Expr) :=
  ts.filterMap fun t => if hasLet t.type then some (t.name, st.tcx cfg lps, t.type) else none

/-- The translation context of the constructors' images: `b.withTypes env` with the block's types in U's table. -/
def letTcxC (cfg : Cfg) (st : SwSt) (lps : List Name) (envC : VEnv) (ctyA : Std.HashMap Name (Nat × Nat)) : TCx :=
  { st.tcx cfg lps with env := envC, u := st.cxL cfg ctyA st.shapes st.rules st.etas }

def letItems2 (tcxC : TCx) (ts : List InductiveType) : List (Name × TCx × Expr) :=
  ts.flatMap fun t => t.ctors.filterMap fun c => if hasLet c.type then some (c.name, tcxC, c.type) else none

def letPhase (cfg : Cfg) (st : SwSt) (lps : List Name) (ts : List InductiveType) (b : SBlock) : Bool × TSt × Tr :=
  if ts.any (fun t => hasLet t.type || t.ctors.any fun c => hasLet c.type) then
    let (ok1, ts1, tr1) := trFold cfg.km.prof cfg.srcBase "let-typed" "LETTYPED" (letItems1 cfg st lps ts) st.ts
    match b.withTypes st.env with
    | some envC =>
      let (tsA, ctyA) := addTyAll ts1 st.cty (typeConsts b)
      let (ok2, ts2, tr2) := trFold cfg.km.prof cfg.srcBase "let-typed" "LETTYPED" (letItems2 (letTcxC cfg st lps envC ctyA) ts) tsA
      (ok1 && ok2, ts2, tr1 ++ tr2)
    | none => (ok1, ts1, tr1)
  else (true, st.ts, #[])

def genConstOk (ts : TSt) (pcx : Cx) (ci : VConstant) : Bool :=
  (uOracle pcx (fresh ts).u ci.uvars).isType [] ci.type

def genRuleOk (ts : TSt) (pcx : Cx) (dq : VDefEq) : Bool :=
  let o := uOracle pcx (fresh ts).u dq.uvars
  o.hasType [] dq.lhs dq.type && o.hasType [] dq.rhs dq.type

structure GenSt where
  ts : TSt
  cty : Std.HashMap Name (Nat × Nat)
  ok : Bool
  tr : Tr

def genConstStep (cfg : Cfg) (st : SwSt) (shapes : Std.HashMap Name Search.RecShape) (kind : String) (g : GenSt)
    (c : Name × VConstant) : GenSt :=
  let okI := genConstOk g.ts (st.cxL cfg g.cty shapes st.rules st.etas) c.2
  let (ts', cty') := addTyTS g.ts g.cty c.1 c.2
  { ts := ts', cty := cty', ok := g.ok && okI,
    tr := bumpT g.tr s!"gen-{kind}-{if okI then "pass" else "fail"}" ++ (if okI then #[] else #[s!"GENFAIL {kind} {c.1} at @K@"]) }

def genConsts (cfg : Cfg) (st : SwSt) (shapes : Std.HashMap Name Search.RecShape) (kind : String) (g : GenSt)
    (cs : List (Name × VConstant)) : GenSt :=
  cs.foldl (genConstStep cfg st shapes kind) g

def genRuleStep (kind : String) (ts : TSt) (pcx : Cx) (p : Bool × Tr) (dq : VDefEq) : Bool × Tr :=
  let okI := genRuleOk ts pcx dq
  (p.1 && okI, bumpT p.2 s!"gen-{kind}-{if okI then "pass" else "fail"}" ++
    (if okI then #[] else #[s!"GENFAIL {kind} {vhead (lamBody dq.lhs)} at @K@"]))

def genRules (kind : String) (ts : TSt) (pcx : Cx) (dqs : List VDefEq) : Bool × Tr :=
  dqs.foldl (genRuleStep kind ts pcx) (true, #[])

deriving instance DecidableEq for VDefEq

structure EtaSt where
  ts : TSt
  etas : Std.HashMap Name (Nat × Nat × Nat)
  etasV : Std.HashMap Name VDefEq
  ok : Bool
  tr : Tr
  done : List VDefEq := []

def etaIntern (ts : TSt) (etas : Std.HashMap Name (Nat × Nat × Nat)) (dup : Bool) (h : Name) (dq : VDefEq) :
    TSt × Std.HashMap Name (Nat × Nat × Nat) :=
  if dup then (ts, etas) else
    let (l, r, ts2) := internPair ts dq
    (ts2, match l, r with | .ok l, .ok r => etas.insert h (dq.uvars, l, r) | _, _ => etas)

def plainEtaStep (cfg : Cfg) (st : SwSt) (ctyI : Std.HashMap Name (Nat × Nat))
    (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))) (g : EtaSt) (dq : VDefEq) : EtaSt :=
  let dup := decide (dq ∈ g.done)
  let okI := dup || genRuleOk g.ts (st.cxL cfg ctyI st.shapes rules g.etas) dq
  let h := vhead (lamBody dq.rhs)
  let p := etaIntern g.ts g.etas dup h dq
  { ts := p.1, ok := g.ok && okI, done := if okI then dq :: g.done else g.done,
    etasV := g.etasV.insert h dq,
    etas := p.2,
    tr := bumpT g.tr s!"gen-eta-{if okI then "pass" else "fail"}" ++ (if okI then #[] else #[s!"GENFAIL eta {h} at @K@"]) }

def plainEtaRows (cfg : Cfg) (st : SwSt) (ctyI : Std.HashMap Name (Nat × Nat)) (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat))))
    (ts0 : TSt) (dqs : List VDefEq) : EtaSt :=
  (ShareCommon.shareCommon dqs).foldl (plainEtaStep cfg st ctyI rules)
    { ts := ts0, etas := st.etas, etasV := st.etasV, ok := true, tr := #[] }

/-! ## A plain block -/

def iotaStep (envR : VEnv) (p : TSt × Std.HashMap Name (Array (Option (Nat × Nat × Nat))) × Tr) (dq : VDefEq) :
    TSt × Std.HashMap Name (Array (Option (Nat × Nat × Nat))) × Tr :=
  let (l, r, ts2) := internPair p.1 dq
  let h := vhead (lamBody dq.lhs)
  let (slot, t) := ruleSlotP envR dq l r
  (ts2, p.2.1.insert h ((p.2.1.getD h #[]).push slot), p.2.2 ++ t)

def iotaSlots (envR : VEnv) (ts : TSt) (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))) (dqs : List VDefEq) :
    TSt × Std.HashMap Name (Array (Option (Nat × Nat × Nat))) × Tr :=
  dqs.foldl (iotaStep envR) (ts, rules, #[])

def rulesVAdd (m : Std.HashMap Name (Array VDefEq)) (dqs : List VDefEq) : Std.HashMap Name (Array VDefEq) :=
  (ShareCommon.shareCommon dqs).foldl (fun m dq => let h := vhead (lamBody dq.lhs); m.insert h ((m.getD h #[]).push dq)) m

def projShapeB (S : Name) (u : Nat) (fe : VExpr) : Bool :=
  match (lamSplit fe).1.reverse with
  | [] => false
  | A :: cs => decide (A = (varsL cs.length).foldl .app (.const S ((List.range u).map .param)))

def projIdStep (kp : Soulgem.Spec.KProfile) (b : SBlock) (ps : PSite) (env₁ : VEnv) (p : Array (Option Nat) × TSt × Tr) (i : Nat) :
    Array (Option Nat) × TSt × Tr :=
  let fe := Soulgem.Spec.lamTel (ps.tel.map Soulgem.Spec.consumeAnn) (ps.body kp i)
  let (j, ts1) := runTM p.2.1 (TM.u (M.ofV fe))
  match j with
  | .ok j =>
    if levelsWFB b.uvars fe && detB env₁ { uvars := b.uvars, lhs := fe, rhs := fe, type := default } &&
        projShapeB (b.types[0]!).name b.uvars fe then
      (p.1.push (some j), ts1, p.2.2)
    else (p.1.push none, ts1, p.2.2.push s!"PROJDETFAIL {b.recName 0} field {i}")
  | .error _ => (p.1.push none, ts1, p.2.2)

def projChkStep (b : SBlock) (pcx : Cx) (mark : Nat) (p : Array (Option Nat) × TSt × Tr) (j? : Option Nat) :
    Array (Option Nat) × TSt × Tr :=
  match j? with
  | none => (p.1.push none, p.2.1, p.2.2)
  | some j =>
    if (fresh p.2.1).u.s.rng j ≠ 0 ∨ (fresh p.2.1).u.s.lvl j ≠ 0 then
      (p.1.push none, p.2.1, p.2.2.push s!"PROJOPEN {b.recName 0}") else
    let (r1, ts1) := runTM (fresh p.2.1) (TM.u (M.check pcx M.depth 0 j))
    match r1 with
    | .ok _ =>
      match runTM ts1 (TM.u (M.compactTo mark #[])) with
      | (.ok _, ts2) => (p.1.push (some j), ts2, p.2.2)
      | (.error m, _) => (p.1.push none, p.2.1, p.2.2.push s!"PROJCOMPACTFAIL {b.recName 0}: {m}")
    | .error m => (p.1.push none, p.2.1, p.2.2.push s!"PROJCHKFAIL {b.recName 0}: {m}")

def sizeOcc (cap : Nat) : VExpr → Nat → Nat × Array Nat → Nat × Array Nat
  | e, k, acc =>
    if cap < acc.1 then acc else
    match e with
    | .bvar i => (acc.1 + 1, if k ≤ i then acc.2.modify (i - k) (· + 1) else acc.2)
    | .app f a => sizeOcc cap a k (sizeOcc cap f k (acc.1 + 1, acc.2))
    | .lam A b | .forallE A b => sizeOcc cap b (k + 1) (sizeOcc cap A k (acc.1 + 1, acc.2))
    | _ => (acc.1 + 1, acc.2)

def projTreeSize (cap : Nat) (b : SBlock) (c : SCtor) (tel : List VExpr) : Nat := Id.run do
  let sat := fun x => min x (cap + 1)
  let sz := fun e => (sizeOcc cap e 0 (0, #[])).1
  let nf := c.fields.length
  let telSz := sat (tel.foldl (fun a e => a + 1 + sz (consumeAnn e)) 0)
  let base := sat (4 * b.nparams + nf + 8 + c.fields.foldl (fun a f => a + sz (consumeAnn f.ty)) 0)
  let fs := (List.range nf).toArray.map fun i => sizeOcc cap (c.fields[i]!).ty 0 (0, Array.replicate i 0)
  let dep := fs.map fun p => p.2.any (0 < ·)
  let mut t : Array Nat := #[]
  let mut tot := 0
  for i in [0:nf] do
    let (s, occ) := fs[i]!
    let substF := (List.range i).all fun j => occ[j]! == 0 || !dep[i - 1 - j]!
    let F := if !dep[i]! then s
      else if b.large && b.level.isNeverZero && !substF then sat (base + s)
      else sat (s + (List.range i).foldl (fun a j => a + occ[j]! * (t[i - 1 - j]! - 1)) 0)
    t := t.push (sat (base + F))
    tot := sat (tot + telSz + t[i]!)
  return tot

def projTreeMax : Nat := 1_960_000

def projPhase (cfg : Cfg) (st : SwSt) (ts : TSt) (b : SBlock) (env₁ : VEnv) : TSt × Std.HashMap Name (Nat × Array (Option Nat)) × Tr :=
  match siteOfBlock cfg.km.prof (b.types[0]!).name (RBlock.plain b) with
  | some (.block b' c') =>
    if (b.types[0]!).name != `Nonempty then
      if projTreeSize projTreeMax b' c' (PSite.block b' c').tel ≤ projTreeMax then
        let ps : PSite := .block b' c'
        let (ids, ts1, tr1) := (List.range ps.nfields).foldl (projIdStep cfg.km.prof b ps env₁) (#[], ts, #[])
        let mark := ts1.u.s.size
        let (ids', ts2, tr2) := ids.foldl (projChkStep b (st.cx cfg) mark) (#[], ts1, #[])
        if ids'.any (·.isSome) then
          (ts2, st.projs.insert (b.recName 0) (b.uvars, ids'), tr1 ++ tr2 ++ bumpT #[] "proj-templates")
        else (ts2, st.projs, tr1 ++ tr2)
      else (ts, st.projs, bumpT #[] "proj-skip")
    else (ts, st.projs, #[])
  | _ => (ts, st.projs, #[])

def plainShapesNo (kp : Soulgem.Spec.KProfile) (st1 : SwSt) (b : SBlock) : Std.HashMap Name Search.RecShape :=
  ((recConsts kp b).map (·.1)).foldl (fun m c => m.erase c) st1.shapes

@[inline] def plainG1 (cfg : Cfg) (st1 : SwSt) (tys : List InductiveType) (b : SBlock) : GenSt :=
  genConsts cfg st1 (plainShapesNo cfg.km.prof st1 b) "rec"
    { ts := (addTyAll st1.ts st1.cty (typeConsts b ++ ctorConsts b)).1, cty := (addTyAll st1.ts st1.cty (typeConsts b ++ ctorConsts b)).2,
      ok := plainRefusedB cfg.km.prof tys b, tr := #[] } (recConsts cfg.km.prof b)

@[inline] def plainIotaOk (cfg : Cfg) (st1 : SwSt) (tys : List InductiveType) (b : SBlock) : Bool × Tr :=
  genRules "iota" (plainG1 cfg st1 tys b).ts
    (st1.cxL cfg (plainG1 cfg st1 tys b).cty (plainShapesNo cfg.km.prof st1 b) st1.rules st1.etas) (iotaList cfg.km.prof b)

@[inline] def plainSlots (cfg : Cfg) (st1 : SwSt) (senv₁ : VEnv) (tys : List InductiveType) (b : SBlock) :=
  iotaSlots senv₁ (plainG1 cfg st1 tys b).ts st1.rules (iotaList cfg.km.prof b)

@[inline] def plainEtaG (cfg : Cfg) (st1 : SwSt) (senv₁ : VEnv) (tys : List InductiveType) (b : SBlock) : EtaSt :=
  plainEtaRows cfg st1 (plainG1 cfg st1 tys b).cty (plainSlots cfg st1 senv₁ tys b).2.1 (plainSlots cfg st1 senv₁ tys b).1
    (plainEtas cfg.km.prof tys b)

@[inline] def plainSt2 (cfg : Cfg) (st1 : SwSt) (e : KDecl) (senv₁ : VEnv) (tys : List InductiveType) (b : SBlock) : SwSt :=
  let r := RBlock.plain b
  let ix₀ := (st1.ix.addE e).addR r
  let ix' : Ix := { ix₀ with con := conAdd ix₀.con (plainEnvK cfg.km.prof tys b senv₁) (plainNames b) }
  let sn' : Snap ix'.con ix'.dv st1.lz := (st1.sn.addK e (Thunk.pure (kValE e))).reCon ix'.con (plainNames b) fun c hc => by
    show (conAdd (st1.ix.addEWith e _).con _ _).find? c = _
    rw [conAdd_find?, ite_eq_right hc, Ix.addEWith_con]
  let (tsC, ctyF) := addTyAll (plainEtaG cfg st1 senv₁ tys b).ts (plainG1 cfg st1 tys b).cty
    ((plainNames b).filterMap fun nm => (ix'.con.find? nm).map (nm, ·))
  { st1 with
    ts := tsC, ix := ix', sn := sn', env := envOf cfg.base ix'.con ix'.dv st1.lz sn', rsRev := r :: st1.rsRev, rsF := st1.rsF ++ [r], rsF_eq := (by rw [List.reverse_cons, st1.rsF_eq]),
    rcl := st1.rcl && [r].all (recClB st1.rclP), rclOK := rclOK_prepend st1.rclOK,
    Erev := e :: st1.Erev, rulesV := rulesVAdd st1.rulesV (iotaList cfg.km.prof b ++ plainEtas cfg.km.prof tys b),
    rules := (plainSlots cfg st1 senv₁ tys b).2.1, etasV := (plainEtaG cfg st1 senv₁ tys b).etasV,
    etas := (plainEtaG cfg st1 senv₁ tys b).etas, cty := ctyF }

def plainBlock (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (b : SBlock) : Bool × SwSt × Tr :=
  let names := tys.map (·.name)
  let okS := plainSpecB cfg.km linkFuel st.ix spP st.env st.rs lps nps tys e.recs b
  let allNames := (typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)
  let okN := namesAbsentB st.ix cfg.base allNames && namesNodupB allNames && allNames.all (!isLitVB ·)
  let okF := !st.litOn || blockFreeB cfg.km.prof b
  let okW := checkWFU b st.env (st.cx cfg) (fresh st.ts).u
  let (okL, ts1, trL) := letPhase cfg st lps tys b
  let st1 : SwSt := { st with ts := ts1 }
  let trPre := bumpT (bumpT (bumpT #[] s!"spec-plain-{okS}") s!"fresh-{okN}") s!"plain-wf-{okW}" ++
    (if okS then #[] else #[s!"SPECFAIL plain {names} at @K@"]) ++
    (if okN then #[] else #[s!"FRESHFAIL plain {names} at @K@"]) ++
    (if okF then #[] else #[s!"TEMPLFREE block refused {names} at @K@"]) ++ trL ++
    #[s!"#row plain\t{names}\t{if okW then "pass" else "fail"}\t@US@\t0\t{ts1.u.s.size}"]
  match b.add cfg.km.prof st1.env with
  | none =>
    (false, st1, bumpT trPre "SBlock.add-refused" ++ #[s!"#row plain\t{names}\tfail:SBlock.add\t@US@\t0\t{ts1.u.s.size}"])
  | some env₁ =>
    let refOk := plainRefusedB cfg.km.prof tys b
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

def freezeTs (st : SwSt) : SwSt := { st with ts := (runTM st.ts (TM.u M.freeze)).2 }

def plainRow (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (lps : List Name) (nps : Nat) (tys : List InductiveType) :
    Bool × SwSt × Tr :=
  match buildK cfg.km.prof linkFuel st.ix.look (st.ix.kv cfg.km) (typeOfEnvV (st.ix.kv cfg.km).small st.env) st.rs lps nps tys with
  | none =>
    (false, st, bumpT #[] "buildK-refused" ++ #[s!"#row plain\t{tys.map (·.name)}\tfail:buildK\t0\t0\t{st.ts.u.s.size}"])
  | some b => plainBlock cfg st e spP lps nps tys b


/-! ## A nested block -/

def SwSt.idxP (st : SwSt) (cfg : Cfg) : Name → Bool := fun c => (st.ix.con.find? c).isSome || (cfg.base.constants c).isSome


/-! Spec's nested checks with `elimK`'s freshness test as a parameter. -/

def stagesNestedBP (p : Name → Bool) (sp : SpS) (ix : Ix) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Bool :=
  match (elimK ix.ik.find? p lps nps tys (recOvK recs tys nps)).toOption with
  | some et => stagesNestedKP sp.ok et
  | none => false

def nestedSpecBP (km : Soulgem.SpecK.KMode) (p : Name → Bool) (n : Nat) (ix : Ix) (sp : SpS) (env : VEnv) (rs : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) (tr : Translated) (b : SBlock) (nuser : Nat) : Bool :=
  levelPinT km n ix env rs lps tys b.level && nestedPinT km n ix env rs lps nps tys recs tr b nuser &&
    uniformK lps nps tys && stagesNestedBP p sp ix lps nps tys recs && blockNamesNestedB km.prof tr b nuser

theorem nestedSpecBP_eq {km : Soulgem.SpecK.KMode} (n : Nat) (ix : Ix) (sp : SpS) (env : VEnv) (rs : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) (tr : Translated) (b : SBlock) (nuser : Nat) :
    nestedSpecB km n ix sp env rs lps nps tys recs tr b nuser =
      nestedSpecBP km (fun c => (env.constants c).isSome) n ix sp env rs lps nps tys recs tr b nuser := rfl

def nestedTP (km : Soulgem.SpecK.KMode) (p : Name → Bool) (ix : Ix) (env : VEnv) (rec : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) : Option (UDecl × Translated × SBlock × List Fam) := do
  let kv := ix.kv km
  let typeOf := typeOfEnvV kv.small env
  let ud ← udOfK km.prof linkFuel ix.look kv typeOf rec lps nps tys
  let et ← (elimK ix.ik.find? p lps nps tys (recOvK recs tys nps)).toOption
  let b ← buildK km.prof linkFuel ix.look kv typeOf rec lps nps et.types
  guard (ud.types.length ≤ b.types.length)
  let (Ps, _) ← tys.head?.bind fun t => paramsK nps t.type
  let typeOf' : Name → Option (List Name × Expr) := fun c =>
    match et.types.find? (·.name == c) with
    | some t => some (lps, t.type)
    | none => typeOf c
  let aux ← et.aux.mapM fun (k, a) => do
    return ({ key := ← trF km.prof ix.look kv typeOf' rec lps linkFuel (Ps.map (·.2.1)).reverse k, name := a } : Aux)
  guard (aux.all fun a => match (headArgs a.key).1 with
    | .const C _ => (RBlock.find (ix.rl C) C).isSome
    | _ => false)
  let tr := trOfK ud b aux
  let certs ← et.aux.mapM fun (k, _) =>
    certK km.prof ix.look kv typeOf' rec lps linkFuel (Ps.map (·.2.1)).reverse tys tr b ud.types.length k
  return (ud, tr, b, familiesForK km.prof rec tr b ud.types.length fun g => (certs[g]?).bind id)

theorem nestedTP_eq {km : Soulgem.SpecK.KMode} (ix : Ix) (env : VEnv) (rec : List RBlock) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) :
    nestedT km ix env rec lps nps tys recs = nestedTP km (fun c => (env.constants c).isSome) ix env rec lps nps tys recs := rfl

def stepNestedTP (km : Soulgem.SpecK.KMode) (p : Name → Bool) (base : VEnv) (zI : NT Unit) (t : LT) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) : Option LT :=
  match nestedTP km p t.ix t.s.env t.s.rs lps nps tys recs with
  | some (ud, tr, b, _) =>
    if !tr.aux.isEmpty && !notNestedP t.ix.np nps tys &&
        (b.types.take ud.types.length).map (·.name) == tys.map (·.name) && decide (ud.types.length ≤ b.ntypes) &&
        tys.all (fun ty =>
        goodF (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) ty.type &&
        ty.ctors.all fun c => goodF (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) c.type) &&
        indKClosedB (fun c => PAtBT zI t.ix t.s.env c || (tys.map (·.name)).contains c) t.s.E &&
        auxRecsB (PAtBT zI t.ix t.s.env) tr then
      match addNested km.prof tr b ud.types.length t.s.env with
      | some env₁ =>
        let k : KDecl := ⟨.inductDecl lps nps tys false, recs⟩
        let r : RBlock := { b := b, nuser := ud.types.length, tr := tr }
        let env' := addCertified km.prof tr b ud.types.length t.s.rs [] env₁
        let ix₀ := ((t.ix.addE k).addR r).addQ (nestedIotas km.prof tr b ud.types.length)
        let ix' := { ix₀ with con := conAdd ix₀.con env' (nestedNames km.prof tr b ud.types.length) }
        let env₂ := reix base ix'.con env'
        if checkAtT km zI ix' env₂ (rbNames km.prof r ++ checkNames) then
          some ⟨⟨t.s.E ++ [k], env₂, t.s.rs ++ [r], t.s.ds ++ nestedIotas km.prof tr b ud.types.length⟩, ix'⟩
        else none
      | none => none
    else none
  | none => none

theorem stepNestedTP_eq {km : Soulgem.SpecK.KMode} (base : VEnv) (zI : NT Unit) (t : LT) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) :
    stepNestedT km base zI t lps nps tys recs =
      stepNestedTP km (fun c => (t.s.env.constants c).isSome) base zI t lps nps tys recs := rfl

def nestedNs (kp : Soulgem.Spec.KProfile) : Option (UDecl × Translated × SBlock × List Fam) → List Name
  | some (ud, tr, b, _) => nestedNames kp tr b ud.types.length
  | none => []

theorem stepNestedTP_ix {km : KMode} {p : Name → Bool} {base : VEnv} {zI : NT Unit} {t t' : LT} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} (h : stepNestedTP km p base zI t lps nps tys recs = some t') :
    t'.ix.dv = t.ix.dv ∧ ∀ c, c ∉ nestedNs km.prof (nestedTP km p t.ix t.s.env t.s.rs lps nps tys recs) →
      t'.ix.con.find? c = t.ix.con.find? c := by
  unfold stepNestedTP at h
  split at h
  · rename_i ud tr b fams hnt
    dsimp only at h
    split at h
    · split at h
      · split at h
        · cases h
          refine ⟨rfl, fun c hc => ?_⟩
          rw [hnt] at hc
          show (conAdd _ _ _).find? c = _
          change c ∉ nestedNames km.prof tr b ud.types.length at hc
          rw [conAdd_find?, ite_eq_right hc]; rfl
        · cases h
      · cases h
    · cases h
  · cases h

/-- The snapshot after a nested step: the block's constants read from the step's index. -/
def nestedSn (km : KMode) {p : Name → Bool} {base : VEnv} {zI : NT Unit} {t t' : LT} {lz : Lazy} (sn : Snap t.ix.con t.ix.dv lz)
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} (nt : Option (UDecl × Translated × SBlock × List Fam))
    (hnt : nt = nestedTP km p t.ix t.s.env t.s.rs lps nps tys recs)
    (h : stepNestedTP km p base zI t lps nps tys recs = some t') : Snap t'.ix.con t'.ix.dv lz :=
  ⟨sn.t.reCon t'.ix.con (nestedNs km.prof nt), by
    subst hnt; rw [(stepNestedTP_ix h).1]; exact (sn.reCon _ _ (stepNestedTP_ix h).2).ok⟩

def hasProjE : Expr → Bool
  | .proj .. => true
  | .app f a => hasProjE f || hasProjE a
  | .lam _ t b _ => hasProjE t || hasProjE b
  | .forallE _ t b _ => hasProjE t || hasProjE b
  | .letE _ t v b _ => hasProjE t || hasProjE v || hasProjE b
  | .mdata _ e => hasProjE e
  | _ => false

def imgItems1 (cfg : Cfg) (st : SwSt) (lps : List Name) (tys : List InductiveType) : List (Name × TCx × Expr) :=
  tys.map fun t => (t.name, st.tcx cfg lps, t.type)

def imgItems2 (tcxC : TCx) (tys : List InductiveType) : List (Name × TCx × Expr) :=
  tys.flatMap fun t => t.ctors.map fun c => (c.name, tcxC, c.type)

def imgPhase (cfg : Cfg) (st : SwSt) (lps : List Name) (tys : List InductiveType) (b : SBlock) : Bool × TSt × Tr :=
  let (ok1, ts1, tr1) := trFold cfg.km.prof cfg.srcBase "ud-image" "UDIMAGE" (imgItems1 cfg st lps tys) st.ts
  match b.withTypes st.env with
  | some envC =>
    let (tsA, ctyA) := addTyAll ts1 st.cty (typeConsts b)
    let (ok2, ts2, tr2) := trFold cfg.km.prof cfg.srcBase "ud-image" "UDIMAGE" (imgItems2 (letTcxC cfg st lps envC ctyA) tys) tsA
    (ok1 && ok2, ts2, tr1 ++ tr2)
  | none => (false, ts1, tr1 ++ #["UDIMAGE refused: b.withTypes at @K@"])

def nUserBlk (b : SBlock) (nu : Nat) : SBlock := { b with types := b.types.take nu }

def nConsts (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nu : Nat) : List (Name × VConstant) :=
  nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts kp tr b nu

def nShapesNo (kp : Soulgem.Spec.KProfile) (st1 : SwSt) (tr : Translated) (b : SBlock) (nu : Nat) : Std.HashMap Name Search.RecShape :=
  ((nRecConsts kp tr b nu).map (·.1)).foldl (fun m c => m.erase c) st1.shapes

def nestedG1 (cfg : Cfg) (st1 : SwSt) (tr : Translated) (b : SBlock) (nu : Nat) : GenSt :=
  genConsts cfg st1 (nShapesNo cfg.km.prof st1 tr b nu) "nconst" { ts := st1.ts, cty := st1.cty, ok := true, tr := #[] } (nConsts cfg.km.prof tr b nu)

def nestedIotaOk (cfg : Cfg) (st1 : SwSt) (tr : Translated) (b : SBlock) (nu : Nat) : Bool × Tr :=
  genRules "niota" (nestedG1 cfg st1 tr b nu).ts
    (st1.cxL cfg (nestedG1 cfg st1 tr b nu).cty (nShapesNo cfg.km.prof st1 tr b nu) st1.rules st1.etas) (nestedIotas cfg.km.prof tr b nu)

def nestedLetP (cfg : Cfg) (st : SwSt) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec)
    (b : SBlock) : Bool × TSt × Tr :=
  match elimK st.ix.ik.find? (st.idxP cfg) lps nps tys (recOvK recs tys nps) with
  | .ok et => letPhase cfg st lps et.types b
  | .error _ => (true, st.ts, #[])

def nestedSt0 (cfg : Cfg) (st : SwSt) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec)
    (b : SBlock) : SwSt := { st with ts := (nestedLetP cfg st lps nps tys recs b).2.1 }

def nestedImg (cfg : Cfg) (st : SwSt) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec)
    (b : SBlock) (nu : Nat) : Bool × TSt × Tr :=
  imgPhase cfg (nestedSt0 cfg st lps nps tys recs b) lps tys (nUserBlk b nu)

def nestedSt1 (cfg : Cfg) (st : SwSt) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec)
    (b : SBlock) (nu : Nat) : SwSt := { st with ts := (nestedImg cfg st lps nps tys recs b nu).2.1 }

def nestedGenRow (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (ud : UDecl) (tr : Translated) (b : SBlock) (nfams : List Fam) : Bool × TSt × Tr :=
  let names := tys.map (·.name)
  let nu := ud.types.length
  let okS := nestedSpecBP cfg.km (st.idxP cfg) linkFuel st.ix spP st.env st.rs lps nps tys e.recs tr b nu
  let namesB := (typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)
  let okN := namesAbsentB st.ix cfg.base (namesB ++ (nConsts cfg.km.prof tr b nu).map (·.1)) && namesNodupB namesB &&
    namesNodupB ((nConsts cfg.km.prof tr b nu).map (·.1))
  let okV := (namesB ++ (nConsts cfg.km.prof tr b nu).map (·.1)).all fun x => !isLitVB x && !IsLitNameG x
  let okF := !st.litOn || nestFreeB cfg.km.prof tr b nu
  let okL := (nestedLetP cfg st lps nps tys e.recs b).1
  let okU := (nestedImg cfg st lps nps tys e.recs b nu).1
  let st1 := nestedSt1 cfg st lps nps tys e.recs b nu
  let genOk0 := (piGen cfg.km.prof tys { b, nuser := nu, tr : RBlock }).isEmpty && (certTypings cfg.km.prof tr b nu st.rs nfams).isEmpty
  let dataOk := nestedDataB cfg.km.prof tr b nu
  let auxOk := !b.large || Lean4Lean.VEnv.Glued.nestedAuxB cfg.km.prof tr b nu (Lean4Lean.VEnv.Glued.allConts st.rs)
  let uvOk := !b.large || userOkB tr b nu (st.cx cfg) (fresh st.ts).u
  let tamper : SBlock := { b with types := b.types.map fun t => { t with ctors := t.ctors.map fun c =>
    { c with fields := c.fields.map fun f => { f with sort := .zero } } } }
  let ctlAux := b.large && !Lean4Lean.VEnv.Glued.nestedAuxB cfg.km.prof tr b nu []
  let ctlUv := b.large && !userOkB tr tamper nu (st.cx cfg) (fresh st.ts).u
  let g1 := nestedG1 cfg st1 tr b nu
  let (okIo, trIo) := nestedIotaOk cfg st1 tr b nu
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
    (if auxOk then #[] else (Lean4Lean.VEnv.Glued.nestedAuxWhy cfg.km.prof tr b nu (Lean4Lean.VEnv.Glued.allConts st.rs)).toArray.map fun w => s!"NESTAUXWHY {names} at @K@: {w}") ++
    (if b.large then #[s!"CONTROL nested-aux-no-container refused {ctlAux} (expect true) {names}", s!"CONTROL nested-uv-bad-sort refused {ctlUv} (expect true) {names}"] else #[]) ++
    (if uvOk then #[] else #[s!"NESTUV refused {names} at @K@"]) ++ g1.tr ++ trIo ++
    #[s!"#row nested-gen\t{names}\t{if genOk then "pass" else "fail"}\t0\t0\t{g1.ts.u.s.size}"]
  (okS && okN && okV && okF && okL && genOk, g1.ts, trAll)

def nestedEnv (cfg : Cfg) (st : SwSt) (t' : LT) : VEnv := withLazy (reix cfg.base t'.ix.con cfg.base) st.lz

def nestedAdd (cfg : Cfg) (st : SwSt) (e : KDecl) (t' : LT) (ts1 : TSt) : TSt × Std.HashMap Name (Nat × Nat) :=
  addTyAll ts1 st.cty ((declNamesK e).filterMap fun nm => ((nestedEnv cfg st t').constants nm).map (nm, ·))

def nestedSlots (cfg : Cfg) (st : SwSt) (e : KDecl) (t' : LT) (ts1 : TSt) :=
  iotaSlots (nestedEnv cfg st t') (nestedAdd cfg st e t' ts1).1 st.rules t'.s.ds

def nestedSt2 (cfg : Cfg) (st : SwSt) (e : KDecl) (t' : LT) (ts1 : TSt) (sn' : Snap t'.ix.con t'.ix.dv st.lz) : SwSt × Tr :=
  let st2 : SwSt := { st with ts := (nestedSlots cfg st e t' ts1).1, ix := t'.ix, sn := sn', env := envOf cfg.base t'.ix.con t'.ix.dv st.lz sn', rsRev := (t'.s.rs.drop st.rs.length).reverse ++ st.rsRev, rsF := st.rsF ++ t'.s.rs.drop st.rs.length, rsF_eq := (by rw [List.reverse_append, List.reverse_reverse, st.rsF_eq]), rcl := st.rcl && (t'.s.rs.drop st.rs.length).all (recClB st.rclP),rclOK := rclOK_prepend st.rclOK, Erev := e :: st.Erev, cty := (nestedAdd cfg st e t' ts1).2, rules := (nestedSlots cfg st e t' ts1).2.1, rulesV := rulesVAdd st.rulesV t'.s.ds }
  (st2, (nestedSlots cfg st e t' ts1).2.2)

def nestedRow (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (lps : List Name) (nps : Nat) (tys : List InductiveType) :
    Bool × SwSt × Tr :=
  let names := tys.map (·.name)
  let nt := nestedTP cfg.km (st.idxP cfg) st.ix st.env st.rs lps nps tys e.recs
  let wf := match nt with
    | some (ud, tr, b, fams) => nestedWFU cfg.km.prof tr b ud.types.length st.rs st.env ud fams (st.cx cfg) (fresh st.ts).u
    | none => false
  let trWf := bumpT #[] s!"nested-wf-{wf}" ++
    (if wf then #[] else #[s!"NESTWF {names} at @K@ fails: {match nt with
      | some (ud, tr, b, fams) => nestedWhy cfg.km.prof tr b ud.types.length st.rs st.env ud fams (st.cx cfg) (fresh st.ts).u
      | none => ["nestedT cfg.km"]}"])
  match hs : stepNestedTP cfg.km (st.idxP cfg) cfg.base cfg.zI ⟨⟨st.Erev.reverse, st.env, st.rs, []⟩, st.ix⟩ lps nps tys e.recs with
  | none =>
    (false, st, trWf ++ bumpT #[] "nested-step-refused" ++
      #[s!"#row nested\t{names}\tfail:stepNestedT\t@US@\t0\t{st.ts.u.s.size}"])
  | some t' =>
    let trRow := trWf ++ #[s!"#row nested\t{names}\t{if wf then "pass" else "fail"}\t@US@\t0\t{st.ts.u.s.size}"]
    let (okG, ts1, trG) := match nt with
      | some (ud, tr, b, nfams) => nestedGenRow cfg st e spP lps nps tys ud tr b nfams
      | none => (false, st.ts, #[])
    let (st2, trS) := nestedSt2 cfg st e t' ts1 (nestedSn cfg.km st.sn nt rfl hs)
    (wf && okG, st2, trRow ++ trG ++ trS)

/-! ## The literal rows -/

def templAvail (st : SwSt) (d : VDefEq) : List VDefEq :=
  (st.rulesV.getD (vhead (lamBody d.lhs)) #[]).toList ++ (st.etasV[vhead (lamBody d.rhs)]?).toList ++
    (match st.dfsV[vhead (lamBody d.lhs)]? with | some th => th.get.toList | none => [])

def templChk (st : SwSt) : Bool := templCoreB st.env (templAvail st) || templCoreB438 st.env (templAvail st)

def templRow (st : SwSt) (e : KDecl) (eid : Array Nat) : Bool × SwSt × Tr :=
  let first := !st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty
  let okT := !first || templChk st
  let trT := if first then bumpT #[s!"TEMPLCORE {okT} at @K@"] s!"templ-core-{okT}" else #[]
  let st1 := { st with litOn := st.litOn || first }
  let okF := !st1.litOn || (declNamesK e).all templFreeB
  let trF := if st1.litOn then bumpT (if okF then #[] else #[s!"TEMPLFREE refused at @K@: {declNamesK e}"]) s!"templ-free-{okF}" else #[]
  (okT && okF, st1, trT ++ trF)

theorem litCon_find? (c : Name) : ∀ (sls : List String) (con : NT VConstant), c ∉ sls.map litName →
    (sls.foldl (fun m sl => m.insert (litName sl) { uvars := 0, type := strTy }) con).find? c = con.find? c
  | [], _, _ => rfl
  | s :: sls, con, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, litCon_find? c sls _ h.2, NT.find?_insert, ite_eq_right (fun e => h.1 e.symm)]

def litIntro (cfg : Cfg) (st : SwSt) (sls : List String) : SwSt :=
  { st with
    litIn := sls.foldl (fun m sl => m.insert sl) st.litIn,
    litPend := sls.foldl (fun a sl => a.push sl) st.litPend,
    cty := sls.foldl (fun m sl => m.insert (litName sl) (0, cfg.strTP)) st.cty,
    sn := st.sn.reCon _ (sls.map litName) fun c hc => litCon_find? c sls st.ix.con hc,
    ix := { st.ix with con := sls.foldl (fun m sl => m.insert (litName sl) { uvars := 0, type := strTy }) st.ix.con } }

def litS2 (cfg : Cfg) (st : SwSt) (sls : List String) : SwSt :=
  let s1 := litIntro cfg st sls
  { s1 with env := envOf cfg.base s1.ix.con s1.ix.dv s1.lz s1.sn }

def chrId (m : Std.HashMap Nat Nat) (n : Nat) : M Nat :=
  match m[n]? with
  | some i => pure i
  | none => M.ofV (templChar n)

/-- `ofV (templChars cs)` with each character's node read from `m`, which the result extends. -/
def templCharsM : List Char → Std.HashMap Nat Nat → M (Nat × Std.HashMap Nat Nat)
  | [], m => do return (← M.ofV (.app (.const ``List.nil [.zero]) charTy), m)
  | c :: cs, m => do
    let h ← M.ofV (.app (.const ``List.cons [.zero]) charTy)
    let i ← chrId m c.toNat
    let g ← M.intern (.app h i)
    let (t, m) ← templCharsM cs (m.insertIfNew c.toNat i)
    return (← M.intern (.app g t), m)

def strCM (sl : String) (m : Std.HashMap Nat Nat) : M (Nat × Std.HashMap Nat Nat) := do
  let f ← M.ofV (.const ``String.ofList [])
  let (a, m) ← templCharsM sl.toList m
  return (← M.intern (.app f a), m)

def litEquate (st : SwSt) (sl : String) : Bool × SwSt :=
  match runTM (fresh st.ts) (TM.u (M.intern (.const (litName sl) []))) with
  | (.ok l, ts1) =>
    match runTM ts1 (TM.u (strCM sl st.chr)) with
    | (.ok (rr, m), ts2) =>
      let s1 : SwSt := { st with ts := ts2, chr := m, defs := st.defs.insert (litName sl) (0, l, rr) }
      (true, { s1 with dfsV := st.dfsV.insert (litName sl) (Thunk.mk fun _ => some (litRule sl)) })
    | (.error _, _) => (false, st)
  | (.error _, _) => (false, st)

def litEqMax : Nat := 65536

def litEquatable (env : VEnv) (sl : String) : Bool := decide (sl.utf8ByteSize ≤ litEqMax) && litReadyGFast env sl

def litRow (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : Bool × SwSt × Tr :=
  let newLits := (declLitsS st.ts.src e.decl eid).filter (!st.litIn.contains ·)
  let s2 := litS2 cfg st newLits
  let ready := s2.litPend.filter (litEquatable s2.env ·)
  let s3 := { s2 with litPend := s2.litPend.filter (!litEquatable s2.env ·) }
  let (ok, s4) := ready.toList.foldl (fun (p : Bool × SwSt) sl => let (b, s) := litEquate p.2 sl; (p.1 && b, s)) (true, s3)
  (ok, s4, ready.toList.foldl (fun tr _ => bumpT tr "lit-equated") #[])

/-! ## An entry -/

def natRow (st : SwSt) : SwSt × Tr :=
  if !st.natIn && decide (NatRec st.rs) then ({ st with natIn := true }, #["NATIN at @K@"]) else (st, #[])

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

def initSw (km : KMode) (base : VEnv) (ts0 : TSt) (kenv0 : MetaEnv) : Option (SwSt × Nat) × Tr :=
  let (ts1, rules, tr) := iotaSlots base ts0 {} Soulgem.Core.coreDefeqs
  let (strTP, ts2) := runTM ts1 (TM.u (M.ofV strTy))
  match strTP with
  | .error _ => (none, tr.push "STOP String's type")
  | .ok strTP =>
    let shp : Std.HashMap Name Search.RecShape := ({} : Std.HashMap Name Search.RecShape).insert ``Quot.lift { nPre := 5, ni := 0, rules := [(``Quot.mk, 2, 1)] }
    let s0 : SwSt := { ts := ts2, ix := Ix.empty, sp := SpS.empty, env := base, rsRev := [], rsF := [], rsF_eq := rfl, Erev := [], kenv := kenv0, shapes := shp, cty := {}, defs := {}, rules := rules, etas := {}, projs := {}, dfsV := {}, lz := .nil, sn := Snap.empty, rulesV := rulesVAdd {} Soulgem.Core.coreDefeqs, etasV := {}, fams := [], litIn := {}, litPend := #[], natIn := false, rclP := km.prof, rcl := true,rclOK := fun _ r hr => by simp at hr, litOn := false }
    (some (s0, strTP), tr)


/-- The Spec_K mode of a decoded export: its profile, and under stated flags each type's `hasLargeElim`. -/
def _root_.Sgcheck.Dec.kmode (d : Dec) : KMode :=
  if d.profile.statedFlags then
    let t := d.iflags.foldl (fun t (p : Name × IndFlags) => t.insert p.1 p.2.hasLargeElim) (NT.nil : NT Bool)
    ⟨d.profile, fun n => (t.find? n).getD true⟩
  else KMode.k436

def kenvOf (d : Dec) : MetaEnv :=
  { kp := d.profile, hasEta := d.iflags.foldl (fun s (n, f) => if f.hasEta then s.insert n else s) {} }

def initSt (d : Dec) (cap : Nat) (memoR : IO.Ref Search.MemoTbl) (zI : NT Unit) (axs : List Name := []) :
    Except String (Cfg × SwSt) :=
  let km := d.kmode
  let base := Core.coreEnvK km.prof
  match (initSw km base { u := St.init {}, src := srcOf d } (kenvOf d)).1 with
  | none => .error "initial state"
  | some (st, strTP) => .ok ({ base, cap, strTP, srcBase := st.ts.src.size, memoR, zI, axs, km }, st)

def foldRows (cfg : Cfg) (log : List (KDecl × Array Nat)) (st : SwSt) : Bool × SwSt :=
  log.foldl (fun (p : Bool × SwSt) x => let r := entryRow cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)) (true, st)

end Sgcheck.U.Sweep
