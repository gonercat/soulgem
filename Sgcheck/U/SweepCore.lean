module

public import Sgcheck.U.Snap
public meta import Sgcheck.U.SweepTab
public import Sgcheck.U.TabClosed
public import Soulgem.SpecK.Pin438.NatOps.FuelHoleData
public import Sgcheck.U.Holes434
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
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.Name
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
public import Soulgem.SpecK.NatOps.NumBits
public import Soulgem.SpecK.NatOps.NumEntry
public import Soulgem.SpecK.NatOps.NumGcd
public import Soulgem.SpecK.NatOps.NumShift

@[expose] public section

/-! # The sweep as a pure fold -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

/-- Trace lines; a line `#cnt KEY` is a counter bump. -/
abbrev Tr := Array String

structure Cfg where
  base : VEnv
  cap : Nat
  strTP : Nat
  srcBase : Nat
  memoR : IO.Ref Search.MemoTbl
  zI : NT Unit
  axs : List Name := []
  km : KMode

/-- The sweep's state, threaded through `foldRows`. -/
structure SwSt where
  ts : TSt
  ix : Ix
  sp : SpS
  env : VEnv
  rsRev : List RBlock
  rsF : List RBlock
  rsF_eq : rsF = rsRev.reverse
  Erev : List KDecl
  kenv : MetaEnv
  shapes : Std.HashMap Name Search.RecShape
  cty : Std.HashMap Name (Nat × Nat)
  defs : Std.HashMap Name (Nat × Nat × Nat)
  rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))
  etas : Std.HashMap Name (Nat × Nat × Nat)
  projs : Std.HashMap Name (Nat × Array (Option Nat))
  dfsV : Std.HashMap Name (Thunk (Option VDefEq))
  lz : Lazy
  sn : Snap ix.con ix.dv lz
  rulesV : Std.HashMap Name (Array VDefEq)
  etasV : Std.HashMap Name VDefEq
  fams : List NatOps.NumFam
  litIn : Std.HashSet String
  litPend : Array String
  natIn : Bool
  rclP : Soulgem.Spec.KProfile
  rcl : Bool
  rclOK : rcl = true → ∀ r ∈ rsRev, recClB rclP r = true
  litOn : Bool
  chr : Std.HashMap Nat Nat := {}

/-- The blocks in admission order; stored reversed so each extension shares the earlier list. -/
def SwSt.rs (st : SwSt) : List RBlock := st.rsRev.reverse

@[csimp] theorem SwSt.rs_eq_rsF : @SwSt.rs = @SwSt.rsF := funext fun st => st.rsF_eq.symm

theorem SwSt.rclOK_rs (st : SwSt) : st.rcl = true → ∀ r ∈ st.rs, recClB st.rclP r = true :=
  fun h r hr => st.rclOK h r (List.mem_reverse.1 hr)

theorem rclOK_prepend {kp : Soulgem.Spec.KProfile} {rsRev xs : List RBlock} {a : Bool}
    (h : a = true → ∀ r ∈ rsRev, recClB kp r = true) :
    (a && xs.all (recClB kp)) = true → ∀ r ∈ xs.reverse ++ rsRev, recClB kp r = true := by
  intro hb r hr
  rw [Bool.and_eq_true] at hb
  rcases List.mem_append.1 hr with hr | hr
  · exact List.all_eq_true.1 hb.2 r (List.mem_reverse.1 hr)
  · exact h hb.1 r hr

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

def lazyTy (km : Soulgem.SpecK.KMode) (st : SwSt) (lps : List Name) (tyE : Expr) : Thunk (Option VExpr) :=
  let (lk, kvk, envk, rsRev) := (st.ix.look, st.ix.kv km, st.env, st.rsRev)
  Thunk.mk fun _ => ShareCommon.shareCommon (trF km.prof lk kvk (typeOfEnvV kvk.small envk) rsRev.reverse lps linkFuel [] tyE)

theorem kv_low (km : KMode) (ix : Ix) : Ix.kv km ⟨.nil, .nil, ix.ind, ix.rc, .nil, .nil⟩ = ix.kv km := rfl

def lazyTyC (km : Soulgem.SpecK.KMode) (st : SwSt) (lps : List Name) (tyE : Expr) : Thunk (Option VExpr) :=
  let (t, ind, rc, envk, rsRev) := (st.sn.t, st.ix.ind, st.ix.rc, st.env, st.rsRev)
  Thunk.mk fun _ =>
    let kvk := Ix.kv km ⟨.nil, .nil, ind, rc, .nil, .nil⟩
    ShareCommon.shareCommon (trF km.prof t.lookE kvk (typeOfEnvV kvk.small envk) rsRev.reverse lps linkFuel [] tyE)

@[csimp] theorem lazyTy_eq_lazyTyC : @lazyTy = @lazyTyC := by
  funext km st lps tyE
  simp only [lazyTy, lazyTyC, kv_low, Snap.look_eq]

/-- The equations the search is offered, by name: ι rules (`_rule`/`_iota` by position), η rules, definitions and literals. -/
def SwSt.dsNow (st : SwSt) : Name → Option VDefEq := fun c => match c with
  | .num (.str r "_rule") i | .num (.str r "_iota") i => (st.rulesV.getD r #[])[i]?
  | .str k "_eta" => st.etasV[k]?
  | _ => (st.dfsV[c]?).bind (·.get)

def certEnv (cfg : Cfg) (st : SwSt) : VEnv :=
  { st.env with defeqs := fun df => cfg.base.defeqs df ∨ ∃ c, st.dsNow c = some df }

/-- Whether a `KDecl` is an inductive declaration (the only entries `indKClosedB` inspects). -/
@[inline] def isInductK (k : KDecl) : Bool :=
  match k.decl with | .inductDecl .. => true | _ => false

theorem indKClosedB_filter_induct (p : Name → Bool) (E : List KDecl) :
    indKClosedB p (E.filter isInductK) = indKClosedB p E := by
  simp only [indKClosedB, List.all_filter, isInductK]
  congr 1; funext k; cases k.decl <;> simp

def uCheckRow (cx : Cx) (st : St) (r : List VExpr × VExpr × VExpr × VExpr) : Bool :=
  uDefEq cx st r.1.reverse r.2.1 r.2.2.1 r.2.2.2

def certEqnsU (env : VEnv) (cx : Cx) (st : St) (consts : List (Name × VExpr))
    (eqns : List (VExpr × VExpr × VExpr)) : Bool :=
  consts.all (fun p => NatOps.constIs env p.1 p.2) && eqns.all fun e => uDefEq cx st NatOps.Γ2 e.1 e.2.1 e.2.2

def baseConsts : List (Name × VExpr) :=
  [(``Nat, .sort (.succ .zero)), (``Nat.zero, NatOps.natTy), (``Nat.succ, NatOps.natFn)]

def unitOwn (dm : NatOps.DivModHoles) (bh : NatOps.BitsHoles) (gh : NatOps.GcdHoles) :
    NatOps.NumFam → List (Name × VExpr) × List (VExpr × VExpr × VExpr) × List (List VExpr × VExpr × VExpr × VExpr)
  | .succ => ([], [], [])
  | .add => ([(``Nat.add, NatOps.natFn2)], NatOps.natEqns.take 2, [])
  | .mul => ([(``Nat.mul, NatOps.natFn2)], NatOps.natEqns.drop 2, [])
  | .pow => ([(``Nat.pow, NatOps.natFn2)], NatOps.cmpEqns.take 2, [])
  | .ble => ([(``Nat.ble, NatOps.boolFn2)], (NatOps.cmpEqns.drop 2).take 3, [])
  | .beq => ([(``Nat.beq, NatOps.boolFn2)], NatOps.cmpEqns.drop 5, [])
  | .sub => ([(``Nat.pred, NatOps.natFn), (``Nat.sub, NatOps.natFn2)], NatOps.subEqns, [])
  | .div => ([(``Bool, .sort (.succ .zero)), (``Nat.div, NatOps.natFn2)], [],
      dm.div.eqns false ++ NatOps.entryEqns dm.div dm.eDiv false)
  | .mod => ([(``Bool, .sort (.succ .zero)), (``Nat.mod, NatOps.natFn2)], [],
      dm.modc.eqns true ++ NatOps.entryEqns dm.modc dm.eMod true ++ NatOps.modEqns dm.mTest)
  | .shl => ([(``Nat.shiftLeft, NatOps.natFn2)], NatOps.shiftEqns.take 2, [])
  | .shr => ([(``Nat.shiftRight, NatOps.natFn2)], NatOps.shiftEqns.drop 2, [])
  | .land => ([(``Nat.land, NatOps.natFn2)], [], bh.allRows ++ NatOps.BitsHoles.opRows ``Nat.land bh.gAnd and)
  | .lor => ([(``Nat.lor, NatOps.natFn2)], [], bh.allRows ++ NatOps.BitsHoles.opRows ``Nat.lor bh.gOr or)
  | .xor => ([(``Nat.xor, NatOps.natFn2)], [], bh.allRows ++ NatOps.BitsHoles.opRows ``Nat.xor bh.gXor bne)
  | .gcd => ([(``Nat.gcd, NatOps.natFn2)], [], gh.allRows)
  | .lit => ([], [], [])

def unitNames (f : NatOps.NumFam) : List Name :=
  let u := unitOwn default default default f
  u.1.flatMap (fun p => p.1 :: vconstNames p.2) ++
    u.2.1.flatMap (fun e => vconstNames e.1 ++ vconstNames e.2.1 ++ vconstNames e.2.2) ++
    u.2.2.flatMap fun r => r.1.flatMap vconstNames ++ vconstNames r.2.1 ++ vconstNames r.2.2.1 ++ vconstNames r.2.2.2

def unitNeeds (f : NatOps.NumFam) : List NatOps.NumFam :=
  NatOps.NumFam.all.filter fun g => g != f && (unitNames f).any fun c => (NatOps.NatStep.ofOp? c 0 0).map (·.fam) == some g

abbrev Holes := NatOps.DivModHoles × NatOps.BitsHoles × NatOps.GcdHoles

def holeSets (p : Soulgem.Spec.KProfile) : List Holes :=
  let h436 : Holes := (NatOps.fuelDivModHoles, NatOps.fuelBitsHoles, NatOps.fuelGcdHoles)
  let h438 : Holes := (Pin438.NatOps.fuelDivModHoles, Pin438.NatOps.fuelBitsHoles, Pin438.NatOps.fuelGcdHoles)
  let h434 : Holes := (Holes434.divMod, NatOps.fuelBitsHoles, NatOps.fuelGcdHoles)
  if p == .k438 then [h438, h436] else [h436, h434, h438]

def certFamWith (cfg : Cfg) (st : SwSt) (f : NatOps.NumFam) (h : Holes) : Bool :=
  let u := unitOwn h.1 h.2.1 h.2.2 f
  f != .lit && certEqnsU st.env (st.cx cfg) (fresh st.ts).u (baseConsts ++ u.1) u.2.1 &&
    u.2.2.all (uCheckRow (st.cx cfg) (fresh st.ts).u)

def certFamU (cfg : Cfg) (st : SwSt) (f : NatOps.NumFam) : Bool := (holeSets cfg.km.prof).any (certFamWith cfg st f)

def unitTrigger (f : NatOps.NumFam) (nm : Name) : Bool := f == .succ || (NatOps.NatStep.ofOp? nm 0 0).isSome

def addFamU (cfg : Cfg) (st : SwSt) (nm : Name) (fams : List NatOps.NumFam) (f : NatOps.NumFam) : List NatOps.NumFam :=
  if unitTrigger f nm && !fams.contains f && (unitNeeds f).all fams.contains && certFamU cfg st f
  then f :: fams else fams

def certNow (cfg : Cfg) (st : SwSt) (nm : Name) : List NatOps.NumFam :=
  NatOps.NumFam.all.foldl (addFamU cfg st nm) st.fams

def dropScratch (cfg : Cfg) (ts : TSt) (mark : Nat) (roots : Array Nat) : Option (Array Nat × TSt) :=
  match runTM ts (TM.u (M.compactTo mark roots)) with
  | (.ok rs, ts1) => some (rs, ts1.truncSrc cfg.srcBase)
  | (.error _, _) => none

def insOpt (defs : Std.HashMap Name (Nat × Nat × Nat)) (nm : Name) : Option (Nat × Nat × Nat) → Std.HashMap Name (Nat × Nat × Nat)
  | none => defs
  | some w => defs.insert nm w

def dfThunk (km : KMode) (st : SwSt) (nm : Name) (lps : List Name) (tyT : Thunk (Option VExpr)) (valE : Expr) :
    Thunk (Option VDefEq) :=
  let (lk, kvk, envk, rsRev) := (st.ix.look, st.ix.kv km, st.env, st.rsRev)
  Thunk.mk fun _ => ShareCommon.shareCommon
    (match tyT.get, trF km.prof lk kvk (typeOfEnvV kvk.small envk) rsRev.reverse lps linkFuel [] valE with
    | some ty, some x => some ⟨lps.length, .const nm (ownLevels lps.length), x, ty⟩
    | _, _ => none)

def dfThunkC (km : KMode) (st : SwSt) (nm : Name) (lps : List Name) (tyT : Thunk (Option VExpr)) (valE : Expr) :
    Thunk (Option VDefEq) :=
  let (t, ind, rc, envk, rsRev) := (st.sn.t, st.ix.ind, st.ix.rc, st.env, st.rsRev)
  Thunk.mk fun _ =>
    let kvk := Ix.kv km ⟨.nil, .nil, ind, rc, .nil, .nil⟩
    ShareCommon.shareCommon
      (match tyT.get, trF km.prof t.lookE kvk (typeOfEnvV kvk.small envk) rsRev.reverse lps linkFuel [] valE with
      | some ty, some x => some ⟨lps.length, .const nm (ownLevels lps.length), x, ty⟩
      | _, _ => none)

@[csimp] theorem dfThunk_eq_dfThunkC : @dfThunk = @dfThunkC := by
  funext km st nm lps tyT valE
  simp only [dfThunk, dfThunkC, kv_low, Snap.look_eq]

def valueTablesWith (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (tsF : TSt) (tyI' : Nat)
    (ent : Option (Nat × Nat × Nat)) (dfOpt : Option (Thunk (Option VDefEq))) : SwSt :=
  let tyT := lazyTy cfg.km st lps (valTerms e.decl).1
  let ix' : Ix := { st.ix.addE e with con := st.ix.con.insert nm { uvars := lps.length, type := .bvar 0 } }
  let lz' : Lazy := st.lz.insert nm (lps.length, tyT)
  let sn' : Snap ix'.con ix'.dv lz' := (st.sn.addK e (Thunk.pure (kValE e))).insVal nm _ _
  let env' := envOf cfg.base ix'.con ix'.dv lz' sn'
  match st with
  | ⟨_, _, sp, _, rs, rsF, hF, Erev, kenv, shapes, cty, defs, rules, etas, projs, dfsV, _, _, rulesV, etasV, fams, litIn, litPend, natIn, rclP, rcl, rclOK, litOn, chr⟩ =>
    let dfs' := match dfOpt with | some th => dfsV.insert nm th | none => dfsV
    ⟨tsF, ix', sp, env', rs, rsF, hF, Erev, kenv, shapes, cty.insert nm (lps.length, tyI'), insOpt defs nm ent,
      rules, etas, projs, dfs', lz', sn', rulesV, etasV, fams, litIn, litPend, natIn, rclP, rcl, rclOK, litOn, chr⟩

def valueTables (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (vI : Option Nat) : SwSt :=
  match vI with
  | none => valueTablesWith cfg st e nm lps ts3 tyI' none none
  | some v =>
    match runTM ts3 (TM.u (M.ofV (.const nm (ownLevels lps.length)))) with
    | (.ok lhs, ts4) =>
      let (tyE, valE) := valTerms e.decl
      let tyT := lazyTy cfg.km st lps tyE
      valueTablesWith cfg st e nm lps ts4 tyI' (some (lps.length, lhs, v))
        (some (dfThunk cfg.km st nm lps tyT valE))
    | (.error _, _) => valueTablesWith cfg st e nm lps ts3 tyI' none none

def valueCommit (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (vI : Option Nat) : SwSt :=
  let s := valueTables cfg st e nm lps ts3 tyI' vI
  { s with fams := certNow cfg s nm }

theorem valueCommit_ts (cfg : Cfg) (st : SwSt) (t : TSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (vI : Option Nat) : valueCommit cfg { st with ts := t } e nm lps ts3 tyI' vI = valueCommit cfg st e nm lps ts3 tyI' vI := rfl

def valRowLine (e : KDecl) (nm : Name) (valR : Except String Nat) (ts2 : TSt) : String :=
  s!"#row {kindOf e.decl}\t{nm}\t{match valR with | .ok _ => "pass" | .error m => s!"fail:{m}"}\t@US@\t{ts2.u.steps}\t{ts2.u.s.size}\t{ts2.src.size}"

def TSt.blank : TSt := { u := {}, src := {} }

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

def SwSt.tcx (st : SwSt) (cfg : Cfg) (lps : List Name) : TCx :=
  { look := st.ix.look, kv := st.ix.kv cfg.km, env := st.env, recs := st.rs, Us := lps, natRec := st.natIn, u := st.cx cfg }

def SwSt.tcxV (st : SwSt) (cfg : Cfg) (lps : List Name) : TCx := { st.tcx cfg lps with cl := st.rcl && decide (st.rclP = cfg.km.prof) }

@[noinline] def tyRunWithMark (kp : Soulgem.Spec.KProfile) (mark : Nat) (d : Declaration) (tcx : TCx) (tyS : Nat) (ts0 : TSt) :
    Nat × Except String Nat × TSt :=
  (mark, tyRunK kp d tcx tyS ts0)

def axRowB (cfg : Cfg) (e : KDecl) (nm : Name) (tyS valS : Nat) : Bool :=
  (e.decl matches .opaqueDecl _) && tyS == valS && cfg.axs.contains nm

def valueRow (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name) (tyS valS : Nat) :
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
    if axRowB cfg e nm tyS valS then valueTail cfg st0 mark e nm lps okS tyI (.ok tyI) ts1 else
    match valRun cfg.km.prof tcx valS tyI ts1 with
    | (valR, ts2) => valueTail cfg st0 mark e nm lps okS tyI valR ts2

/-! ## A declaration's string literals over the source store -/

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

def declLitsS (s : SStore) (d : Declaration) (eid : Array Nat) : List String :=
  match d, eid[0]?, eid[1]? with
  | .defnDecl _, some a, some b | .thmDecl _, some a, some b | .opaqueDecl _, some a, some b =>
    (litsId s (b + 1) b (litsId s (a + 1) a ({}, #[]))).2.toList.eraseDups
  | _, _, _ => declLits d

end Sgcheck.U.Sweep
