module

public import Sgcheck.U.Tr
public import Sgcheck.U.Block
public import Sgcheck.U.Det
public import Sgcheck.Decode
public import Sgcheck.U.DecInv
public import Sgcheck.U.SpecStep
public import Sgcheck.U.SpecFresh
public import Reach.LinkTN
public import Reach.Top
public import Sgcheck.Search.FromLog
public import Sgcheck.Search.Replay
public import Soulgem.SpecK.NatOps.FuelHoleData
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
import all Init.Data.String.Iterate
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.System.IO
import all Init.System.ST
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # `sgcheck usweep`: the untyped checker over a whole export -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

namespace Sgcheck.U.Sweep

def kindOf : Declaration → String
  | .defnDecl _ => "defn" | .thmDecl _ => "thm" | .opaqueDecl _ => "opaq" | .axiomDecl _ => "axiom"
  | .quotDecl => "quot" | .inductDecl .. => "ind" | .mutualDefnDecl _ => "mutual"

def rssKBFrom (path : System.FilePath) : IO Nat := do
  try
    let s ← IO.FS.readFile path
    for l in s.splitOn "\n" do
      if l.startsWith "VmRSS:" then return ((l.drop 6).trimAscii.toString.takeWhile Char.isDigit).toNat!
    return 0
  catch _ =>
    return 0

def rssKB : IO Nat := rssKBFrom "/proc/self/status"

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat := m.insert k (m.getD k 0 + 1)

/-- The conjuncts of `nestedWFU` that fail, by name (a refusal's attribution; untrusted). -/
def nestedWhy (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock) (env : VEnv) (u : UDecl)
    (fams : List Fam) (cx : Cx) (st : St) : List String :=
  [("certifies", decide (b.Certifies u.uvars u.nparams tr.types)), ("wf", checkWFU b env cx st),
   ("restoreSafe", RestoreSafe kp tr b nuser),
   ("ctorsFresh", (b.types.drop nuser).all fun t => t.ctors.all fun c => (env.constants c.name).isNone),
   ("recsFresh", (List.range (b.ntypes - nuser)).all fun i => (env.constants (b.recName (nuser + i))).isNone),
   ("auxMembers", AuxMembers tr b nuser), ("recNames", RecNames b nuser),
   ("uncertified", fams.all (·.kernelDs.isNone)),
   ("famsOK", match b.add kp env with | some envT => famsOKB kp tr b nuser rec env envT fams | none => false)]
  |>.filterMap fun (n, ok) => if ok then none else some n

/-- Record lightweight metadata (definition hints, inductive/ctor shapes; zero `Expr`s, skips thm/opaque/axiom/rec). -/
def _root_.Sgcheck.U.MetaEnv.addDecl (env : MetaEnv) (e : KDecl) : MetaEnv :=
  match e.decl with
  | .defnDecl v => { env with m := env.m.insert v.name (.defn v.hints) }
  | .inductDecl _ nps tys _ =>
    let m := tys.foldl (init := env.m) fun m t =>
      let m := m.insert t.name (.induct ⟨t.ctors.map (·.name), Search.arity t.type - nps⟩)
      t.ctors.foldl (init := m) fun m c =>
        m.insert c.name (.ctor ⟨t.name, nps, Search.arity c.type - nps⟩)
    { env with m }
  | _ => env

def cxOf (cty : Std.HashMap Name (Nat × Nat)) (defs : Std.HashMap Name (Nat × Nat × Nat))
    (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))) (etas : Std.HashMap Name (Nat × Nat × Nat))
    (kenv : MetaEnv) (shapes : Std.HashMap Name Search.RecShape) (fams : List NatOps.NumFam) (cap : Nat)
    (projs : Std.HashMap Name (Nat × Array (Option Nat))) : Cx :=
  let ds : Name → Option (Nat × Nat × Nat) := fun c => match c with
    | .num (.str r "_rule") i | .num (.str r "_iota") i => ((rules.getD r #[])[i]?).join
    | .str k "_eta" => etas[k]?
    | _ => defs[c]?
  { cty := fun c => cty[c]?, ds, recs := fun c => shapes[c]?, env := kenv, fams, cap, projs := fun r => projs[r]?
    ht := fun c => (ds c).bind fun _ => (MetaEnv.hintHeight kenv c).orElse fun _ => if IsLitNameG c then some 1 else none }

def litsGo (e : Expr) (st : Std.HashSet Expr × Array String) : Std.HashSet Expr × Array String :=
  if st.1.contains e then st else
  let st := (st.1.insert e, st.2)
  match e with
  | .lit (.strVal s) => (st.1, st.2.push s)
  | .app f a => litsGo a (litsGo f st)
  | .lam _ t b _ | .forallE _ t b _ => litsGo b (litsGo t st)
  | .letE _ t v b _ => litsGo b (litsGo v (litsGo t st))
  | .mdata _ b | .proj _ _ b => litsGo b st
  | _ => st

/-- Spec_K's `declLits` (`(declTerms d).flatMap exprLits |>.eraseDups`) with the walk on the DAG. -/
def declLitsD (d : Declaration) : List String :=
  ((declTerms d).foldl (fun st e => litsGo e st) ({}, #[])).2.toList.eraseDups

abbrev Lazy := NT (Nat × Thunk (Option VExpr))

/-- `env` with the definitions' constants read through `lz`. -/
def withLazy (env : VEnv) (lz : Lazy) : VEnv :=
  { env with constants := fun c => match lz.find? c with
    | some (u, th) => (th.get).map fun ty => ⟨u, ty⟩
    | none => env.constants c }

/-- Run one translation-and-check in the walk's state. -/
@[inline] def runTM {α : Type} (ts : TSt) (m : TM α) : Except String α × TSt :=
  match m.run ts with
  | .ok a ts' => (.ok a, ts')
  | .error e ts' => (.error e, ts')

def fresh (ts : TSt) : TSt :=
  { u := { ts.u with wc := {}, wh := {}, inf := {}, chk := {}, eqv := {}, il := {}, nat := {}, lit := {}, fail := {}, neg := {}, hx := {}, steps := 0 }, src := ts.src }

def addTyTS (ts : TSt) (cty : Std.HashMap Name (Nat × Nat)) (n : Name) (ci : VConstant) :
    TSt × Std.HashMap Name (Nat × Nat) :=
  match runTM ts (TM.u (M.ofV ci.type)) with
  | (.ok j, ts') => (ts', cty.insert n (ci.uvars, j))
  | (.error _, ts') => (ts', cty)

def tyRun (kp : Soulgem.Spec.KProfile) (tcx : TCx) (tyS : Nat) (ts : TSt) : Except String Nat × TSt :=
  runTM (fresh ts) do
    let ty ← TM.tr kp tcx M.depth 0 tyS
    let _ ← TM.u (M.checkSort tcx.u M.depth 0 ty)
    pure ty

def thmNotPropMsg : String := "theorem type is not a proposition"

def tyRunProp (kp : Soulgem.Spec.KProfile) (tcx : TCx) (tyS : Nat) (ts : TSt) : Except String Nat × TSt :=
  runTM (fresh ts) do
    let ty ← TM.tr kp tcx M.depth 0 tyS
    let u ← TM.u (M.checkSort tcx.u M.depth 0 ty)
    unless isZeroU u do throw thmNotPropMsg
    pure ty

def tyRunK (kp : Soulgem.Spec.KProfile) (d : Declaration) (tcx : TCx) (tyS : Nat) (ts : TSt) : Except String Nat × TSt :=
  match d with
  | .thmDecl _ => tyRunProp kp tcx tyS ts
  | _ => tyRun kp tcx tyS ts

theorem tyRunK_ok {kp : Soulgem.Spec.KProfile} {d : Declaration} {tcx : TCx} {tyS : Nat} {ts ts1 : TSt} {ty : Nat}
    (h : tyRunK kp d tcx tyS ts = (.ok ty, ts1)) : tyRun kp tcx tyS ts = (.ok ty, ts1) := by
  cases d with
  | thmDecl _ =>
    simp only [tyRunK, tyRunProp, tyRun, runTM] at h ⊢
    revert h
    simp only [EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    rcases TM.tr kp tcx M.depth 0 tyS (fresh ts) with ⟨a, s⟩ | ⟨_, _⟩ <;> simp only [imp_self]
    rcases TM.u (M.checkSort tcx.u M.depth 0 a) s with ⟨u, s'⟩ | ⟨_, _⟩ <;> simp only [imp_self]
    cases isZeroU u
    · simp [EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
    · simp [EStateM.pure]
  | _ => exact h

def valRun (kp : Soulgem.Spec.KProfile) (tcx : TCx) (valS tyI : Nat) (ts : TSt) : Except String Nat × TSt :=
  runTM ts do
    let vi ← TM.tr kp tcx M.depth 0 valS
    unless ← TM.hasType tcx 0 vi tyI do throw "value type mismatch"
    pure vi

@[inline] def _root_.Sgcheck.U.TSt.truncSrc (ts : TSt) (n : Nat) : TSt :=
  let src := ts.src
  let ts := { ts with src := {} }
  { ts with src := src.truncate n }

theorem _root_.Sgcheck.U.TSt.truncSrc_src (ts : TSt) (n : Nat) : (ts.truncSrc n).src = ts.src.truncate n := rfl
theorem _root_.Sgcheck.U.TSt.truncSrc_u (ts : TSt) (n : Nat) : (ts.truncSrc n).u = ts.u := rfl

def trStated (kp : Soulgem.Spec.KProfile) (ts : TSt) (srcBase : Nat) (tcx : TCx) (e : Expr) : Bool × TSt :=
  let (r, ts1) := runTM (fresh ts) do
    let id ← TM.ofE e
    let _ ← TM.tr kp tcx M.depth 0 id
    pure ()
  (r matches .ok _, ts1.truncSrc srcBase)

end Sgcheck.U.Sweep
