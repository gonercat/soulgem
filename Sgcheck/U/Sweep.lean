import Sgcheck.U.Tr
import Sgcheck.U.Block
import Sgcheck.U.Det
import Sgcheck.Decode
import Sgcheck.U.DecInv
import Sgcheck.U.SpecStep
import Sgcheck.U.SpecFresh
import Reach.LinkTN
import Reach.Top
import Sgcheck.Search.FromLog
import Sgcheck.Search.Replay
import Soulgem.SpecK.NatOps.FuelHoleData

/-! # `sgcheck usweep`: the untyped checker over a whole export

Untrusted measurement: it prints no verdict about admission. One pass over the kept log (`keptEntry`), every
position checked (an image depends on the whole prefix, so shards would each walk everything):
- a definition, theorem or opaque: its type and value translated into the U store by `TM.tr` (which checks every
  node's `TrK` premise), the type a type, the value's checked type defeq to the type (`DefWF`'s two questions);
- a plain block: `buildK`, and `SBlock.WF` by `checkWFU` (its judgments asked of the U checker); a nested block stepped by
  `stepNestedT`, its `NestedWF` decided by `nestedWFU`, its ι rules offered to U;
- the core's entries as `Ix.addCore`.
Constant types and equations live in the store as ids (`Cx.cty`, `Cx.ds`), so the walk holds no `VExpr` trees; the
`VEnv` the block machinery reads (`reix base ix.con base`) holds each type as the store's shared term.

The checker's caches are reset per declaration: an answer is cached under one universe count. Controls (all must
come out as stated, else the run is void): `PlantV` (a value `Type 1`) refused, `PlantI` (a field above its block's
level) refused, the image of `Prop Prop` refused. -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

namespace Sgcheck.U.Sweep

def kindOf : Declaration → String
  | .defnDecl _ => "defn" | .thmDecl _ => "thm" | .opaqueDecl _ => "opaq" | .axiomDecl _ => "axiom"
  | .quotDecl => "quot" | .inductDecl .. => "ind" | .mutualDefnDecl _ => "mutual"

def rssKB : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  for l in s.splitOn "\n" do
    if l.startsWith "VmRSS:" then return ((l.drop 6).trimAscii.toString.takeWhile Char.isDigit).toNat!
  return 0

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat := m.insert k (m.getD k 0 + 1)

/-- The conjuncts of `nestedWFU` that fail, by name (a refusal's attribution; untrusted). -/
def nestedWhy (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock) (env : VEnv) (u : UDecl)
    (fams : List Fam) (cx : Cx) (st : St) : List String :=
  [("certifies", decide (b.Certifies u.uvars u.nparams tr.types)), ("wf", checkWFU b env cx st),
   ("restoreSafe", RestoreSafe tr b nuser),
   ("ctorsFresh", (b.types.drop nuser).all fun t => t.ctors.all fun c => (env.constants c.name).isNone),
   ("recsFresh", (List.range (b.ntypes - nuser)).all fun i => (env.constants (b.recName (nuser + i))).isNone),
   ("auxMembers", AuxMembers tr b nuser), ("recNames", RecNames b nuser),
   ("uncertified", fams.all (·.kernelDs.isNone)),
   ("famsOK", match b.add env with | some envT => famsOKB tr b nuser rec env envT fams | none => false)]
  |>.filterMap fun (n, ok) => if ok then none else some n

/-- `PlantI : Type` with `PlantI.mk : Type → PlantI`: the field's sort is above the block's level. -/
def plantI : KDecl :=
  let ty : Expr := .sort (.succ .zero)
  let mk : Constructor := { name := `PlantI.mk, type := .forallE `x ty (.const `PlantI []) .default }
  ⟨.inductDecl [] 0 [{ name := `PlantI, type := ty, ctors := [mk] }] false, []⟩

/-- The checker's view of the walk's tables: constant types, equations (δ by name, ι and η under `iotaName`/`_rule`,
`etaKey`), recursor shapes. A literal's equation (`litRule`) unfolds after any regular definition. -/
def cxOf (cty : Std.HashMap Name (Nat × Nat)) (defs : Std.HashMap Name (Nat × Nat × Nat))
    (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))) (etas : Std.HashMap Name (Nat × Nat × Nat))
    (kenv : Search.KEnv) (shapes : Std.HashMap Name Search.RecShape) (fams : List NatOps.NumFam) (cap : Nat)
    (projs : Std.HashMap Name (Nat × Array (Option Nat))) : Cx :=
  let ds : Name → Option (Nat × Nat × Nat) := fun c => match c with
    | .num (.str r "_rule") i | .num (.str r "_iota") i => ((rules.getD r #[])[i]?).join
    | .str k "_eta" => etas[k]?
    | _ => defs[c]?
  { cty := fun c => cty[c]?, ds, recs := fun c => shapes[c]?, env := kenv, fams, cap, projs := fun r => projs[r]?
    ht := fun c => (ds c).bind fun _ => (Search.hintHeight kenv c).orElse fun _ => if IsLitNameG c then some 1 else none }

/-- `exprLits` over the DAG: each structurally distinct subterm visited once, in `exprLits`'s order. A repeat is
skipped; its literals all occurred at its first visit, so `eraseDups` of the result is `eraseDups` of `exprLits`'s.
`exprLits` walks the tree, and Mathlib's `InternalProjectivityProof.aux` value has 1.25e14 tree nodes. -/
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

/-- The definitions' constants, each type built on demand from its source term by Spec's own translator (`trF`, equal to
`TrK`'s exact image, `trF_trK_eq`): the store holds levels in `lnorm` form, so an exact type cannot be read back from
it, and an exact term of a type with nested projections is exponential in size, so it is built only if a reader asks for
it. Keyed by a persistent tree: a thunk keeps the table it was made in. -/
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

/-- A declaration's start: fresh caches and translation state over the shared store. -/
def fresh (ts : TSt) : TSt :=
  { u := { ts.u with wc := {}, wh := {}, inf := {}, chk := {}, eqv := {}, il := {}, lm := {}, fail := {}, neg := {}, hx := { s0 := ts.u.s.size }, steps := 0 }, src := ts.src }

/-- U's table entry for a declared constant (`none` entry when its type does not intern). -/
def addTyTS (ts : TSt) (cty : Std.HashMap Name (Nat × Nat)) (n : Name) (ci : VConstant) :
    TSt × Std.HashMap Name (Nat × Nat) :=
  match runTM ts (TM.u (M.ofV ci.type)) with
  | (.ok j, ts') => (ts', cty.insert n (ci.uvars, j))
  | (.error _, ts') => (ts', cty)

/-- A definition's type: translated, and a type (`DefWF`'s `IsType` half), in a fresh state. -/
def tyRun (tcx : TCx) (tyS : Nat) (ts : TSt) : Except String Nat × TSt :=
  runTM (fresh ts) do
    let ty ← TM.tr tcx M.depth 0 tyS
    let _ ← TM.u (M.checkSort tcx.u M.depth 0 ty)
    pure ty

/-- Its value: translated, and of the type `tyI`. -/
def valRun (tcx : TCx) (valS tyI : Nat) (ts : TSt) : Except String Nat × TSt :=
  runTM ts do
    let vi ← TM.tr tcx M.depth 0 valS
    unless ← TM.hasType tcx 0 vi tyI do throw "value type mismatch"
    pure vi

/-- The source store cut back to `n` nodes. The store is taken out of the state first, so that it is unshared when
`truncate` writes (a copy of the 6M-node decoder store per row cost 2x on Init's first 3000 entries). -/
@[inline] def _root_.Sgcheck.U.TSt.truncSrc (ts : TSt) (n : Nat) : TSt :=
  let src := ts.src
  let ts := { ts with src := {} }
  { ts with src := src.truncate n }

theorem _root_.Sgcheck.U.TSt.truncSrc_src (ts : TSt) (n : Nat) : (ts.truncSrc n).src = ts.src.truncate n := rfl
theorem _root_.Sgcheck.U.TSt.truncSrc_u (ts : TSt) (n : Nat) : (ts.truncSrc n).u = ts.u := rfl

/-- Item 3 (`CoreMatches`, `LetTyped`): one stated term translated and checked by `TM.tr` (every node's `TrK` premise,
a let's value typed at its type), in a fresh state; the source store is cut back afterwards. -/
def trStated (ts : TSt) (srcBase : Nat) (tcx : TCx) (e : Expr) : Bool × TSt :=
  let (r, ts1) := runTM (fresh ts) do
    let id ← TM.ofE e
    let _ ← TM.tr tcx M.depth 0 id
    pure ()
  (r matches .ok _, ts1.truncSrc srcBase)

end Sgcheck.U.Sweep
