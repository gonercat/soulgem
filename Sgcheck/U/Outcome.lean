module

public import Sgcheck.U.SweepCore
import all Init.Data.ByteArray.Lex
import all Init.Data.Format.Basic
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Iterate
import all Init.Data.String.Legacy
import all Init.Data.String.Modify
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Basic
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.System.IOError
import all Init.System.ST
import all Init.WFExtrinsicFix
import all Init.While
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all Lean.Data.Json.Parser
import all Lean.Data.Json.Printer
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String

@[expose] public section

/-! # Typed verdict (`Outcome`) and exit-code bridge -/

namespace Sgcheck.U.Sweep
open Lean Soulgem.SpecK Soulgem.SpecK.Transfer

def defaultCap : Nat := 10000000

def runLog (d : Dec) : List (KDecl × Array Nat) :=
  (d.out.toList.zip d.eids.toList).filter fun p => keptEntry p.1

/-- Whether Policy and Link are required for acceptance (`claim`) or bypassed for Arena/bench sweeps (`arena`). -/
inductive RunMode where
  | claim
  | arena
  deriving Repr, DecidableEq, BEq

inductive KernelClause where
  | dupLevels | paramArity | notSort | ctorHead | orphanCtor | blockCycle | typeNotType | projProp | malformed
  | impredNotProp | mutualImpred | mutualLargeElim | largeElimImpred | largeElimMutual | largeElimOneCtor
  | largeElimManyCtors | kMutualFlag | kMutual | kNotProp | kCtorCount | kCtorArgs | etaNoProj | projCtorCount
  | projIndices | projImpred | etaRec | invalidInductive | invalidRecursor | projFlag | fieldUniv | nestedPrefix
  deriving Repr, DecidableEq

def KernelClause.info : KernelClause → String × String
  | .dupLevels => ("dupLevels", "duplicate universe parameters")
  | .paramArity => ("paramArity", "an inductive type with fewer Π binders than parameters")
  | .notSort => ("notSort", "an inductive type whose whnf is neither a Π nor a sort")
  | .ctorHead => ("ctorHead", "a constructor whose result is not its inductive type")
  | .orphanCtor => ("orphanCtor", "a constructor that no inductive type lists")
  | .blockCycle => ("blockCycle", "inductive blocks that name each other in a cycle")
  | .typeNotType => ("typeNotType", "a stated type whose type is a Π")
  | .projProp => ("projProp", "a projection out of a proof past a field that is not a proposition")
  | .malformed => ("malformed", "a line the export format refuses: JSON, Unicode, a byte array literal, flags")
  | .impredNotProp => ("impredNotProp", "an impredicative type whose level does not normalize to 0")
  | .mutualImpred => ("mutualImpred", "mutual types with different isImpredicative")
  | .mutualLargeElim => ("mutualLargeElim", "mutual types with different hasLargeElim")
  | .largeElimImpred => ("largeElimImpred", "hasLargeElim on an impredicative type")
  | .largeElimMutual => ("largeElimMutual", "hasLargeElim on a mutual or nested block that may live in Prop")
  | .largeElimOneCtor => ("largeElimOneCtor", "hasLargeElim on a one-constructor type in Prop with neither eta nor K")
  | .largeElimManyCtors => ("largeElimManyCtors", "hasLargeElim on a type in Prop with several constructors")
  | .kMutualFlag => ("kMutualFlag", "isK on a type other than the block's first")
  | .kMutual => ("kMutual", "isK on a mutual or nested block")
  | .kNotProp => ("kNotProp", "isK on a type whose level does not normalize to 0")
  | .kCtorCount => ("kCtorCount", "isK without exactly one constructor")
  | .kCtorArgs => ("kCtorArgs", "isK with a constructor field")
  | .etaNoProj => ("etaNoProj", "hasEta without hasProjections")
  | .projCtorCount => ("projCtorCount", "hasProjections without exactly one constructor")
  | .projIndices => ("projIndices", "hasProjections on an indexed type")
  | .projImpred => ("projImpred", "hasProjections on an impredicative type")
  | .etaRec => ("etaRec", "hasEta on a recursive type")
  | .invalidInductive => ("invalidInductive", "a stored numIndices, isRec or numNested other than the kernel's")
  | .invalidRecursor => ("invalidRecursor", "a stored recursor numMinors, rule count or K flag other than the kernel's")
  | .projFlag => ("projFlag", "a projection out of a type without hasProjections")
  | .fieldUniv => ("fieldUniv", "a field above the level of a type in Prop without isImpredicative")
  | .nestedPrefix => ("nestedPrefix", "an inductive's type or constructor type naming the reserved prefix `_nested`")

/-- The check's site in the v4.36.0 sources. -/
def KernelClause.src436 : KernelClause → Option String
  | .dupLevels => some "environment.cpp 110-121; inductive.cpp 857"
  | .paramArity => some "inductive.cpp 1127-1141"
  | .notSort => some "type_checker.cpp 702-732; inductive.cpp 252-276"
  | .ctorHead => some "inductive.cpp 444-483"
  | .orphanCtor => some "Replay.lean checkPostponedConstructors"
  | .blockCycle => some "Replay.lean 109-125, 179-185"
  | .typeNotType => some "environment.cpp 126-131; type_checker.cpp 62-71"
  | .projProp => some "type_checker.cpp 247-292, 379-385"
  | .malformed => some "lean4export 3.1.0 format"
  | .nestedPrefix => some "inductive.cpp 1210-1237"
  | _ => none

/-- The check's site in the v4.38.0-rc1 sources; a function name where the v4.36.0 lines did not carry over. -/
def KernelClause.src438 : KernelClause → Option String
  | .dupLevels => some "environment.cpp 115-126; inductive.cpp 860"
  | .paramArity => some "inductive.cpp get_params"
  | .notSort => some "type_checker.cpp 739-769; inductive.cpp check_inductive_types"
  | .ctorHead => some "inductive.cpp check_constructors"
  | .orphanCtor => some "Replay.lean checkPostponedConstructors"
  | .blockCycle => some "Replay.lean replayConstant, checkPostponedRecursors"
  | .typeNotType => some "environment.cpp 131-136; type_checker.cpp 66-75"
  | .projProp => none
  | .malformed => some "LeanExport/Scan/Scanner.lean ErrTag"
  | .impredNotProp | .mutualImpred | .mutualLargeElim => some "inductive.cpp check_inductive_types"
  | .largeElimImpred | .largeElimMutual | .largeElimOneCtor | .largeElimManyCtors =>
    some "inductive.cpp check_large_elim"
  | .kMutualFlag | .kMutual | .kNotProp | .kCtorCount | .kCtorArgs => some "inductive.cpp init_K_target"
  | .etaNoProj | .projCtorCount | .projIndices | .projImpred | .etaRec => some "inductive.cpp init_projs_eta"
  | .invalidInductive => some "Replay.lean replayConstant"
  | .invalidRecursor => some "Replay.lean checkPostponedRecursors; inductive.cpp mk_rec_rules, init_K_target"
  | .projFlag => some "type_checker.cpp infer_proj"
  | .fieldUniv => some "inductive.cpp check_constructors"
  | .nestedPrefix => some "inductive.cpp check_no_nested_aux"

/-- The kernel version of `kp` and the clause's site in its sources, when tabled. -/
def KernelClause.cite (kp : Soulgem.Spec.KProfile) (c : KernelClause) : String :=
  let (v, s) := if kp.statedFlags then ("v4.38.0-rc1", c.src438) else ("v4.36.0", c.src436)
  match s with
  | some s => s!"{v} {s}"
  | none => v

def KernelClause.all : List KernelClause :=
  [.dupLevels, .paramArity, .notSort, .ctorHead, .orphanCtor, .blockCycle, .typeNotType, .projProp, .malformed,
   .impredNotProp, .mutualImpred, .mutualLargeElim, .largeElimImpred, .largeElimMutual, .largeElimOneCtor,
   .largeElimManyCtors, .kMutualFlag, .kMutual, .kNotProp, .kCtorCount, .kCtorArgs, .etaNoProj, .projCtorCount,
   .projIndices, .projImpred, .etaRec, .invalidInductive, .invalidRecursor, .projFlag, .fieldUniv,
   .nestedPrefix]

theorem KernelClause.mem_all (c : KernelClause) : c ∈ KernelClause.all := by cases c <;> decide

/-- Evidenced reasons to exit `1` (proof/export rejected). -/
inductive RejectReason where
  | entryFailed (idx : Nat) (names : List Name) (detail : String)
  | kernelSim (idx : Nat) (names : List Name) (clause : KernelClause) (kp : Soulgem.Spec.KProfile)
  | policyFailed
  | linkFailed
  deriving Repr, DecidableEq

/-- What a reject states. Neither class is a proof that Spec_K does not admit the export. -/
inductive RejectClass where
  | engine | kernelClause
  deriving Repr, DecidableEq

def RejectReason.rejectClass : RejectReason → RejectClass
  | .kernelSim .. => .kernelClause
  | .entryFailed .. | .policyFailed | .linkFailed => .engine

def RejectClass.all : List RejectClass := [.engine, .kernelClause]

theorem RejectClass.mem_all (c : RejectClass) : c ∈ RejectClass.all := by cases c <;> decide

def RejectClass.tag : RejectClass → String
  | .engine => "engine"
  | .kernelClause => "kernel-clause"

def RejectClass.meaning : RejectClass → String
  | .engine => "soulgem's checker found no derivation for an entry within its algorithm, which is incomplete for " ++
      "Spec_K's declarative relations (register row G-ALG); in claim mode also the policy or the two-parser link"
  | .kernelClause => "a syntactic clause simulating a refusal of the export's kernel or format fired; argued from " ++
      "the Lean source and run against its leanchecker, not proved; it may read an export the decoder refuses"

def rejectMeaningLines : List String :=
  RejectClass.all.map (fun c => s!"- `class={c.tag}`: {c.meaning}.") ++
  KernelClause.all.map fun c => let (t, w) := c.info
    s!"  - `{t}`: {w} ({c.cite .k436}; {c.cite .k438})."

/-- Reasons to exit `2` (checker declined / cannot decide). -/
inductive DeclineReason where
  | invalidCli (msg : String)
  | ioError (msg : String)
  | unsupportedVersion (msg : String)
  | decodeError (msg : String)
  | initFailed (msg : String)
  | limited (limit total : Nat)
  | incompleteFold (checked total : Nat)
  | fuel (idx : Nat) (names : List Name) (detail : String)
  | unsupportedAxiom (idx : Nat) (names : List Name) (ax : Name)
  | axiomOrder (idx : Nat) (names : List Name) (ax : Name)
  | unsupportedKind (idx : Nat) (kind : String)
  | engineGap (idx : Nat) (names : List Name) (what : String)
  | policyNotEvaluated (rc : UInt32)
  | linkNotEvaluated
  | kernelClause (what : String)
  deriving Repr, DecidableEq

/-- Structured acceptance receipt carrying every condition required for exit `0`. -/
structure Receipt where
  mode : RunMode
  totalDecls : Nat
  keptCount : Nat
  checkedCount : Nat
  unlimited : Bool
  foldOk : Bool
  policyOk : Bool
  linkOk : Bool
  headerOk : Bool
  deriving Repr, DecidableEq

/-- Exact predicate required for exit code `0`. -/
def Receipt.certifiedFull (r : Receipt) : Bool :=
  r.headerOk && r.unlimited && r.foldOk && decide (r.checkedCount = r.keptCount) && r.policyOk && r.linkOk

inductive Outcome where
  | accept (r : Receipt)
  | reject (reason : RejectReason)
  | decline (reason : DeclineReason)
  deriving Repr, DecidableEq

/-- Exit-code encoding: `0` iff `.accept r` with `r.certifiedFull = true`, `1` on `.reject`, `2` on `.decline`. -/
def Outcome.code : Outcome → UInt32
  | .accept r => if r.certifiedFull then 0 else 2
  | .reject _ => 1
  | .decline _ => 2

theorem Outcome.code_eq_zero_iff (o : Outcome) :
    o.code = 0 ↔ ∃ r, o = .accept r ∧ r.certifiedFull = true := by
  cases o with
  | accept r =>
    unfold Outcome.code
    cases h : r.certifiedFull <;> simp [h]
  | reject _ => simp [Outcome.code]
  | decline _ => simp [Outcome.code]

theorem Receipt.certifiedFull_iff (r : Receipt) :
    r.certifiedFull = true ↔
      r.headerOk = true ∧ r.unlimited = true ∧ r.foldOk = true ∧
      r.checkedCount = r.keptCount ∧ r.policyOk = true ∧ r.linkOk = true := by
  unfold Receipt.certifiedFull
  simp [Bool.and_eq_true, and_assoc]

/-- Pure verdict constructor from sweep results and Policy/Link exit codes. -/
def mkSweepOutcome (mode : RunMode) (headerOk : Bool) (totalDecls keptCount : Nat)
    (limit : Option Nat) (policyRc linkRc : UInt32) (checkedCount : Nat) (foldOk : Bool)
    (decline? : Option DeclineReason) (reject? : Option RejectReason) : Outcome :=
  match limit with
  | some n => .decline (.limited n keptCount)
  | none =>
    if mode == .claim && policyRc == 3 then
      .decline (.policyNotEvaluated policyRc)
    else if mode == .claim && linkRc == 3 then
      .decline .linkNotEvaluated
    else if let some dr := decline? then
      .decline dr
    else if mode == .claim && policyRc != 0 then
      .reject .policyFailed
    else if mode == .claim && linkRc != 0 then
      .reject .linkFailed
    else if !foldOk then
      .reject (reject?.getD (.entryFailed 0 [] "fold returned false"))
    else if !headerOk then
      .decline (.decodeError "no header line")
    else if checkedCount != keptCount then
      .decline (.incompleteFold checkedCount keptCount)
    else
      .accept {
        mode := mode
        totalDecls := totalDecls
        keptCount := keptCount
        checkedCount := checkedCount
        unlimited := true
        foldOk := true
        policyOk := true
        linkOk := true
        headerOk := true
      }

theorem mkSweepOutcome_code_zero {mode : RunMode} {headerOk : Bool} {totalDecls keptCount : Nat}
    {limit : Option Nat} {policyRc linkRc : UInt32} {checkedCount : Nat} {foldOk : Bool}
    {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (h : (mkSweepOutcome mode headerOk totalDecls keptCount limit policyRc linkRc checkedCount
      foldOk decline? reject?).code = 0) :
    headerOk = true ∧ limit = none ∧ checkedCount = keptCount ∧ foldOk = true ∧
    (mode = .claim → policyRc = 0 ∧ linkRc = 0) := by
  cases limit with
  | some n => simp [mkSweepOutcome, Outcome.code] at h
  | none =>
    unfold mkSweepOutcome at h
    dsimp only at h
    split at h
    · simp [Outcome.code] at h
    · rename_i hP3
      split at h
      · simp [Outcome.code] at h
      · rename_i hL3
        cases decline? with
        | some dr => simp [Outcome.code] at h
        | none =>
          dsimp only at h
          split at h
          · simp [Outcome.code] at h
          · rename_i hP0
            split at h
            · simp [Outcome.code] at h
            · rename_i hL0
              split at h
              · simp [Outcome.code] at h
              · rename_i hFold
                split at h
                · simp [Outcome.code] at h
                · rename_i hHdr
                  split at h
                  · simp [Outcome.code] at h
                  · rename_i hCnt
                    have hFold' : foldOk = true := by cases foldOk <;> simp_all
                    have hHdr' : headerOk = true := by cases headerOk <;> simp_all
                    have hCnt' : checkedCount = keptCount := by
                      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hCnt
                      exact hCnt
                    refine ⟨hHdr', rfl, hCnt', hFold', fun hm => ?_⟩
                    subst hm
                    have h1 : (RunMode.claim == RunMode.claim) = true → policyRc = 0 := by simpa [bne] using hP0
                    have h2 : (RunMode.claim == RunMode.claim) = true → linkRc = 0 := by simpa [bne] using hL0
                    exact ⟨h1 rfl, h2 rfl⟩

def Outcome.summary : Outcome → String
  | .accept r =>
    let m := match r.mode with | .claim => "claim" | .arena => "arena"
    s!"VERDICT accept mode={m} kept={r.keptCount} checked={r.checkedCount} total={r.totalDecls} code=0"
  | .reject r =>
    let why := match r with
      | .entryFailed idx names detail => s!"entry {idx} {names}: {detail}"
      | .kernelSim idx names c kp => let (t, w) := c.info; s!"entry {idx} {names}: {t}: {w} [{c.cite kp}]"
      | .policyFailed => "policy failed (P: false)"
      | .linkFailed => "two-parser link mismatch"
    s!"VERDICT reject code=1 class={r.rejectClass.tag} ({why})"
  | .decline d =>
    let why := match d with
      | .invalidCli msg => s!"cli: {msg}"
      | .ioError msg => s!"io: {msg}"
      | .unsupportedVersion msg => s!"version: {msg}"
      | .decodeError msg => s!"decode: {msg}"
      | .initFailed msg => s!"init: {msg}"
      | .limited lim tot => s!"limit={lim} of {tot} (partial fold cannot accept)"
      | .incompleteFold chk tot => s!"incomplete fold {chk}/{tot}"
      | .fuel idx names detail => s!"fuel at {idx} {names}: {detail}"
      | .unsupportedAxiom idx names ax => s!"unsupported non-core axiom {ax} at {idx} {names}"
      | .axiomOrder idx names ax => s!"refusal at {idx} {names}, at or before axiom {ax} (dependency order)"
      | .unsupportedKind idx kind => s!"unsupported declaration kind {kind} at {idx}"
      | .engineGap idx names what => s!"not decided at {idx} {names}: {what}"
      | .policyNotEvaluated rc => s!"policy not evaluated (rc={rc})"
      | .linkNotEvaluated => "link not evaluated"
      | .kernelClause what => s!"kernel-only clause: {what}"
    s!"VERDICT decline code=2 ({why})"

/-! ## Row failure classification (runs only on failing rows) -/

/-- Non-core axioms declared in `d.out` that `keptEntry` filters out of `runLog`. -/
def droppedAxioms (d : Dec) : Std.HashSet Name :=
  d.out.foldl (init := {}) fun s k =>
    match k.decl with
    | .axiomDecl v => if keptEntry k then s else s.insert v.name
    | _ => s

def isFuelMsg (m : String) : Bool :=
  m == "fuel" || m == "depth" || m == "beta" || m == "translation depth" ||
  m == "type fuel" || m == "type depth" || m == "type beta" || m == "type translation depth"

/-- The result cell and step count of `e`'s own `#row` line `l`: the text between the prefix `valRowLine` prints for
`e` and the last four cells, so a name or message holding tabs is never split. -/
def rowResult? (e : KDecl) (l : String) : Option (String × Nat) :=
  match e.decl with
  | .defnDecl { name, .. } | .thmDecl { name, .. } | .opaqueDecl { name, .. } =>
    let pre := s!"#row {kindOf e.decl}\t{name}\t"
    if l.startsWith pre then
      let cells := (l.drop pre.length).toString.splitOn "\t"
      let n := cells.length
      if 5 ≤ n then some ("\t".intercalate (cells.take (n - 4)), (cells[n - 3]?.bind (·.toNat?)).getD 0) else none
    else none
  | _ =>
    if l.startsWith "#row " then
      let cells := l.splitOn "\t"
      cells[cells.length - 4]?.map (·, 0)
    else none

def findFuelInTrace (e : KDecl) (tr : Tr) : Option String :=
  tr.findSome? fun l =>
    if l == "STOP compaction" then some l
    else (rowResult? e l).bind fun (res, _) =>
      if res.startsWith "fail:" && isFuelMsg (res.drop 5).toString then some (res.drop 5).toString else none

/-- A failure detail that names a constant the environment lacks. -/
def missingConst (detail : String) : Bool :=
  ["fail:", "fail:type "].any fun p =>
    detail.startsWith (p ++ "unknown constant ") ||
      detail.startsWith (p ++ "const ") && detail.endsWith ": not in the environment"

def findConstId (s : SStore) (targets : Std.HashSet Name) :
    Nat → Nat → Std.HashSet Nat → Option Name × Std.HashSet Nat
  | 0, _, vis => (none, vis)
  | fuel + 1, i, vis =>
    if vis.contains i then (none, vis)
    else
      let vis := vis.insert i
      match s.nodes[i]? with
      | some (.const c _) => if targets.contains c then (some c, vis) else (none, vis)
      | some (.proj S _ e) =>
        if targets.contains S then (some S, vis) else findConstId s targets fuel e vis
      | some (.app f a) =>
        match findConstId s targets fuel f vis with
        | (some c, vis') => (some c, vis')
        | (none, vis') => findConstId s targets fuel a vis'
      | some (.lam _ t b _) | some (.pi _ t b _) =>
        match findConstId s targets fuel t vis with
        | (some c, vis') => (some c, vis')
        | (none, vis') => findConstId s targets fuel b vis'
      | some (.letE _ t w b _) =>
        match findConstId s targets fuel t vis with
        | (some c, vis') => (some c, vis')
        | (none, vis') =>
          match findConstId s targets fuel w vis' with
          | (some c, vis'') => (some c, vis'')
          | (none, vis'') => findConstId s targets fuel b vis''
      | _ => (none, vis)

def findConstExpr (targets : Std.HashSet Name) (e : Expr) (vis : Std.HashSet Expr) :
    Option Name × Std.HashSet Expr :=
  if vis.contains e then (none, vis)
  else
    let vis := vis.insert e
    match e with
    | .const c _ => if targets.contains c then (some c, vis) else (none, vis)
    | .proj S _ b =>
      if targets.contains S then (some S, vis) else findConstExpr targets b vis
    | .app f a =>
      match findConstExpr targets f vis with
      | (some c, vis') => (some c, vis')
      | (none, vis') => findConstExpr targets a vis'
    | .lam _ t b _ | .forallE _ t b _ =>
      match findConstExpr targets t vis with
      | (some c, vis') => (some c, vis')
      | (none, vis') => findConstExpr targets b vis'
    | .letE _ t v b _ =>
      match findConstExpr targets t vis with
      | (some c, vis') => (some c, vis')
      | (none, vis') =>
        match findConstExpr targets v vis' with
        | (some c, vis'') => (some c, vis'')
        | (none, vis'') => findConstExpr targets b vis''
    | .mdata _ b => findConstExpr targets b vis
    | _ => (none, vis)

def findDroppedRef (src : SStore) (droppedDeps : Std.HashSet Name) (e : KDecl) (eid : Array Nat) : Option Name :=
  if droppedDeps.isEmpty then none
  else
    match valParts e eid with
    | some (_, _, tyS, valS) =>
      match findConstId src droppedDeps (tyS + 1) tyS {} with
      | (some c, _) => some c
      | (none, vis) => (findConstId src droppedDeps (valS + 1) valS vis).1
    | none =>
      ((declTerms e.decl).foldl (init := (none, ({} : Std.HashSet Expr))) fun (found, vis) term =>
        match found with
        | some _ => (found, vis)
        | none => findConstExpr droppedDeps term vis).1

def rowFailDetail (idx : Nat) (e : KDecl) (tr : Tr) : String :=
  let fromRow := tr.findSome? fun l =>
    (rowResult? e l).bind fun (res, _) => if res.startsWith "fail" then some res else none
  let fromTag := tr.findSome? fun l =>
    if l.startsWith "SPECFAIL " || l.startsWith "FRESHFAIL " || l.startsWith "NESTWF " ||
       l.startsWith "GENFAIL " || l.startsWith "TEMPLCORE " || l.startsWith "TEMPLFREE " ||
       l.startsWith "CORETYPED " || l.startsWith "LETTYPED " || l.startsWith "UDIMAGE " ||
       l.startsWith "PLAINREFUSED " || l.startsWith "STOP " then some (l.replace "@K@" (toString idx))
    else none
  fromRow.orElse (fun _ => fromTag) |>.getD "spec or freshness check failed"

/-- `nestedGenRow`'s and `plainBlock`'s trace tags for a block shape that `nestedRow_ok` or `plainRefusedB` excludes: the
row refuses every block of the shape, well typed or not. -/
def gapTags : List (String × String) :=
  [("UDPROJ ", "a projection in the types of a nested inductive"), ("NESTAUX ", "a nested container of a level that may be 0"),
   ("NESTGEN ", "a nested block whose generated typings need a certificate"),
   ("PLAINREFUSED ", "a mutual block with a type that has one constructor and no recursion")]

/-- A trace line of a check that failed. -/
def failedLine (l : String) : Bool :=
  (l.startsWith "#cnt " && ["-false", "-fail", "refused"].any (l.endsWith ·)) ||
    ["TEMPLFREE ", "LITVNAME ", "NESTDATA ", "NESTUV ", "STOP "].any (l.startsWith ·)

/-- The excluded shape, when it is the row's only refusal. -/
def rowGap? (tr : Tr) : Option String :=
  if tr.any failedLine then none
  else gapTags.findSome? fun (t, w) => if tr.any (·.startsWith t) then some w else none

def classifyRowFailure (src : SStore) (droppedDeps : Std.HashSet Name) (idx : Nat) (e : KDecl)
    (eid : Array Nat) (tr : Tr) : Except DeclineReason RejectReason × Std.HashSet Name :=
  let names := declNamesK e
  if let some msg := findFuelInTrace e tr then
    (.error (.fuel idx names msg), droppedDeps)
  else if let some ax := findDroppedRef src droppedDeps e eid then
    let dropped' := names.foldl (fun s n => s.insert n) droppedDeps
    (.error (.unsupportedAxiom idx names ax), dropped')
  else
    match e.decl with
    | .mutualDefnDecl _ => (.error (.unsupportedKind idx "mutual"), droppedDeps)
    | .inductDecl _ _ _ true => (.error (.engineGap idx names "an unsafe inductive type"), droppedDeps)
    | _ =>
      if names.any fun n => isLitVB n || Soulgem.Spec.IsLitNameG n then
        (.error (.engineGap idx names "a name under a root the literal encoding reserves"), droppedDeps)
      else if let some w := rowGap? tr then (.error (.engineGap idx names w), droppedDeps)
      else (.ok (.entryFailed idx names (rowFailDetail idx e tr)), droppedDeps)

/-- The run's first decline and first reject after one more failing row. An `engineGap` after a reject is not recorded:
`mkSweepOutcome` reports a decline before a reject. -/
def noteFailure (d? : Option DeclineReason) (r? : Option RejectReason) :
    Except DeclineReason RejectReason → Option DeclineReason × Option RejectReason
  | .ok r => (d?, r? <|> some r)
  | .error d => (if r?.isSome && d matches .engineGap .. then d? else d? <|> some d, r?)

/-- The line number and text of an error `decodeLineAny` or `decodeFileC` prefixes with `line N: `. -/
def lineError? (m : String) : Option (Nat × String) :=
  if m.startsWith "line " then
    let r := (m.drop 5).toString
    let ds := (r.takeWhile Char.isDigit).toString
    ds.toNat?.map (·, (r.drop (ds.length + 2)).toString)
  else none

/-- Every error text of `Sgcheck/Decode.lean` and `ArenaRead.lean` starts with fixed words, and only `Rd.record`'s
version check starts with these. -/
def decodeDecline (msg : String) : DeclineReason :=
  if (lineError? msg).any (·.2.startsWith "export format ") then .unsupportedVersion msg else .decodeError msg

def decodeFileOutcomeC (path : System.FilePath) : IO (Except DeclineReason {d : Dec // DecodedOK d}) := do
  let openRes : Except DeclineReason Unit ← try
    let _ ← IO.FS.Handle.mk path .read
    pure (.ok ())
  catch e =>
    pure (.error (.ioError (toString e)))
  match openRes with
  | .error dr => return .error dr
  | .ok () =>
    try
      return .ok (← Sgcheck.decodeFileC path)
    catch e =>
      let msg := toString e
      return .error (if msg.startsWith "line " || msg == "no header line" then decodeDecline msg else .ioError msg)

def decodeFileOutcome (path : System.FilePath) : IO (Except DeclineReason Dec) :=
  (·.map (·.1)) <$> decodeFileOutcomeC path

end Sgcheck.U.Sweep
