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
  | dupLevels | paramArity | notSort | ctorHead | orphanCtor | blockCycle | typeNotType | projProp
  deriving Repr, DecidableEq

def KernelClause.info : KernelClause → String × String × String
  | .dupLevels => ("dupLevels", "duplicate universe parameters", "environment.cpp 110-121; inductive.cpp 857")
  | .paramArity => ("paramArity", "an inductive type with fewer Π binders than parameters", "inductive.cpp 1127-1141")
  | .notSort => ("notSort", "an inductive type whose whnf is neither a Π nor a sort",
      "type_checker.cpp 702-732; inductive.cpp 252-276")
  | .ctorHead => ("ctorHead", "a constructor whose result is not its inductive type", "inductive.cpp 444-483")
  | .orphanCtor => ("orphanCtor", "a constructor that no inductive type lists",
      "Replay.lean checkPostponedConstructors")
  | .blockCycle => ("blockCycle", "inductive blocks that name each other in a cycle", "Replay.lean 109-125, 179-185")
  | .typeNotType => ("typeNotType", "a stated type whose type is a Π",
      "environment.cpp 126-131; type_checker.cpp 62-71")
  | .projProp => ("projProp", "a projection out of a proof past a field that is not a proposition",
      "type_checker.cpp 247-292, 379-385")

def KernelClause.all : List KernelClause :=
  [.dupLevels, .paramArity, .notSort, .ctorHead, .orphanCtor, .blockCycle, .typeNotType, .projProp]

theorem KernelClause.mem_all (c : KernelClause) : c ∈ KernelClause.all := by cases c <;> decide

/-- Evidenced reasons to exit `1` (proof/export rejected). -/
inductive RejectReason where
  | entryFailed (idx : Nat) (names : List Name) (detail : String)
  | kernelSim (idx : Nat) (names : List Name) (clause : KernelClause)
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
  | .kernelClause => "a syntactic clause simulating a v4.36.0 kernel refusal fired; argued from the kernel " ++
      "source and run against leanchecker v4.36.0, not proved; it may read an export the decoder refuses"

def rejectMeaningLines : List String :=
  RejectClass.all.map (fun c => s!"- `class={c.tag}`: {c.meaning}.") ++
  KernelClause.all.map fun c => let (t, w, src) := c.info; s!"  - `{t}`: {w} (v4.36.0 {src})."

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

/-- Pure typed verdict of a checker run. -/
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

/-- Single-line human-readable summary of an `Outcome`. -/
def Outcome.summary : Outcome → String
  | .accept r =>
    let m := match r.mode with | .claim => "claim" | .arena => "arena"
    s!"VERDICT accept mode={m} kept={r.keptCount} checked={r.checkedCount} total={r.totalDecls} code=0"
  | .reject r =>
    let why := match r with
      | .entryFailed idx names detail => s!"entry {idx} {names}: {detail}"
      | .kernelSim idx names c => let (t, w, src) := c.info; s!"entry {idx} {names}: {t}: {w} [v4.36.0 {src}]"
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

def findFuelInTrace (tr : Tr) : Option String :=
  tr.findSome? fun l =>
    if l == "STOP compaction" then some l
    else if l.startsWith "#row " then
      match (l.drop 5).toString.splitOn "\t" with
      | _ :: _ :: res :: _ =>
        if res.startsWith "fail:" then
          let msg := (res.drop 5).toString
          if isFuelMsg msg then some msg else none
        else none
      | _ => none
    else none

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

def rowFailDetail (idx : Nat) (tr : Tr) : String :=
  let fromRow := tr.findSome? fun l =>
    if l.startsWith "#row " then
      match (l.drop 5).toString.splitOn "\t" with
      | _ :: _ :: res :: _ => if res.startsWith "fail" then some res else none
      | _ => none
    else none
  let fromTag := tr.findSome? fun l =>
    if l.startsWith "SPECFAIL " || l.startsWith "FRESHFAIL " || l.startsWith "NESTWF " ||
       l.startsWith "GENFAIL " || l.startsWith "TEMPLCORE " || l.startsWith "TEMPLFREE " ||
       l.startsWith "CORETYPED " || l.startsWith "LETTYPED " || l.startsWith "UDIMAGE " ||
       l.startsWith "PLAINREFUSED " || l.startsWith "STOP " then some (l.replace "@K@" (toString idx))
    else none
  fromRow.orElse (fun _ => fromTag) |>.getD "spec or freshness check failed"

def classifyRowFailure (src : SStore) (droppedDeps : Std.HashSet Name) (idx : Nat) (e : KDecl)
    (eid : Array Nat) (tr : Tr) : Except DeclineReason RejectReason × Std.HashSet Name :=
  let names := declNamesK e
  if let some msg := findFuelInTrace tr then
    (.error (.fuel idx names msg), droppedDeps)
  else if let some ax := findDroppedRef src droppedDeps e eid then
    let dropped' := names.foldl (fun s n => s.insert n) droppedDeps
    (.error (.unsupportedAxiom idx names ax), dropped')
  else
    match e.decl with
    | .mutualDefnDecl _ => (.error (.unsupportedKind idx "mutual"), droppedDeps)
    | _ => (.ok (.entryFailed idx names (rowFailDetail idx tr)), droppedDeps)

def decodeFileOutcome (path : System.FilePath) : IO (Except DeclineReason Dec) := do
  let openRes : Except DeclineReason Unit ← try
    let _ ← IO.FS.Handle.mk path .read
    pure (.ok ())
  catch e =>
    pure (.error (.ioError (toString e)))
  match openRes with
  | .error dr => return .error dr
  | .ok () =>
    try
      let d ← Sgcheck.decodeFile path
      return .ok d
    catch e =>
      let msg := toString e
      if (msg.splitOn "export format ").length > 1 then
        return .error (.unsupportedVersion msg)
      else if msg.startsWith "line " || msg == "no header line" then
        return .error (.decodeError msg)
      else
        return .error (.ioError msg)

end Sgcheck.U.Sweep
