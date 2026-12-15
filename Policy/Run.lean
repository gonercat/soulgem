import Policy.Defs

/-!
# P's evaluation on one export, shared by the `policy` executable and the claim binary `sgcheck-u`

`parseE` refuses a binary whose Lean is not the vendored Replay's, then parses the export with R's parser; `evalOn`
prints each clause's count, the two differentials and `P: true|false`, and returns 0 (P holds), 1 (P fails) or 3 (not
evaluated). `verdict` is the two in a row, with no plant. P compares `E` with the literal (Policy/Defs.lean), so no baseline file is read and no child
process is started. Policy/Main.lean keeps the plants.
-/

namespace Soulgem.Policy.Run
open Lean Soulgem.Policy

/-- The opaque equality Replay uses, for the differential only: `Expr.eqv`, alpha-equivalence (src/Lean/Expr.lean:803-811). -/
def ciEqOpaque (a b : ConstantInfo) : Bool :=
  let ee (x y : Expr) := Expr.eqv x y
  let cv (x y : ConstantVal) := x.name == y.name && x.levelParams == y.levelParams && ee x.type y.type
  let rr (x y : List RecursorRule) := x.length == y.length &&
    (x.zip y).all fun (r, q) => r.ctor == q.ctor && r.nfields == q.nfields && ee r.rhs q.rhs
  match a, b with
  | .axiomInfo a, .axiomInfo b => cv a.toConstantVal b.toConstantVal && a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b => cv a.toConstantVal b.toConstantVal && ee a.value b.value &&
      a.hints == b.hints && a.safety == b.safety && a.all == b.all
  | .thmInfo a, .thmInfo b => cv a.toConstantVal b.toConstantVal && ee a.value b.value && a.all == b.all
  | .opaqueInfo a, .opaqueInfo b => cv a.toConstantVal b.toConstantVal && ee a.value b.value &&
      a.isUnsafe == b.isUnsafe && a.all == b.all
  | .quotInfo a, .quotInfo b => cv a.toConstantVal b.toConstantVal && a.kind == b.kind
  | .inductInfo a, .inductInfo b => cv a.toConstantVal b.toConstantVal && a.numParams == b.numParams &&
      a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
      a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => cv a.toConstantVal b.toConstantVal && a.induct == b.induct && a.cidx == b.cidx &&
      a.numParams == b.numParams && a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b => cv a.toConstantVal b.toConstantVal && a.all == b.all &&
      a.numParams == b.numParams && a.numIndices == b.numIndices && a.numMotives == b.numMotives &&
      a.numMinors == b.numMinors && rr a.rules b.rules && a.k == b.k && a.isUnsafe == b.isUnsafe
  | _, _ => false

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "defn" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def hintsStr : ReducibilityHints → String
  | .opaque => "opaque" | .abbrev => "abbrev" | .regular h => s!"regular {h}"

/-- The fields where two declarations differ, for a clause-1 violation's diagnosis (fields of `ciEq`). -/
def ciDiff (a b : ConstantInfo) : List String :=
  let f (tag : String) (ok : Bool) : List String := if ok then [] else [tag]
  let base := f "name" (a.name == b.name) ++ f "levelParams" (a.levelParams == b.levelParams) ++
    f "type" (exprEq a.type b.type)
  match a, b with
  | .defnInfo x, .defnInfo y => base ++ f "value" (exprEq x.value y.value) ++
      f s!"hints {hintsStr x.hints} vs {hintsStr y.hints}" (x.hints == y.hints) ++ f "safety" (x.safety == y.safety) ++
      f s!"all {x.all} vs {y.all}" (x.all == y.all)
  | .thmInfo x, .thmInfo y => base ++ f "value" (exprEq x.value y.value) ++ f s!"all {x.all} vs {y.all}" (x.all == y.all)
  | .recInfo x, .recInfo y => base ++ f "rules" (rulesEq x.rules y.rules) ++ f "all" (x.all == y.all) ++
      f "k" (x.k == y.k) ++ f "counts" (x.numParams == y.numParams && x.numIndices == y.numIndices &&
        x.numMotives == y.numMotives && x.numMinors == y.numMinors)
  | _, _ => if kindOf a == kindOf b then base ++ ["other field"] else [s!"kind {kindOf a} vs {kindOf b}"]

def biStr : BinderInfo → String
  | .default => "default" | .implicit => "implicit" | .strictImplicit => "strict" | .instImplicit => "inst"

/-- The first place two expressions differ (a path and both heads), for the diagnosis only. -/
partial def exprFirstDiff (a b : Expr) (path : String := "") : Option String :=
  if exprEq a b then none else
  let here := some s!"{path}: {a.ctorName} {(toString a).take 120} | {b.ctorName} {(toString b).take 120}"
  match a, b with
  | .app f x, .app g y => (exprFirstDiff f g (path ++ ".f")).orElse fun _ =>
      (exprFirstDiff x y (path ++ ".a")).orElse fun _ => here
  | .lam n t c bi, .lam m s d bj | .forallE n t c bi, .forallE m s d bj =>
      if n != m || bi != bj then some s!"{path}: binder {n} {biStr bi} vs {m} {biStr bj}" else
      (exprFirstDiff t s (path ++ ".t")).orElse fun _ => (exprFirstDiff c d (path ++ ".b")).orElse fun _ => here
  | .letE n t v c nd, .letE m s w d nd' =>
      if n != m || nd != nd' then some s!"{path}: let {n} {nd} vs {m} {nd'}" else
      (exprFirstDiff t s (path ++ ".t")).orElse fun _ => (exprFirstDiff v w (path ++ ".v")).orElse fun _ =>
        (exprFirstDiff c d (path ++ ".b")).orElse fun _ => here
  | .mdata _ x, .mdata _ y => (exprFirstDiff x y (path ++ ".m")).orElse fun _ => here
  | .proj _ _ x, .proj _ _ y => (exprFirstDiff x y (path ++ ".p")).orElse fun _ => here
  | _, _ => here

def valueOf? : ConstantInfo → Option Expr
  | .defnInfo x => some x.value | .thmInfo x => some x.value | .opaqueInfo x => some x.value | _ => none

def diagnose (L E : Env) (xs : Array Name) : IO Unit := do
  for n in xs.qsort (·.toString < ·.toString) do
    match L[n]?, E[n]? with
    | some a, some b =>
        IO.println s!"  diff {n}: {ciDiff a b}"
        if let some d := exprFirstDiff a.type b.type "type" then IO.println s!"    {d}"
        if let (some x, some y) := (valueOf? a, valueOf? b) then
          if let some d := exprFirstDiff x y "value" then IO.println s!"    {d}"
    | a, b => IO.println s!"  diff {n}: in the literal {a.isSome}, in E {b.isSome}"

def parseFile (path : String) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)

def showFirst (xs : Array Name) (k : Nat := 8) : String :=
  let ss := (xs.qsort (·.toString < ·.toString)).toList.take k |>.map toString
  if xs.size > k then s!"{ss} ..." else s!"{ss}"

def report (label : String) (xs : Array Name) : IO Unit :=
  IO.println s!"{label}: {xs.size} {showFirst xs}"

/-- X5's population: constructors whose type names a constructor of their own block. -/
def x5Census (E : Env) : Array Name :=
  E.fold (init := #[]) fun acc n c =>
    match c with
    | .ctorInfo C => match E[C.induct]? with
      | some (.inductInfo I) =>
          let sibs : Array Name := I.all.foldl (init := #[]) fun (s : Array Name) (m : Name) => match E[m]? with
            | some (.inductInfo J) => s ++ J.ctors.toArray
            | _ => s
          if (exprConsts C.type #[]).any sibs.contains then acc.push n else acc
      | _ => acc
    | _ => acc

def time (label : String) (x : IO α) : IO α := do
  let t0 ← IO.monoMsNow
  let r ← x
  IO.println s!"time {label}: {(← IO.monoMsNow) - t0} ms"
  return r

/-- The literal as a map, for the reports and the differential (P reads `Pin.pinned` through `pinOf`). -/
def litMap : Env := Pin.pinned.foldl (fun m c => m.insert c.name c) {}

/-- The toolchain refusal, then `E`'s parse; `none` once a refusal is printed. P reads no other file. -/
def parseE (ePath : String) : IO (Option LeanExport.ExportedEnv) := do
  -- P runs Replay's code as vendored from one toolchain; a binary built with another is not that P.
  IO.println s!"Lean githash {Lean.githash}; vendored from {Vendored.toolchainGithash}: {Lean.githash == Vendored.toolchainGithash}"
  unless Lean.githash == Vendored.toolchainGithash do
    IO.println "P: not evaluated (this binary's Lean is not the toolchain Replay was vendored from)"; return none
  let E ← time "parse E" (parseFile ePath)
  IO.println s!"E: {ePath}"
  return some E

/-- P's clauses, the differentials and the verdict on `E`'s map; `plantW` adds the planted disagreements `du`/`dc`
of `policy --plant` (none from `verdict`). -/
def evalOn (Em : Env) (plantW : Option String) : IO UInt32 := do
  IO.println s!"literal: {Pin.pinned.length} entries, {litMap.size} distinct names; E: {Em.size} constants"
  IO.println s!"literal closed under refs: {litClosed}"
  let vL := clauseLit Em
  report "clause L (pinned entries present and equal)" vL
  diagnose litMap Em vL
  let nInd := Em.fold (init := 0) fun n _ c => match c with | .inductInfo _ => n + 1 | _ => n
  let trace ← time "replay trace" (pure (replayTrace Em))
  match trace with
  | .error e =>
    IO.println s!"replay trace refuses: {e.take 300}"
    IO.println "clause 3 (computed fields): not evaluated (no trace)"
    report "clause 4 (native reduction, empty at 4.36)" (clause4 Em)
    report "clause 5 (quotient names)" (clause5 Em)
    IO.println "clause 6 (accounted): not evaluated (no trace)"
  | .ok T =>
    IO.println s!"replay trace: {T.sent.size} blocks sent, {T.built.size} types built, {T.given.size} given, compared {T.comparedCtors.size} constructors and {T.comparedRecs.size} recursors"
    IO.println s!"clause 3 read {nInd} inductInfo"
    report "clause 3 (computed fields)" (← time "clause 3" (pure (clause3 Em T)))
    report "clause 4 (native reduction, empty at 4.36)" (clause4 Em)
    report "clause 5 (quotient names)" (clause5 Em)
    let safe := Em.fold (init := 0) fun n _ c => if c.isUnsafe || c.isPartial then n else n + 1
    IO.println s!"clause 6 read {safe} safe non-partial names"
    report "clause 6 (accounted)" (← time "clause 6" (pure (clause6 Em T)))
  -- The form of P relative to B, with B = this export. The claim's P reads the literal, so the literal's
  -- provenance ("B_K computed from the 4.36 Init export") is checked here: B_K of this export has exactly
  -- the literal's names, and P relative to this export holds. On the Init export B is the baseline itself, so
  -- `inPolicy_of_inPolicyB`'s hypothesis is inhabited at Init and the literal's containment is not vacuous. Plants `lx`,
  -- `lm` and `ld` add, drop or duplicate one name of the literal in this comparison only.
  let kplan ← match bk Em with
    | none => do IO.println "B_K of this export: the closure did not converge"; pure false
    | some k => do
      let outside := Em.fold (init := (none : Option Name)) fun a n _ =>
        a.orElse fun _ => if k.contains n then none else some n
      let lit := Pin.pinned.map (·.name)
      let names := match plantW with
        | some "lx" => lit ++ outside.toList
        | some "lm" => lit.drop 1
        | some "ld" => (match lit with
          | a :: _ :: rest => a :: a :: rest
          | l => l)
        | _ => lit
      -- Compared as sets: the literal's names are distinct, as many as `B_K`'s, and each in `B_K`. A list length
      -- stood in for the set size before, so one entry pasted over another (one name twice, one gone) kept the count
      -- and read true (plant `ld`).
      let distinct := names.foldl (fun s n => s.insert n) ({} : Std.HashSet Name)
      let same := distinct.size == names.length && k.size == distinct.size && names.all k.contains
      let dups := if distinct.size == names.length then "" else s!" ({distinct.size} distinct)"
      IO.println s!"B_K of this export: {k.size} names; the literal's {names.length}{dups}; the same set: {same}"
      report "clause 0 with B = this export" (clause0 Em k)
      report "B_K members this export lacks" (missingInB Em k)
      report "clause 2 (keyed names in B_K)" (clause2 k)
      -- `policyB E E` (Policy/Defs.lean) on the trace computed above: `bk` gave `k`, and `policyWith` is this match.
      let kb := match trace with
        | .ok T => policyOnTrace Em Em k T
        | .error _ => false
      IO.println s!"K-plan's P with B = this export: {kb}"
      pure (same && kb)
  -- Differential: on each pinned entry (the literal against E) and on neighbouring sorted pairs (mostly unequal).
  let kSorted := (Pin.pinned.toArray.map (·.name)).qsort (·.toString < ·.toString)
  let mut agree := 0
  let mut disagree : Array Name := #[]
  let mut eqTrue := 0
  for i in [0:kSorted.size] do
    let n := kSorted[i]!
    let pairs : List (Option ConstantInfo × Option ConstantInfo) :=
      [(litMap[n]?, Em[n]?), (litMap[n]?, litMap[kSorted[(i + 1) % kSorted.size]!]?)]
    for (a?, b?) in pairs do
      if let (some a, some b) := (a?, b?) then
        let s := ciEq a b
        if s == ciEqOpaque a b then agree := agree + 1 else disagree := disagree.push n
        if s then eqTrue := eqTrue + 1
  if plantW == some "dc" then disagree := disagree.push `planted.dc
  IO.println s!"differential ciEq vs Expr.eqv: {agree} agree ({eqTrue} equal), {disagree.size} disagree {showFirst disagree}"
  -- The model's used-constant sets come from `usedConsts` (Policy/Struct.lean), Replay's from the opaque
  -- `getUsedConstantsAsSet`; the trace is R's only if they are equal sets (equal sets iterate alike).
  let (uAgree, uDiff) := Em.fold (init := (0, #[])) fun (a, d) n c =>
    if (usedConsts c).toList == c.getUsedConstantsAsSet.toList then (a + 1, d) else (a, d.push n)
  let uDiff := if plantW == some "du" then uDiff.push `planted.du else uDiff
  IO.println s!"used-constants differential: {uAgree} agree, {uDiff.size} disagree {showFirst uDiff}"
  report "X5 census (info: constructor type names a sibling constructor)" (x5Census Em)
  -- `policyL` on this map is `policyLOnTrace` on the trace computed above, or false when there is none: evaluated
  -- here without a second model run.
  let p := match trace with
    | .ok T => policyLOnTrace Em T
    | .error _ => false
  -- The trace above is R's run only if P's used-constant sets are Replay's, and P's record equality is the one Replay's
  -- comparisons use only if `ciEq` agrees with `Expr.eqv`: a disagreement in either leaves the verdict unread.
  if disagree.size + uDiff.size > 0 then
    IO.println s!"P: not evaluated (a differential disagrees: ciEq {disagree.size}, used constants {uDiff.size}; K-plan §3.2)"
    return 3
  if p && !kplan then
    IO.println "P: not evaluated (the literal is not B_K of this export; critic n4card r3 B1)"
    return 3
  IO.println s!"P: {p}"
  return (if p then 0 else 1)

/-- P on one export file, no plant: exit 0, 1 or 3 as `evalOn`. -/
def verdict (ePath : String) : IO UInt32 := do
  let some E ← parseE ePath | return 3
  evalOn E.constMap none

end Soulgem.Policy.Run
