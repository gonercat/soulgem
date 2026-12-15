import Lean
import Policy.Defs
import Policy.ReplayVendored

/-!
# `mutants`: P against the replay property on generated mutants

The property: for every safe, non-partial name `n` of E, R's final environment holds `n` with E's record. This
instrument measures it on the exports P admits, on mutants of an honest export H
(the 4.36 Init export), without any kernel:

- each mutant perturbs one field of one declaration (every field of every `ConstantInfo` kind; the field list is
  checked at build time against Lean's own structure definitions, and the run prints the fields no mutant reached), or
  copies, renames, erases or re-kinds a declaration, or swaps `all`/`ctors` between two blocks;
- P decides it (`clause1..5`, with `B_K` computed once from B = H);
- when P admits it, MR runs: Replay's own code (`Policy/ReplayVendored.lean`, generated from the toolchain's source)
  over the model kernel of `Policy/ReplayModel.lean`, then `checkExport`'s quotient post-check (LeanChecker.lean:79-89);
- the property is scored on MR's final environment. A violation is *certain* when the model knows the kernel's record
  (taken from H's own replay, or built from the declaration as the kernel builds it); otherwise it is *unknown*.

A **missed shape** is a mutant P admits, MR completes, and the property fails with certainty: an export in P that R, if it
accepts it, mishandles. Since the model accepts more than the kernel does, a missed shape reads "if R accepts".

`mutants B.ndjson OUT.tsv [--per N [--shard I M [--sub BIG.ndjson]]]` (N targets per shape class, default 2). H is B,
or with `--sub` the closed sub-export of BIG that `subExport` builds: Init has no mutual block outside `B_K`, so the
mutual class needs another honest export (Mathlib's).
Controls printed first: MR on H without and with the table (0 violations; every block known with the table).
-/

namespace Soulgem.Policy.Mutants

open Lean Soulgem.Policy

/-! ## The field denominator -/

/-- The fields mutated, per structure, in Lean's declaration order (`toConstantVal` stands for `ConstantVal`'s). -/
def mutFields : List (Name × List String) :=
  [(``ConstantVal, ["name", "levelParams", "type"]), (``AxiomVal, ["isUnsafe"]),
   (``DefinitionVal, ["value", "hints", "safety", "all"]), (``TheoremVal, ["value", "all"]),
   (``OpaqueVal, ["value", "isUnsafe", "all"]), (``QuotVal, ["kind"]),
   (``InductiveVal, ["numParams", "numIndices", "all", "ctors", "numNested", "isRec", "isUnsafe", "isReflexive"]),
   (``ConstructorVal, ["induct", "cidx", "numParams", "numFields", "isUnsafe"]),
   (``RecursorVal, ["all", "numParams", "numIndices", "numMotives", "numMinors", "rules", "k", "isUnsafe"]),
   (``RecursorRule, ["ctor", "nfields", "rhs"])]

-- The build fails if Lean's structures have a field this list lacks, or if `ConstantInfo` has another kind.
run_meta do
  let env ← getEnv
  for (s, listed) in mutFields do
    let fs := (getStructureFields env s).toList.map toString |>.filter (· != "toConstantVal")
    unless fs == listed do throwError "mutFields: {s} has fields {fs}, the list says {listed}"
  let some (.inductInfo ci) := env.find? ``ConstantInfo | throwError "ConstantInfo is not an inductive"
  let kinds := ci.ctors.map (·.componentsRev.head!.toString)
  unless kinds == ["axiomInfo", "defnInfo", "thmInfo", "opaqueInfo", "quotInfo", "inductInfo", "ctorInfo",
      "recInfo"] do
    throwError "ConstantInfo has kinds {kinds}"

/-! ## Mutation operators -/

def setCV : ConstantInfo → ConstantVal → ConstantInfo
  | .axiomInfo v, cv => .axiomInfo { v with toConstantVal := cv }
  | .defnInfo v, cv => .defnInfo { v with toConstantVal := cv }
  | .thmInfo v, cv => .thmInfo { v with toConstantVal := cv }
  | .opaqueInfo v, cv => .opaqueInfo { v with toConstantVal := cv }
  | .quotInfo v, cv => .quotInfo { v with toConstantVal := cv }
  | .inductInfo v, cv => .inductInfo { v with toConstantVal := cv }
  | .ctorInfo v, cv => .ctorInfo { v with toConstantVal := cv }
  | .recInfo v, cv => .recInfo { v with toConstantVal := cv }

def natMuts (x : Nat) : List (String × Nat) := ("inc", x + 1) :: (if x > 0 then [("dec", x - 1)] else [])

def changed [BEq α] (x : α) (ms : List (String × α)) : List (String × α) := ms.filter (·.2 != x)

def listMuts (xs : List Name) (other : Name) (otherList : List Name) : List (String × List Name) :=
  changed xs [("rev", xs.reverse), ("dropHead", xs.drop 1), ("appendOther", xs ++ [other]),
    ("dupHead", xs.take 1 ++ xs), ("empty", []), ("swap", otherList)]

def exprMuts (e other : Expr) : List (String × Expr) := changed e [("sort0", .sort .zero), ("other", other)]

def tagged (field : String) (ms : List (String × α)) (f : α → ConstantInfo) : List (String × ConstantInfo) :=
  ms.map fun (t, x) => (s!"{field}.{t}", f x)

/-- Declaration-level field mutations of `c`; `o` is another declaration of the same kind (for swaps), `oInd` and
`oCtor` an inductive and a constructor of another block. -/
def fieldMuts (c o : ConstantInfo) (oInd oCtor : Name) : List (String × ConstantInfo) :=
  let cv := c.toConstantVal
  let base :=
    tagged "ConstantVal.levelParams"
      (changed cv.levelParams [("append", cv.levelParams ++ [`u_mut]), ("dropHead", cv.levelParams.drop 1),
        ("rev", cv.levelParams.reverse)]) (fun l => setCV c { cv with levelParams := l }) ++
    tagged "ConstantVal.type" (exprMuts cv.type o.type) (fun e => setCV c { cv with type := e })
  let oValue := match o with
    | .defnInfo w => w.value | .thmInfo w => w.value | .opaqueInfo w => w.value | _ => .sort .zero
  let oAll := match o with
    | .defnInfo w => w.all | .thmInfo w => w.all | .opaqueInfo w => w.all | .inductInfo w => w.all
    | .recInfo w => w.all | _ => []
  base ++ match c with
  | .axiomInfo v => [("AxiomVal.isUnsafe.flip", .axiomInfo { v with isUnsafe := !v.isUnsafe })]
  | .defnInfo v =>
    tagged "DefinitionVal.value" (exprMuts v.value oValue) (fun e => .defnInfo { v with value := e }) ++
    tagged "DefinitionVal.hints"
      (changed v.hints [("opaque", .opaque), ("abbrev", .abbrev), ("regular0", .regular 0), ("regular1", .regular 1)])
      (fun h => .defnInfo { v with hints := h }) ++
    tagged "DefinitionVal.safety"
      (changed v.safety [("safe", .safe), ("unsafe", .unsafe), ("partial", .partial)])
      (fun s => .defnInfo { v with safety := s }) ++
    tagged "DefinitionVal.all" (listMuts v.all o.name oAll) (fun l => .defnInfo { v with all := l })
  | .thmInfo v =>
    tagged "TheoremVal.value" (exprMuts v.value oValue) (fun e => .thmInfo { v with value := e }) ++
    tagged "TheoremVal.all" (listMuts v.all o.name oAll) (fun l => .thmInfo { v with all := l })
  | .opaqueInfo v =>
    tagged "OpaqueVal.value" (exprMuts v.value oValue) (fun e => .opaqueInfo { v with value := e }) ++
    [("OpaqueVal.isUnsafe.flip", .opaqueInfo { v with isUnsafe := !v.isUnsafe })] ++
    tagged "OpaqueVal.all" (listMuts v.all o.name oAll) (fun l => .opaqueInfo { v with all := l })
  | .quotInfo v =>
    tagged "QuotVal.kind" (changed v.kind [("type", .type), ("ctor", .ctor), ("lift", .lift), ("ind", .ind)])
      (fun k => .quotInfo { v with kind := k })
  | .inductInfo v =>
    let oCtors := match o with | .inductInfo w => w.ctors | _ => []
    tagged "InductiveVal.numParams" (natMuts v.numParams) (fun x => .inductInfo { v with numParams := x }) ++
    tagged "InductiveVal.numIndices" (natMuts v.numIndices) (fun x => .inductInfo { v with numIndices := x }) ++
    tagged "InductiveVal.all" (listMuts v.all o.name oAll) (fun l => .inductInfo { v with all := l }) ++
    tagged "InductiveVal.ctors" (listMuts v.ctors oCtor oCtors) (fun l => .inductInfo { v with ctors := l }) ++
    tagged "InductiveVal.numNested" (natMuts v.numNested) (fun x => .inductInfo { v with numNested := x }) ++
    [("InductiveVal.isRec.flip", .inductInfo { v with isRec := !v.isRec }),
     ("InductiveVal.isUnsafe.flip", .inductInfo { v with isUnsafe := !v.isUnsafe }),
     ("InductiveVal.isReflexive.flip", .inductInfo { v with isReflexive := !v.isReflexive })]
  | .ctorInfo v =>
    tagged "ConstructorVal.induct" (changed v.induct [("other", oInd)]) (fun n => .ctorInfo { v with induct := n }) ++
    tagged "ConstructorVal.cidx" (natMuts v.cidx) (fun x => .ctorInfo { v with cidx := x }) ++
    tagged "ConstructorVal.numParams" (natMuts v.numParams) (fun x => .ctorInfo { v with numParams := x }) ++
    tagged "ConstructorVal.numFields" (natMuts v.numFields) (fun x => .ctorInfo { v with numFields := x }) ++
    [("ConstructorVal.isUnsafe.flip", .ctorInfo { v with isUnsafe := !v.isUnsafe })]
  | .recInfo v =>
    let oRules := match o with | .recInfo w => w.rules | _ => []
    let setRule (r : RecursorRule) := .recInfo { v with rules := r :: v.rules.drop 1 }
    tagged "RecursorVal.all" (listMuts v.all o.name oAll) (fun l => .recInfo { v with all := l }) ++
    tagged "RecursorVal.numParams" (natMuts v.numParams) (fun x => .recInfo { v with numParams := x }) ++
    tagged "RecursorVal.numIndices" (natMuts v.numIndices) (fun x => .recInfo { v with numIndices := x }) ++
    tagged "RecursorVal.numMotives" (natMuts v.numMotives) (fun x => .recInfo { v with numMotives := x }) ++
    tagged "RecursorVal.numMinors" (natMuts v.numMinors) (fun x => .recInfo { v with numMinors := x }) ++
    (if v.rules.isEmpty then [] else
      [("RecursorVal.rules.dropHead", .recInfo { v with rules := v.rules.drop 1 }),
       ("RecursorVal.rules.dupHead", .recInfo { v with rules := v.rules.take 1 ++ v.rules })] ++
      (if v.rules.length > 1 then [("RecursorVal.rules.rev", .recInfo { v with rules := v.rules.reverse })] else [])) ++
    [("RecursorVal.rules.empty", .recInfo { v with rules := [] })].filter (fun _ => !v.rules.isEmpty) ++
    [("RecursorVal.k.flip", .recInfo { v with k := !v.k }),
     ("RecursorVal.isUnsafe.flip", .recInfo { v with isUnsafe := !v.isUnsafe })] ++
    match v.rules.head? with
    | none => []
    | some r =>
      tagged "RecursorRule.ctor" (changed r.ctor [("other", oCtor)]) (fun n => setRule { r with ctor := n }) ++
      tagged "RecursorRule.nfields" (natMuts r.nfields) (fun x => setRule { r with nfields := x }) ++
      tagged "RecursorRule.rhs" (exprMuts r.rhs (oRules.head?.map (·.rhs) |>.getD (.sort .zero)))
        (fun e => setRule { r with rhs := e })

/-- Map-level mutations of the declaration named `n`: rename, copies under fresh names (three, since R's order over
names is a hash order), for an inductive also copies without constructors, erase, re-kind. -/
def declMuts (E : Env) (n : Name) (c : ConstantInfo) : List (String × Env × List Name) :=
  let cv := c.toConstantVal
  let copy (suffix : String) (c' : ConstantInfo) : Env × List Name :=
    let n' := Name.str n suffix
    (E.insert n' (setCV c' { c'.toConstantVal with name := n' }), [n'])
  let renamed := let n' := Name.str n "mutren"; ((E.erase n).insert n' (setCV c { cv with name := n' }), [n, n'])
  [("ConstantVal.name.rename", renamed), ("decl.erase", (E.erase n, [n])),
   ("decl.toAxiom", (E.insert n (.axiomInfo { cv with isUnsafe := c.isUnsafe }), [n]))] ++
  ((List.range 3).map fun i => (s!"decl.copy{i + 1}", copy s!"mutcopy{i + 1}" c)) ++
  match c with
  | .inductInfo v => (List.range 3).map fun i =>
      (s!"decl.copyNoCtors{i + 1}", copy s!"mutbare{i + 1}" (.inductInfo { v with ctors := [] }))
  | _ => []

/-! ## Targets -/

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "defn" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Shape classes of inductives (each gets `per` targets, the first by name). -/
def inductClasses : List (String × (InductiveVal → Bool)) :=
  -- A hygienic name (macro scopes): Lean's `Name.append` moves the scopes, the kernel's `mk_rec_name` does not
  -- (so `n ++ `rec` is the wrong name for it). First, because a class skips names an
  -- earlier class took, and every hygienic inductive of the Mathlib sub-export is a structure (`struct` would
  -- take both seeds and `hygienic` would read []).
  [("hygienic", (·.name.hasMacroScopes)),
   ("nested", (·.numNested > 0)), ("mutual", (·.all.length > 1)), ("indexed", (·.numIndices > 0)),
   ("reflexive", (·.isReflexive)), ("rec", fun v => v.isRec && !v.isReflexive),
   ("struct", fun v => v.ctors.length == 1 && v.numIndices == 0 && !v.isRec), ("empty", (·.ctors.isEmpty)),
   ("enum", fun v => v.ctors.length > 1 && !v.isRec && v.numIndices == 0)]

/-! ## Scoring -/

/-- P itself (`Policy/Defs.lean`'s `policyL`, the function `InPolicy` reads). -/
def pHolds (E : Env) : Bool := policyL E

/-- MR: Replay's own code over the model kernel, then `checkExport`'s quotient post-check. -/
def runModel (E H : Env) (table : Std.HashMap DeclKey (Array ConstantInfo)) (used : Std.HashMap Name NameSet)
    (dirty : List Name) : IO (Except String ModelEnv) := do
  let m := quotTargets.foldl (init := E) (·.erase ·)
  let dirty := dirty.foldl (·.insert ·) ({} : Std.HashSet Name)
  match Vendored.replay m { eMap := E, hMap := H, table, used, dirty } with
  | .error e => return .error (toString e)
  | .ok fin =>
    for q in `Quot :: quotTargets do
      if let some info := E[q]? then
        if fin.find? q != some info then return .error s!"quotient post-check on {q}"
    return .ok fin

def indFixedEq (a b : InductiveVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type == b.type && a.numParams == b.numParams &&
    a.all == b.all && a.ctors == b.ctors && a.isUnsafe == b.isUnsafe

/-- Item 1 on MR's final environment: certain violations (name, why) and the count of unknown-only differences. -/
def item1 (E : Env) (fin : ModelEnv) : Array (Name × String) × Nat := Id.run do
  let mut certain := #[]
  let mut unknown := 0
  for (n, c) in E.toList do
    if c.isUnsafe || c.isPartial then continue
    match fin.find? n with
    | none => certain := certain.push (n, "absent")
    | some c' =>
      if c == c' then continue
      if !fin.unknown.contains n then certain := certain.push (n, s!"record ({kindOf c})")
      else match c, c' with
        | .inductInfo a, .inductInfo b =>
          if indFixedEq a b then unknown := unknown + 1 else certain := certain.push (n, "record (induct, fixed field)")
        | _, _ => unknown := unknown + 1
  return (certain, unknown)

def tableOf (H : Env) (fin : ModelEnv) : Std.HashMap DeclKey (Array ConstantInfo) :=
  fin.sent.foldl (init := {}) fun t (key, names) => t.insert key (names.filterMap (H[·]?))

/-- The closure in `big` of `seeds`, with every recursor of every inductive in it (`I.rec`, `I.rec_1`, ...: the
kernel's names, inductive.cpp `mk_rec_name`), closed again; `none` if the fuel runs out (not observed). -/
def subClosure (big : Env) (seeds : List Name) : Option (Std.HashSet Name) := do
  let close (s : List Name) := closureFuel big (big.size + s.length + 1)
    (s.foldl (·.insert ·) ({} : Std.HashSet Name)) s.toArray
  let c ← close seeds
  let recs := c.toList.flatMap fun (n : Name) => match (big[n]? : Option ConstantInfo) with
    | some (.inductInfo v) => Name.str n "rec" :: (List.range v.numNested).map fun i => Name.str n s!"rec_{i + 1}"
    | _ => []
  close (c.toList ++ recs.filter big.contains)

/-- An honest sub-export of the honest export `big`: the closure of `B_K` and of the first `per` inductives (by name,
outside `B_K`) of the mutual, nested and hygienic classes. Every declaration of a closed subset of an export R accepts is one R
accepts, so H stays honest; it is built in memory and never written out or sent to any checker. -/
def subExport (big : Env) (k : Std.HashSet Name) (per : Nat) : Option (Env × List Name) := do
  let sorted := big.toArray.qsort (fun a b => Name.lt a.1 b.1)
  let pick (p : InductiveVal → Bool) := (sorted.filterMap fun ((n, c) : Name × ConstantInfo) => match c with
    | .inductInfo v => if !v.isUnsafe && !k.contains n && p v then some n else none
    | _ => none).toList.take per
  let picks := pick (·.all.length > 1) ++ pick (·.numNested > 0) ++ pick (·.name.hasMacroScopes)
  let s ← subClosure big (k.toList ++ picks)
  return (s.fold (init := {}) fun m n => match big[n]? with | some c => m.insert n c | none => m, picks)

/-! ## Derived families

A generator that changes one field at a time cannot build a shape that needs three coordinated edits: a dodge of
the precondition of the Replay action one of P's readings rests on, and a change of what that action would vouch
for. These families come from P's readings (Policy/Defs.lean). Each reading rests on one of four actions: Replay
compared a constructor or recursor, sent a declaration as given, built an inductive from a sent block, or
checkExport post-checked a quotient. A record dodges an action by being skipped (unsafe, partial: Replay.lean:182), by
being erased as a member of a sent block's `all` (:106-108), or by not being there under its name (renamed, erased).
`joint` pairs every dodge on every record of a block with every change the block's readings vouch for. `pairs` and
`triples` take every single-field edit of the block's inductive, recursor and first constructor (`fieldMuts`) two and
three at a time. Mutants are change lists applied to H one at a time (an `Env` per mutant held at once would copy H's
bucket array per mutant). -/

/-- A mutant as changes to H: `some c` inserts, `none` erases. -/
abbrev Change := List (Name × Option ConstantInfo)

def applyChange (H : Env) (ch : Change) : Env :=
  ch.foldl (init := H) fun m (n, c?) => match c? with | some c => m.insert n c | none => m.erase n

def setUnsafe? : ConstantInfo → Option ConstantInfo
  | .axiomInfo v => some (.axiomInfo { v with isUnsafe := true })
  | .defnInfo v => some (.defnInfo { v with safety := .unsafe })
  | .opaqueInfo v => some (.opaqueInfo { v with isUnsafe := true })
  | .inductInfo v => some (.inductInfo { v with isUnsafe := true })
  | .ctorInfo v => some (.ctorInfo { v with isUnsafe := true })
  | .recInfo v => some (.recInfo { v with isUnsafe := true })
  | _ => none

/-- The dodges of record `n` (as `get` reads it, after the vouched change); `y` is an inductive of another block. -/
def dodges (get : Name → Option ConstantInfo) (n y : Name) : List (String × Change) :=
  match get n with
  | none => []
  | some c =>
    let renamed := Name.str n "mutren"
    (match setUnsafe? c with | some c' => [("unsafe", [(n, some c')])] | none => []) ++
    (match c with
     | .defnInfo v => [("partial", [(n, some (.defnInfo { v with safety := .partial }))])]
     | .recInfo v =>
       [("allEmpty", [(n, some (.recInfo { v with all := [] }))]),
        ("unsafeAllEmpty", [(n, some (.recInfo { v with all := [], isUnsafe := true }))])]
     | _ => []) ++
    (match get y with
     | some (.inductInfo w) => if y != n then [("inOtherAll", [(y, some (.inductInfo { w with all := w.all ++ [n] }))])] else []
     | _ => []) ++
    [("rename", [(n, none), (renamed, some (setCV c { c.toConstantVal with name := renamed }))]),
     ("erase", [(n, none)])]

/-- The changes the readings of block `n` vouch for (clause 3's four computed fields, read off `n.rec`; each with and
without the matching change to the recursor), and no change. -/
def vouchedEdits (H : Env) (n : Name) : List (String × Change) :=
  match H[n]? with
  | some (.inductInfo I) =>
    let r := Name.str n "rec"
    let withRec (f : RecursorVal → RecursorVal) : Change := match H[r]? with
      | some (.recInfo R) => [(r, some (.recInfo (f R)))]
      | _ => []
    let ind (I' : InductiveVal) : Name × Option ConstantInfo := (n, some (.inductInfo I'))
    [("none", []),
     ("numIndices", [ind { I with numIndices := I.numIndices + 1 }]),
     ("numIndices+rec", ind { I with numIndices := I.numIndices + 1 } :: withRec fun R => { R with numIndices := R.numIndices + 1 }),
     ("numNested", [ind { I with numNested := I.numNested + 1 }]),
     ("numNested+rec", ind { I with numNested := I.numNested + 1 } :: withRec fun R => { R with numMotives := R.numMotives + 1 }),
     ("isRec", [ind { I with isRec := !I.isRec }]),
     ("isReflexive", [ind { I with isReflexive := !I.isReflexive }])]
  | _ => []

/-- The records of block `n` the families touch: the inductive, `n.rec`, `n.rec_1` and the first constructor. -/
def blockRoles (H : Env) (n : Name) : List (String × Name) :=
  let ctor := match H[n]? with | some (.inductInfo v) => v.ctors.take 1 | _ => []
  [("self", n), ("rec", Name.str n "rec"), ("rec_1", Name.str n "rec_1")].filter (H.contains ·.2) ++
    ctor.map fun c => ("ctor", c)

def jointMuts (H : Env) (n y : Name) : List (String × Change) :=
  (vouchedEdits H n).flatMap fun (eTag, e) =>
    let get (m : Name) : Option ConstantInfo := match e.find? (·.1 == m) with
      | some (_, c?) => c?
      | none => H[m]?
    (blockRoles H n).flatMap fun (role, x) =>
      (dodges get x y).map fun (dTag, d) => (s!"joint.{dTag}@{role}+{eTag}", e ++ d)

/-- `fieldMuts` of each role of block `n`, with `o` the same role's record in block `y` when it has one. -/
def roleMuts (H : Env) (n y : Name) (oInd oCtor : Name) : List (String × List (String × ConstantInfo) × Name) :=
  let yRoles := blockRoles H y
  (blockRoles H n).filterMap fun (role, x) => do
    let c ← H[x]?
    let o := ((yRoles.find? (·.1 == role)).bind fun (_, z) => H[z]?).getD c
    pure (role, fieldMuts c o oInd oCtor, x)

def pairMuts (H : Env) (n y oInd oCtor : Name) : List (String × Change) :=
  let rs := roleMuts H n y oInd oCtor
  let idx := List.range rs.length
  idx.flatMap fun i => idx.flatMap fun j =>
    if i < j then
      let (ra, ma, xa) := rs[i]!
      let (rb, mb, xb) := rs[j]!
      ma.flatMap fun (ta, ca) => mb.map fun (tb, cb) => (s!"pair.{ra}:{ta}+{rb}:{tb}", [(xa, some ca), (xb, some cb)])
    else []

def tripleMuts (H : Env) (n y oInd oCtor : Name) : List (String × Change) :=
  match roleMuts H n y oInd oCtor with
  | [(ra, ma, xa), (rb, mb, xb), (rc, mc, xc)] | [(ra, ma, xa), (rb, mb, xb), _, (rc, mc, xc)] =>
    ma.flatMap fun (ta, ca) => mb.flatMap fun (tb, cb) => mc.map fun (tc, cc) =>
      (s!"triple.{ra}:{ta}+{rb}:{tb}+{rc}:{tc}", [(xa, some ca), (xb, some cb), (xc, some cc)])
  | _ => []

end Soulgem.Policy.Mutants

open Soulgem.Policy Soulgem.Policy.Mutants Lean

/-- Print a line and flush (stdout to a file is buffered, and a job killed at its time limit loses the buffer). -/
def out (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def parseFlags : List String → Std.HashMap String String → Except String (Std.HashMap String String)
  | [], m => .ok m
  | "--shard" :: i :: k :: rest, m => parseFlags rest ((m.insert "shard" i).insert "shards" k)
  | f :: v :: rest, m =>
    if ["--per", "--sub", "--family", "--blocks"].contains f then parseFlags rest (m.insert (f.drop 2).toString v)
    else .error s!"unexpected argument {f}"
  | [f], _ => .error s!"flag {f} has no value"

def main (args : List String) : IO UInt32 := do
  out s!"MUTANTS start (P is Policy/Defs.lean as built)"
  let usage := "usage: mutants B.ndjson OUT.tsv [--per N] [--shard I M] [--sub BIG.ndjson] [--family F,F... with F in single, joint, pairs, triples] [--blocks K]"
  let (hPath, outPath, flags) ← match args with
    | h :: o :: rest => match parseFlags rest {} with
      | .ok fl => pure (h, o, fl)
      | .error e => IO.eprintln s!"{e}; {usage}"; return 2
    | _ => IO.eprintln usage; return 2
  let per := (flags.getD "per" "2").toNat!
  let shard := (flags.getD "shard" "0").toNat!
  let shards := (flags.getD "shards" "1").toNat!
  let sub := flags.get? "sub"
  let family := flags.getD "family" "single"
  let nBlocks := (flags.getD "blocks" "1000000").toNat!
  -- `--family single,joint,pairs,triples` runs several families
  -- over one parse.
  let fams := family.splitOn ","
  unless fams.all (["single", "joint", "pairs", "triples"].contains ·) do
    IO.eprintln s!"unknown family {family}; {usage}"; return 2
  out s!"MUTANTS family {family}, per {per}, shard {shard}/{shards}, blocks {nBlocks}"
  let parse (p : String) : IO Env := do
    return (← IO.FS.withFile p .read fun h => LeanExport.parseStream (.ofHandle h)).constMap
  -- B is the baseline export; H, the honest export mutated, is B itself or (`--sub`) a closed sub-export of BIG.
  let B ← parse hPath
  let some k := bk B | out "MUTANTS B_K does not close"; return 1
  let H ← match sub with
    | none => pure B
    | some big =>
      let some (H, picks) := subExport (← parse big) k per | out "MUTANTS sub-export does not close"; return 1
      out s!"MUTANTS sub-export of {big}: {H.size} declarations, seeds {picks}"
      pure H
  out s!"MUTANTS H {H.size} declarations, |B_K| {k.size}, P(H) {pHolds H}"
  unless pHolds H do out "MUTANTS control: P refuses H"; return 1
  -- Controls: MR on H reproduces the property (0 violations), first with no table (every block built from E), then with
  -- the table H's run gives (every block known).
  let t0 ← IO.monoMsNow
  -- One memo for P's trace and MR: `usedConsts` (Policy/Struct.lean) of every record of H.
  let used := H.fold (init := ({} : Std.HashMap Name NameSet)) fun m n c => m.insert n (usedConsts c)
  out s!"MUTANTS used-constant cache {used.size} sets, {(← IO.monoMsNow) - t0} ms"
  let .ok fin0 ← runModel H H {} used [] | out "MUTANTS control: MR fails on H"; return 1
  let (c0, u0) := item1 H fin0
  let table := tableOf H fin0
  let t1 ← IO.monoMsNow
  let .ok fin1 ← runModel H H table used [] | out "MUTANTS control: MR with table fails on H"; return 1
  out s!"MUTANTS one MR run {(← IO.monoMsNow) - t1} ms"
  let (c1, u1) := item1 H fin1
  let blocks := fin1.sent.size
  let unknownBlocks := fin1.sent.filter (fun (_, ns) => ns.any fin1.unknown.contains) |>.size
  out s!"MUTANTS control MR(H) no table: certain {c0.size} {c0.toList.take 5} unknown {u0}; with table: certain {c1.size} {c1.toList.take 5} unknown {u1}; inductive blocks {blocks}, unknown with table {unknownBlocks}"
  -- Targets.
  let sorted := H.toArray.qsort (fun a b => Name.lt a.1 b.1)
  let safeOut := sorted.filter fun (n, c) => !c.isUnsafe && !c.isPartial && !k.contains n
  let mut inds : Array Name := #[]
  for (cls, p) in inductClasses do
    let picks := (safeOut.filterMap fun (n, c) => match c with
      | .inductInfo v => if p v && !inds.contains n then some n else none
      | _ => none).toList.take per
    out s!"MUTANTS class {cls}: {picks}"
    inds := inds ++ picks.toArray
  let ctorsOf (n : Name) : List Name := match H[n]? with | some (.inductInfo v) => v.ctors.take 1 | _ => []
  let recsOf (n : Name) : List Name :=
    let r := Name.str n "rec"
    let aux := Name.str n "rec_1"
    (if H.contains r then [r] else []) ++ (if H.contains aux then [aux] else [])
  let others := ["defn", "thm", "opaque", "axiom", "quot"].flatMap fun kd =>
    (sorted.filter fun (n, c) => kindOf c == kd && !c.isUnsafe && !c.isPartial &&
      (kd == "quot" || !k.contains n)).toList.take per |>.map (·.1)
  let all := inds.toList ++ inds.toList.flatMap ctorsOf ++ inds.toList.flatMap recsOf ++ others
  let targets := (all.zip (List.range all.length)).filterMap fun (n, i) => if i % shards == shard then some n else none
  -- The mutants of this run: for `single`, the family over every target of this shard; for the derived families, over
  -- the first `nBlocks` inductive targets, the mutants sharded by index.
  let oCtorFor (n : Name) := ((inds.toList.filter (· != n)).flatMap ctorsOf).head?.getD n
  let otherInd (n : Name) := (inds.toList.find? (· != n)).getD n
  let mut muts : Array (String × Name × Change) := #[]
  if fams.contains "single" then
      out s!"MUTANTS targets {all.length}, this shard {shard}/{shards}: {targets.length}"
      for n in targets do
        let some c := H[n]? | continue
        -- the swap partner comes from every target, not this shard's, so the family does not depend on the sharding
        let same := all.filter fun m => (H[m]?.map kindOf) == some (kindOf c) && m != n
        let o := (same.head?.bind (H[·]?)).getD c
        let oInd := otherInd n
        let cross : List (String × Change) := match c, H[oInd]? with
          | .inductInfo v, some (.inductInfo w) =>
            [("InductiveVal.all.crossSwap",
                [(n, some (.inductInfo { v with all := w.all })), (oInd, some (.inductInfo { w with all := v.all }))]),
             ("InductiveVal.ctors.crossSwap",
                [(n, some (.inductInfo { v with ctors := w.ctors })), (oInd, some (.inductInfo { w with ctors := v.ctors }))])]
          | _, _ => []
        let declCh := (declMuts H n c).map fun (t, E, names) => (t, names.map fun m => (m, E[m]?))
        for (t, ch) in (fieldMuts c o oInd (oCtorFor n)).map (fun (t, c') => (t, [(n, some c')])) ++ declCh ++ cross do
          muts := muts.push (t, n, ch)
  let dfams := fams.filter (· != "single")
  unless dfams.isEmpty do
      let blocks := inds.toList.take nBlocks
      out s!"MUTANTS blocks {blocks}"
      let all : List (String × Name × Change) := dfams.flatMap fun fam => blocks.flatMap fun n =>
        let y := otherInd n
        let ms := match fam with
          | "joint" => jointMuts H n y
          | "pairs" => pairMuts H n y y (oCtorFor n)
          | _ => tripleMuts H n y y (oCtorFor n)
        ms.map fun (t, ch) => (t, n, ch)
      out s!"MUTANTS {",".intercalate dfams} mutants {all.length}, this shard {shard}/{shards}"
      muts := muts ++ ((all.zip (List.range all.length)).filterMap fun (m, i) =>
        if i % shards == shard then some m else none).toArray
  out s!"MUTANTS this shard: {muts.size} mutants"
  -- Mutate, decide, score. P is decided through the memo (`replayTraceCached`); every 50th mutant is also decided by
  -- `policyL` with no memo, and the two must agree (memo control).
  let mut lines : Array String := #["tag\ttarget\tP\tMR\tcertain\tunknown"]
  let mut perField : Std.HashMap String Nat := {}
  let mut total := 0
  let mut admitted := 0
  let mut missed : Array String := #[]
  let mut memoChecked := 0
  let mut memoDiffer : Array String := #[]
  -- per family (the tag's first component): mutants, admitted, missed
  let mut perFam : Std.HashMap String (Nat × Nat × Nat) := {}
  -- admitted by P, refused by MR: Replay's own comparison fails against the kernel's records of H, so R refuses too
  -- and the claim says nothing (P's model takes a compared record from E and cannot refuse there)
  let mut mrRefuses : Std.HashMap String Nat := {}
  for (tag, n, ch) in muts do
    let E := applyChange H ch
    let dirty := ch.map (·.1)
    let dirtySet := dirty.foldl (·.insert ·) ({} : Std.HashSet Name)
    total := total + 1
    let field := ".".intercalate ((tag.splitOn ".").take 2)
    let fam := match (tag.splitOn ".").head! with
      | "joint" => "joint" | "pair" => "pairs" | "triple" => "triples" | _ => "single"
    perFam := perFam.insert fam (match perFam.getD fam (0, 0, 0) with | (t, a, m) => (t + 1, a, m))
    perField := perField.insert field (perField.getD field 0 + 1)
    let pFast := match replayTraceCached E used dirtySet with
      | .ok T => policyLOnTrace E T
      | .error _ => false
    if total % 50 == 1 then
      memoChecked := memoChecked + 1
      if pFast != pHolds E then memoDiffer := memoDiffer.push s!"{tag} {n}"
    if !pFast then
      lines := lines.push s!"{tag}\t{n}\trefuse\t-\t-\t-"
      continue
    admitted := admitted + 1
    perFam := perFam.insert fam (match perFam.getD fam (0, 0, 0) with | (t, a, m) => (t, a + 1, m))
    match ← runModel E H table used dirty with
    | .error e =>
      lines := lines.push s!"{tag}\t{n}\tadmit\tfail: {(e.replace "\n" " ").take 100}\t-\t-"
      mrRefuses := mrRefuses.insert fam (mrRefuses.getD fam 0 + 1)
    | .ok fin =>
      let (cs, us) := item1 E fin
      lines := lines.push s!"{tag}\t{n}\tadmit\tok\t{cs.size} {cs.toList.take 3}\t{us}"
      if cs.size > 0 then
        missed := missed.push s!"{tag} {n} {cs.toList.take 3}"
        perFam := perFam.insert fam (match perFam.getD fam (0, 0, 0) with | (t, a, m) => (t, a, m + 1))
  out s!"MUTANTS memo control: {memoChecked} mutants decided both ways, {memoDiffer.size} differ {memoDiffer.toList.take 5}"
  IO.FS.writeFile outPath ("\n".intercalate lines.toList ++ "\n")
  let listed := mutFields.flatMap fun (s, fs) => fs.map fun f => s!"{s.componentsRev.head!}.{f}"
  let uncovered := listed.filter (perField.getD · 0 == 0)
  if fams.contains "single" then
    out s!"MUTANTS fields listed {listed.length}, reached {listed.length - uncovered.length}, uncovered {uncovered}"
  for (f, (t, a, m)) in perFam.toList.mergeSort (fun x y => x.1 <= y.1) do
    out s!"MUTANTS family {f}: total {t}, P admits {a}, MR refuses {mrRefuses.getD f 0}, missed {m}"
  out s!"MUTANTS total {total}, P admits {admitted}, MR refuses {mrRefuses.fold (fun a _ v => a + v) 0}, missed {missed.size}"
  for m in missed.toList.take 40 do out s!"MUTANTS MISSED {m}"
  return 0
