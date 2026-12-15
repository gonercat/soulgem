import Policy.Defs

/-!
# `pingen`: sizes of `B_K`'s entries, and the Lean source of a pinned set

`pingen B.ndjson --sizes` parses `B` with R's parser, computes `B_K` (`bk`) and prints each member's expression sizes
(tree nodes, and distinct subterms) with totals over `B_K` and over `roots`. `pingen B.ndjson --emit FILE` writes
`B_K`'s entries as a Lean module of `ConstantInfo` literals (Policy/Pin436.lean), in `B_K`'s sorted order. No verdict
reads its output unchecked: every P evaluation (`evalOn`, Policy/Run.lean) computes `B_K` of the export it reads and
checks that it is exactly the literal's names, with clause 0 (every emitted entry `ciEq` the
  export's).
-/

namespace Soulgem.Policy.PinGen

open Lean

/-! ## Sizes -/

structure Sz where
  memo : Std.HashMap Expr Nat := {}
  dag : Std.HashSet Expr := {}

/-- Tree size of `e` (nodes counted with repetition), memoized on `Expr`'s structural equality. -/
partial def treeSz (e : Expr) : StateM Sz Nat := do
  if let some n := (← get).memo[e]? then return n
  modify fun s => { s with dag := s.dag.insert e }
  let n ← match e with
    | .app f a => return 1 + (← treeSz f) + (← treeSz a)
    | .lam _ t b _ | .forallE _ t b _ => return 1 + (← treeSz t) + (← treeSz b)
    | .letE _ t v b _ => return 1 + (← treeSz t) + (← treeSz v) + (← treeSz b)
    | .mdata _ b | .proj _ _ b => return 1 + (← treeSz b)
    | _ => return 1
  modify fun s => { s with memo := s.memo.insert e n }
  return n

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "defn" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def exprsOf : ConstantInfo → List Expr
  | .defnInfo v => [v.type, v.value]
  | .thmInfo v => [v.type, v.value]
  | .opaqueInfo v => [v.type, v.value]
  | .recInfo v => v.type :: v.rules.map (·.rhs)
  | c => [c.type]

/-! ## Lean source of a literal -/

def quoteOk (s : String) : Bool := !s.isEmpty && !s.contains '»' && !s.contains '«' && s.all (fun c => c != '\n')

partial def nameSrc (n : Name) : String :=
  let rec simple : Name → Option (List String)
    | .anonymous => some []
    | .str p s => if quoteOk s then (simple p).map (· ++ [s]) else none
    | .num .. => none
  match n, simple n with
  | .anonymous, _ => "Name.anonymous"
  | _, some cs => "`" ++ ".".intercalate (cs.map fun c => "«" ++ c ++ "»")
  | .str p s, none => s!"(Name.str {nameSrc p} {s.quote})"
  | .num p i, none => s!"(Name.num {nameSrc p} {i})"

partial def levelSrc : Level → Except String String
  | .zero => pure "Level.zero"
  | .succ l => return s!"(Level.succ {← levelSrc l})"
  | .max a b => return s!"(Level.max {← levelSrc a} {← levelSrc b})"
  | .imax a b => return s!"(Level.imax {← levelSrc a} {← levelSrc b})"
  | .param n => pure s!"(Level.param {nameSrc n})"
  | .mvar _ => throw "level metavariable"

def listSrc (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def biSrc : BinderInfo → String
  | .default => "BinderInfo.default" | .implicit => "BinderInfo.implicit"
  | .strictImplicit => "BinderInfo.strictImplicit" | .instImplicit => "BinderInfo.instImplicit"

partial def exprSrc : Expr → Except String String
  | .bvar i => pure s!"(Expr.bvar {i})"
  | .sort l => return s!"(Expr.sort {← levelSrc l})"
  | .const n ls => return s!"(Expr.const {nameSrc n} {listSrc (← ls.mapM levelSrc)})"
  | .app f a => return s!"(Expr.app {← exprSrc f} {← exprSrc a})"
  | .lam n t b bi => return s!"(Expr.lam {nameSrc n} {← exprSrc t} {← exprSrc b} {biSrc bi})"
  | .forallE n t b bi => return s!"(Expr.forallE {nameSrc n} {← exprSrc t} {← exprSrc b} {biSrc bi})"
  | .letE n t v b nd => return s!"(Expr.letE {nameSrc n} {← exprSrc t} {← exprSrc v} {← exprSrc b} {nd})"
  | .lit (.natVal k) => pure s!"(Expr.lit (Literal.natVal {k}))"
  | .lit (.strVal s) => pure s!"(Expr.lit (Literal.strVal {s.quote}))"
  | .mdata m e => if m.isEmpty then return s!"(Expr.mdata {"{}"} {← exprSrc e})" else throw "non-empty mdata"
  | .proj s i e => return s!"(Expr.proj {nameSrc s} {i} {← exprSrc e})"
  | .fvar _ => throw "free variable"
  | .mvar _ => throw "metavariable"

def hintsSrc : ReducibilityHints → String
  | .opaque => "ReducibilityHints.opaque" | .abbrev => "ReducibilityHints.abbrev"
  | .regular h => s!"(ReducibilityHints.regular {h})"

def safetySrc : DefinitionSafety → String
  | .unsafe => "DefinitionSafety.unsafe" | .safe => "DefinitionSafety.safe" | .partial => "DefinitionSafety.partial"

def quotKindSrc : QuotKind → String
  | .type => "QuotKind.type" | .ctor => "QuotKind.ctor" | .lift => "QuotKind.lift" | .ind => "QuotKind.ind"

def namesSrc (ns : List Name) : String := listSrc (ns.map nameSrc)

def cvalSrc (c : ConstantVal) : Except String String :=
  return s!"name := {nameSrc c.name}, levelParams := {namesSrc c.levelParams}, type := {← exprSrc c.type}"

def ciSrc : ConstantInfo → Except String String
  | .axiomInfo v => return s!"ConstantInfo.axiomInfo \{ {← cvalSrc v.toConstantVal}, isUnsafe := {v.isUnsafe} }"
  | .defnInfo v => return s!"ConstantInfo.defnInfo \{ {← cvalSrc v.toConstantVal}, value := {← exprSrc v.value}, \
      hints := {hintsSrc v.hints}, safety := {safetySrc v.safety}, all := {namesSrc v.all} }"
  | .thmInfo v => return s!"ConstantInfo.thmInfo \{ {← cvalSrc v.toConstantVal}, value := {← exprSrc v.value}, \
      all := {namesSrc v.all} }"
  | .opaqueInfo v => return s!"ConstantInfo.opaqueInfo \{ {← cvalSrc v.toConstantVal}, value := {← exprSrc v.value}, \
      isUnsafe := {v.isUnsafe}, all := {namesSrc v.all} }"
  | .quotInfo v => return s!"ConstantInfo.quotInfo \{ {← cvalSrc v.toConstantVal}, kind := {quotKindSrc v.kind} }"
  | .inductInfo v => return s!"ConstantInfo.inductInfo \{ {← cvalSrc v.toConstantVal}, numParams := {v.numParams}, \
      numIndices := {v.numIndices}, all := {namesSrc v.all}, ctors := {namesSrc v.ctors}, numNested := {v.numNested}, \
      isRec := {v.isRec}, isUnsafe := {v.isUnsafe}, isReflexive := {v.isReflexive} }"
  | .ctorInfo v => return s!"ConstantInfo.ctorInfo \{ {← cvalSrc v.toConstantVal}, induct := {nameSrc v.induct}, \
      cidx := {v.cidx}, numParams := {v.numParams}, numFields := {v.numFields}, isUnsafe := {v.isUnsafe} }"
  | .recInfo v => do
      let rules ← v.rules.mapM fun r => return s!"\{ ctor := {nameSrc r.ctor}, nfields := {r.nfields}, rhs := {← exprSrc r.rhs} }"
      return s!"ConstantInfo.recInfo \{ {← cvalSrc v.toConstantVal}, all := {namesSrc v.all}, \
        numParams := {v.numParams}, numIndices := {v.numIndices}, numMotives := {v.numMotives}, \
        numMinors := {v.numMinors}, rules := {listSrc rules}, k := {v.k}, isUnsafe := {v.isUnsafe} }"

end Soulgem.Policy.PinGen

open Lean Soulgem.Policy Soulgem.Policy.PinGen

def main (args : List String) : IO UInt32 := do
  let bPath :: mode := args | IO.eprintln "usage: pingen B.ndjson --sizes | --emit FILE"; return 2
  let t0 ← IO.monoMsNow
  let B ← IO.FS.withFile bPath .read fun h => LeanExport.parseStream (.ofHandle h)
  let Bm := B.constMap
  IO.println s!"parse: {(← IO.monoMsNow) - t0} ms, {Bm.size} constants"
  let some k := bk Bm | IO.println "B_K: closure did not converge"; return 1
  let kSorted := k.toArray.qsort (·.toString < ·.toString)
  IO.println s!"B_K: {k.size} names"
  match mode with
  | ["--sizes"] =>
    let rows := kSorted.filterMap fun n => (Bm[n]?).map (n, ·)
    let mut st : Sz := {}
    let mut out : Array (Nat × Name × String) := #[]
    let mut rootTree := 0
    let mut total := 0
    for (n, c) in rows do
      let (t, st') := (do let ts ← (exprsOf c).mapM treeSz; return ts.foldl (· + ·) 0).run st
      st := st'
      out := out.push (t, n, kindOf c)
      total := total + t
      if roots.contains n then rootTree := rootTree + t
    let rootDag := (rows.filter (roots.contains ·.1)).foldl (init := ({} : Std.HashSet Expr)) fun s (_, c) =>
      (exprsOf c).foldl (fun s e => ((treeSz e).run {}).2.dag.fold (·.insert ·) s) s
    IO.println s!"SIZES bk: {rows.size} entries, tree nodes {total}, distinct subterms {st.dag.size}"
    IO.println s!"SIZES roots: {(rows.filter (roots.contains ·.1)).size} entries, tree nodes {rootTree}, distinct subterms {rootDag.size}"
    for (t, n, kd) in (out.qsort (·.1 > ·.1)).toList.take 25 do IO.println s!"  {t} {kd} {n}"
    return 0
  | ["--emit", file] =>
    let mut src := "/- Generated by `pingen B.ndjson --emit FILE` (Policy/PinGen.lean) from the pinned 4.36 Init export B:\n\
      `B`'s entry for every member of `B_K`, in `B_K`'s sorted order. Do not edit: regenerate and compare bytes. Every\n\
      P evaluation (Policy/Run.lean `evalOn`) checks `B_K` of the export it reads against these names and clause 0. -/\n\
      import Lean.Declaration\n\nnamespace Soulgem.Policy.Pin\nopen Lean\n"
    let mut i := 0
    for n in kSorted do
      let some c := Bm[n]? | IO.println s!"missing in B: {n}"; return 1
      match ciSrc c with
      | .ok s => src := src ++ s!"\ndef pin{i} : ConstantInfo := {s}\n"
      | .error e => IO.println s!"cannot print {n}: {e}"; return 1
      i := i + 1
    let pins := (List.range i).map (s!"pin{·}")
    src := src ++ s!"\n/-- The {i} pinned entries. -/\ndef pinned : List ConstantInfo := {listSrc pins}\n\nend Soulgem.Policy.Pin\n"
    IO.FS.writeFile file src
    IO.println s!"EMIT: {i} entries, {src.length} characters -> {file}"
    return 0
  | _ => IO.eprintln s!"usage: pingen B.ndjson --sizes | --emit FILE; got {args}"; return 2
