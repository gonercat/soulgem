module

public import Sgcheck.Decode

@[expose] public section

/-! Indices are map keys (LeanExport/Parse.lean); renumbering to binding order keeps every reference's target. -/

namespace Sgcheck.U.Sweep
open Sgcheck.JV

inductive Tbl where
  | name | level | expr
  deriving BEq

def refTbl? (k : String) : Option Tbl :=
  if ["pre", "name", "induct", "ctor", "typeName", "param", "levelParams", "all", "ctors"].contains k then some .name
  else if ["succ", "max", "imax", "sort", "us"].contains k then some .level
  else if ["type", "value", "body", "fn", "arg", "struct", "rhs"].contains k then some .expr
  else none

def plainKeys : List String :=
  ["bvar", "i", "idx", "numParams", "numIndices", "numNested", "numFields", "cidx", "numMotives", "numMinors",
   "nfields", "regular", "isRec", "isUnsafe", "isReflexive", "k", "nondep", "binderInfo", "safety", "hints",
   "natVal", "strVal", "str", "num", "rules", "types", "recs", "axiom", "def", "thm", "opaque", "quot", "inductive",
   "app", "lam", "forallE", "letE", "proj", "const", "kind"]

structure Maps where
  name : Std.HashMap Nat Nat := (∅ : Std.HashMap Nat Nat).insert 0 0
  level : Std.HashMap Nat Nat := (∅ : Std.HashMap Nat Nat).insert 0 0
  expr : Std.HashMap Nat Nat := ∅

def Maps.get (m : Maps) : Tbl → Std.HashMap Nat Nat
  | .name => m.name | .level => m.level | .expr => m.expr

def raw (j : JV) (r : USize) : ByteArray := j.b.extract (cell j.t (r + 1)) (cell j.t (r + 2))

def quoted (j : JV) (r : USize) : ByteArray := (ByteArray.empty.push 34 ++ raw j r).push 34

partial def render (m : Maps) (key : Option String) (j : JV) : Except String ByteArray :=
  match j.tag with
  | 0 => .ok "null".toUTF8
  | 1 => .ok "false".toUTF8
  | 2 => .ok "true".toUTF8
  | 3 =>
    let n := cell j.t (j.p + 1)
    match key.bind refTbl? with
    | some tb => match (m.get tb).get? n with
      | some n' => .ok (toString n').toUTF8
      | none => .error s!"index {n} under {key} not bound before"
    | none => .ok (toString n).toUTF8
  | 5 | 6 => .ok (quoted j j.p)
  | 7 => do
    let es ← getArr? j
    let mut out := ByteArray.empty.push 91
    for h : i in [0:es.size] do
      if i > 0 then out := out.push 44
      out := out ++ (← render m key es[i])
    return out.push 93
  | 8 => do
    let e := pos j.t (j.p + 1)
    let mut q := j.p + 2
    let mut out := ByteArray.empty.push 123
    while q < e do
      let k := strAt j.b j.t q
      unless (refTbl? k).isSome || plainKeys.contains k do throw s!"key {k} not read"
      if q != j.p + 2 then out := out.push 44
      out := (out ++ quoted j q).push 58 ++ (← render m (some k) { j with p := q + 3 })
      q := next j.t (q + 3)
    return out.push 125
  | _ => .error "a number that is not a natural"

def binders : List (String × Tbl) := [("in", .name), ("il", .level), ("ie", .expr)]

def renumberLine (m : Maps) (l : ByteArray) : Except String (Maps × ByteArray × Bool) := do
  let j ← JV.parse l
  if (j.getObjVal? "meta").toOption.isSome then return (m, l, false)
  let some (k, tb, i) := binders.findSome? fun (k, tb) => ((j.getObjValAs? Nat k).toOption.map (k, tb, ·))
    | return (m, ← render m none j, false)
  let tbl := m.get tb
  if tbl.contains i then throw s!"{k} {i} bound twice"
  let i' := tbl.size
  let m' := match tb with
    | .name => { m with name := tbl.insert i i' }
    | .level => { m with level := tbl.insert i i' }
    | .expr => { m with expr := tbl.insert i i' }
  let e := pos j.t (j.p + 1)
  let mut q := j.p + 2
  let mut out := ByteArray.empty.push 123
  while q < e do
    let key := strAt j.b j.t q
    if q != j.p + 2 then out := out.push 44
    let v ← if key == k then pure (toString i').toUTF8 else render m (some key) { j with p := q + 3 }
    out := (out ++ quoted j q).push 58 ++ v
    q := next j.t (q + 3)
  return (m', out.push 125, i != i')

/-- A renumbered copy when some binding is off its position; `none` when none is or a line is refused. -/
def renumbered? (path : System.FilePath) : IO (Option System.FilePath) := do
  let h ← IO.FS.Handle.mk path .read
  let (ho, p) ← IO.FS.createTempFile
  let mut m : Maps := {}
  let mut moved := false
  let mut rest : ByteArray := .empty
  let mut eof := false
  while !eof do
    let chunk ← h.read chunkBytes
    eof := chunk.isEmpty
    let buf := rest ++ chunk
    let mut st := 0
    while st < buf.size do
      let j := (nlFrom buf (USize.ofNat buf.size) (ofNat_size_le buf) (USize.ofNat st)).toNat
      if j ≥ buf.size && !eof then break
      let l := buf.extract st j
      st := j + 1
      match renumberLine m l with
      | .ok (m', l', mv) => m := m'; moved := moved || mv; ho.write (l'.push 10)
      | .error _ => IO.FS.removeFile p; return none
    rest := if st < buf.size then buf.extract st buf.size else .empty
  ho.flush
  unless moved do IO.FS.removeFile p
  return if moved then some p else none

end Sgcheck.U.Sweep
