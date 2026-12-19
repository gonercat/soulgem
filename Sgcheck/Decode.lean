module

public import Soulgem.SpecK.Defs
public import Sgcheck.U.Src
public import Sgcheck.JV
import all Init.Data.ByteArray.Lex
import all Init.Data.Format.Basic
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Iterate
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

@[expose] public section

/-! lean4export 3.1.0 ndjson to the log: one record per line, table indices in order, errors name the line. -/

namespace Sgcheck
open Lean Soulgem.SpecK

structure Dec where
  names : Array Name := #[.anonymous]
  levels : Array Level := #[.zero]
  exprs : Array Expr := #[]
  kids : Array Nat := #[]
  out : Array KDecl := #[]
  eids : Array (Array Nat) := #[]
  cur : Array Nat := #[]
  line : Nat := 0
  header : Bool := false

/-- The node table: `snodes[i].denote exprs = exprs[i]` (`U.SStore`). -/
@[inline] def Dec.snodes (d : Dec) : U.KTab := ⟨d.exprs, d.kids⟩

abbrev DM := StateT Dec (Except String)

namespace Rd

@[inline] def nat (j : JV) (k : String) : DM Nat := match j.getObjValAs? Nat k with
  | .ok n => pure n | .error e => throw s!"{k}: {e}"
@[inline] def bool (j : JV) (k : String) : DM Bool := match j.getObjValAs? Bool k with
  | .ok b => pure b | .error e => throw s!"{k}: {e}"
@[inline] def at! {α} [Inhabited α] (a : Array α) (i : Nat) (what : String) : DM α :=
  if h : i < a.size then pure a[i] else throw s!"{what} {i} not yet defined"
@[inline] def name (j : JV) (k : String) : DM Name := do at! (← get).names (← nat j k) "name"
@[inline] def expr (j : JV) (k : String) : DM Expr := do at! (← get).exprs (← nat j k) "expr"
@[inline] def eid (j : JV) (k : String) : DM (Nat × Expr) := do
  let i ← nat j k
  return (i, ← at! (← get).exprs i "expr")
@[inline] def idxs (j : JV) (k : String) : DM (List Nat) := match j.getObjValAs? (Array Nat) k with
  | .ok a => pure a.toList | .error _ => throw s!"{k}: not an index array"
def names (j : JV) (k : String) : DM (List Name) := do
  let t ← get; (← idxs j k).mapM fun i => at! t.names i "name"
def levelsOf (j : JV) (k : String) : DM (List Level) := do
  let t ← get; (← idxs j k).mapM fun i => at! t.levels i "level"

def binfo : String → DM BinderInfo
  | "default" => pure .default | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit | "instImplicit" => pure .instImplicit
  | s => throw s!"binderInfo {s}"

def binderI (j : JV) : DM (Name × (Nat × Expr) × (Nat × Expr) × BinderInfo) := do
  let n ← name j "name"; let t ← eid j "type"; let b ← eid j "body"
  let i ← binfo ((j.getObjValAs? String "binderInfo").toOption.getD "")
  return (n, t, b, i)

/-- `m` with the expression tables restored after it. -/
def frozen {α : Type} (m : DM α) : DM α := do
  let s0 ← get
  let a ← m
  modify fun t => { t with exprs := s0.exprs, kids := s0.kids }
  return a

def exprOf (j : JV) : DM (Expr × U.SNode) := do
  if let .ok v := j.getObjValAs? Nat "bvar" then return (.bvar v, .bvar v)
  if let .ok v := j.getObjValAs? Nat "sort" then
    let u ← at! (← get).levels v "level"; return (.sort u, .sort u)
  if let .ok s := j.getObjValAs? String "natVal" then
    let some n := s.toNat? | throw s!"natVal {s}"
    return (.lit (.natVal n), .lit (.natVal n))
  if let .ok s := j.getObjValAs? String "strVal" then return (.lit (.strVal s), .lit (.strVal s))
  if let .ok c := j.getObjVal? "const" then
    let (n, us) := ((← name c "name"), (← levelsOf c "us")); return (.const n us, .const n us)
  if let .ok a := j.getObjVal? "app" then
    let (f, ef) ← eid a "fn"; let (g, eg) ← eid a "arg"
    return (.app ef eg, .app f g)
  if let .ok b := j.getObjVal? "lam" then
    let (n, (it, t), (ib, body), i) ← binderI b; return (.lam n t body i, .lam n it ib i)
  if let .ok b := j.getObjVal? "forallE" then
    let (n, (it, t), (ib, body), i) ← binderI b; return (.forallE n t body i, .pi n it ib i)
  if let .ok l := j.getObjVal? "letE" then
    let (n, nd) := ((← name l "name"), (← bool l "nondep"))
    let (it, ty) ← eid l "type"; let (iv, v) ← eid l "value"; let (ib, b) ← eid l "body"
    return (.letE n ty v b nd, .letE n it iv ib nd)
  if let .ok p := j.getObjVal? "proj" then
    let (S, i) := ((← name p "typeName"), (← nat p "idx"))
    let (is, e) ← eid p "struct"
    return (.proj S i e, .proj S i is)
  throw s!"unknown expression record"

@[inline] def exprD (j : JV) (k : String) : DM Expr := do
  let i ← nat j k
  modify fun t => { t with cur := t.cur.push i }
  at! (← get).exprs i "expr"

@[inline] def pairOf? (j : JV) (k : String) : Option (Nat × Nat) :=
  match j.getObjValAs? (Array Nat) k with
  | .ok a => if h : a.size = 2 then some (a[0], a[1]) else none
  | .error _ => none

def levelOf (j : JV) : DM Level := do
  let t ← get
  if let .ok v := j.getObjValAs? Nat "succ" then return .succ (← at! t.levels v "level")
  if let some (a, b) := pairOf? j "max" then
    return .max (← at! t.levels a "level") (← at! t.levels b "level")
  if let some (a, b) := pairOf? j "imax" then
    return .imax (← at! t.levels a "level") (← at! t.levels b "level")
  if let .ok v := j.getObjValAs? Nat "param" then return .param (← at! t.names v "name")
  throw s!"unknown level record"

def nameOf (j : JV) : DM Name := do
  if let .ok s := j.getObjVal? "str" then
    return .str (← name s "pre") ((s.getObjValAs? String "str").toOption.getD "")
  if let .ok s := j.getObjVal? "num" then return .num (← name s "pre") (← nat s "i")
  throw s!"unknown name record"

def cval (d : JV) : DM ConstantVal := do
  return { name := (← name d "name"), levelParams := (← names d "levelParams"), type := (← exprD d "type") }

def arr (d : JV) (k : String) : DM (Array JV) := match d.getObjValAs? (Array JV) k with
  | .ok a => pure a | .error e => throw s!"{k}: {e}"

def piArity : Expr → Nat
  | .forallE _ _ b _ => piArity b + 1
  | _ => 0

def piTail : Expr → Expr
  | .forallE _ _ b _ => piTail b
  | e => e

def inductiveMeta (d : JV) : DM Unit := do
  let tjs ← arr d "types"
  let some t0 := tjs[0]? | throw "inductive record with no type"
  let (lps, np, all0) := ((← names t0 "levelParams"), (← nat t0 "numParams"), (← names t0 "all"))
  let need (ok : Bool) (what : String) : DM Unit :=
    unless ok do throw s!"inductive {all0}: exported {what} differs from the kernel's"
  let mut tys : Array (Name × Expr × List Name) := #[]
  for t in tjs do
    need ((← names t "levelParams") == lps && (← nat t "numParams") == np && (← names t "all") == all0)
      s!"type {← name t "name"} header"
    tys := tys.push ((← name t "name"), (← expr t "type"), (← names t "ctors"))
  let mut arity : Array Nat := #[]
  for c in ← arr d "ctors" do
    let (n, ty) := ((← name c "name"), (← expr c "type"))
    let some (T, _, cs) := tys.find? (·.2.2.contains n) | throw s!"inductive {all0}: constructor {n} of no type"
    need ((← name c "induct") == T && (← nat c "cidx") == cs.findIdx (· == n)
      && (← names c "levelParams") == lps && (← nat c "numParams") == np
      && (← nat c "numFields") + np == piArity ty) s!"constructor {n} header"
    arity := arity.push (piArity ty)
  let rs ← arr d "recs"
  let nMin ← rs.foldlM (fun s r => return s + (← arr r "rules").size) 0
  let k := match tys.toList, arity.toList with
    | [(_, ty, _)], [a] => rs.size == 1 && a == np && (piTail ty matches .sort .zero)
    | _, _ => false
  for r in rs do
    need ((← nat r "numParams") == np && (← nat r "numMotives") == rs.size && (← nat r "numMinors") == nMin
      && (← names r "all") == all0 && (← bool r "k") == k
      && np + rs.size + nMin + (← nat r "numIndices") + 1 == piArity (← expr r "type"))
      s!"recursor {← name r "name"} header"

def inductive_ (d : JV) : DM KDecl := do
  let ctor (c : JV) : DM (Name × Expr) := do return ((← name c "name"), (← expr c "type"))
  let ctors ← (← arr d "ctors").mapM ctor
  let tys ← (← arr d "types").toList.mapM fun t => do
    let b ← cval t
    let cs ← (← names t "ctors").mapM fun c => match ctors.find? (·.1 == c) with
      | some (_, ty) => pure (⟨c, ty⟩ : Constructor)
      | none => throw s!"inductive {b.name}: constructor {c} absent from the record"
    return (b, (← nat t "numParams"), (← bool t "isUnsafe"), (← names t "all"), (⟨b.name, b.type, cs⟩ : InductiveType))
  let (b0, nps, uns, all0, _) :: _ := tys | throw "inductive record with no type"
  unless all0 == tys.map (·.1.name) do throw s!"inductive {b0.name}: all {all0} differs from the record's types"
  unless (tys.flatMap (·.2.2.2.2.ctors)).length == ctors.size do
    throw s!"inductive {b0.name}: a constructor of no type in the record"
  let recs ← (← arr d "recs").toList.mapM fun r => do
    let rule (x : JV) : DM (Name × Nat × Expr) := do
      return ((← name x "ctor"), (← nat x "nfields"), (← expr x "rhs"))
    let rules ← (← arr r "rules").toList.mapM rule
    let b ← cval r
    return (⟨b.name, b.levelParams, b.type, rules⟩ : KRec)
  unless recs.length ≥ tys.length do throw s!"inductive {b0.name}: {recs.length} recursors for {tys.length} types"
  return ⟨.inductDecl b0.levelParams nps (tys.map (·.2.2.2.2)) uns, recs⟩

def hintsOf (d : JV) : DM ReducibilityHints := match d.getObjVal? "hints" with
  | .ok h => match h.getStr? with
    | .ok "abbrev" => pure .abbrev
    | .ok "opaque" => pure .opaque
    | _ => do pure (.regular (UInt32.ofNat (← nat h "regular")))
  | .error e => throw e

def declOf (j : JV) : DM KDecl := do
  if let .ok d := j.getObjVal? "def" then
    let safety ← match d.getObjValAs? String "safety" with
      | .ok "safe" => pure DefinitionSafety.safe | .ok "unsafe" => pure .unsafe
      | .ok "partial" => pure .partial | _ => throw "safety"
    let (cv, value, hints, all) := ((← cval d), (← exprD d "value"), (← hintsOf d), (← names d "all"))
    return ⟨.defnDecl { toConstantVal := cv, value, hints, safety, all }, []⟩
  if let .ok d := j.getObjVal? "thm" then
    return ⟨.thmDecl { toConstantVal := (← cval d), value := (← exprD d "value"), all := (← names d "all") }, []⟩
  if let .ok d := j.getObjVal? "opaque" then
    let (cv, value, isUnsafe, all) := ((← cval d), (← exprD d "value"), (← bool d "isUnsafe"), (← names d "all"))
    return ⟨.opaqueDecl { toConstantVal := cv, value, isUnsafe, all }, []⟩
  if let .ok d := j.getObjVal? "axiom" then
    return ⟨.axiomDecl { toConstantVal := (← cval d), isUnsafe := (← bool d "isUnsafe") }, []⟩
  if let .ok _ := j.getObjVal? "quot" then return ⟨.quotDecl, []⟩
  if let .ok d := j.getObjVal? "inductive" then return ← inductive_ d
  throw s!"unknown record"

/-- Each table record carries its own index, which must be the table's next. -/
def record (j : JV) : DM Unit := do
  let ix (k : String) := (j.getObjValAs? Nat k).toOption
  if let some i := ix "in" then
    let n ← frozen (nameOf j)
    unless i == (← get).names.size do throw s!"name index {i} out of order"
    modify fun t => { t with names := t.names.push n }
  else if let some i := ix "il" then
    let l ← frozen (levelOf j)
    unless i == (← get).levels.size do throw s!"level index {i} out of order"
    modify fun t => { t with levels := t.levels.push l }
  else if let some i := ix "ie" then
    let (e, x) ← exprOf j
    unless i == (← get).exprs.size do throw s!"expr index {i} out of order"
    modify fun t => { t with exprs := t.exprs.push e, kids := t.kids.push (x.pack t.kids.size) }
  else if let .ok m := j.getObjVal? "meta" then
    let fv := (m.getObjVal? "format").toOption.bind (·.getObjValAs? String "version" |>.toOption)
    unless fv == some "3.1.0" do throw s!"export format {fv}: only 3.1.0 is read"
    if (← get).header then throw "a second header"
    modify fun t => { t with header := true }
  else
    unless (← get).header do throw "a declaration before the header"
    modify fun t => { t with cur := #[] }; let e ← frozen (declOf j)
    modify fun t => { t with out := t.out.push e, eids := t.eids.push t.cur }

end Rd

def decodeLine (s : Dec) (l : ByteArray) : Except String Dec :=
  let s := { s with line := s.line + 1 }
  match JV.parse l with
  | .error e => .error s!"line {s.line}: {e}"
  | .ok j => match (Rd.record j).run s with
    | .ok ((), s') => .ok s'
    | .error e => .error s!"line {s.line}: {e}"

def decodeLines (ls : List ByteArray) : Except String (List KDecl) := do
  let s ← ls.foldlM decodeLine {}
  unless s.header do throw "no header line"
  return s.out.toList

/-- Bytes read per `IO.FS.Handle.read`. -/
def chunkBytes : USize := 1048576

theorem ofNat_size_le (b : ByteArray) : (USize.ofNat b.size).toNat ≤ b.size := by
  rw [USize.toNat_ofNat']; exact Nat.mod_le _ _

def nlFrom (buf : ByteArray) (n : USize) (hn : n.toNat ≤ buf.size) (j : USize) : USize :=
  if h : j < n then
    have hj : j.toNat < n.toNat := USize.lt_iff_toNat_lt.mp h
    if buf.uget j (Nat.lt_of_lt_of_le hj hn) == 10 then j else nlFrom buf n hn (j + 1)
  else n
termination_by n.toNat - j.toNat
decreasing_by
  have h2 : n.toNat < 2 ^ System.Platform.numBits := USize.toNat_lt_size n
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]; omega

def foldLines (buf : ByteArray) (i : Nat) (s : Dec) : Except String (Dec × Nat) :=
  go (buf.size + 1) i s
where
  go : Nat → Nat → Dec → Except String (Dec × Nat)
    | 0, st, s => .ok (s, st)
    | fuel + 1, st, s =>
      let j := (nlFrom buf (USize.ofNat buf.size) (ofNat_size_le buf) (USize.ofNat st)).toNat
      if j < buf.size then
        match decodeLine s (buf.extract st j) with
        | .ok s => go fuel (j + 1) s
        | .error e => .error e
      else .ok (s, st)

/-- The fold `decodeLines` makes, over the file's newline-separated lines. -/
def decodeFile (path : System.FilePath) : IO Dec := do
  let h ← IO.FS.Handle.mk path .read
  let mut s : Dec := {}
  let mut rest : ByteArray := .empty
  repeat
    let chunk ← h.read chunkBytes
    if chunk.isEmpty then break
    let buf := rest ++ chunk
    match foldLines buf 0 s with
    | .ok (s', st) => s := s'; rest := buf.extract st buf.size
    | .error e => throw (IO.userError e)
  unless rest.isEmpty do
    match decodeLine s rest with
    | .ok s' => s := s'
    | .error e => throw (IO.userError e)
  unless s.header do throw (IO.userError "no header line")
  return s

end Sgcheck
