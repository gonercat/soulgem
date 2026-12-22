module

public import Soulgem.SpecK.Defs
public import Soulgem.Spec.Profile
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

/-! lean4export 3.1.0 and 3.2.0 ndjson to the log -/

namespace Sgcheck
open Lean Soulgem.SpecK Soulgem.Spec

structure IndFlags where
  isImpredicative : Bool
  isK : Bool
  hasProjections : Bool
  hasEta : Bool
  hasLargeElim : Bool
  deriving DecidableEq, Repr, Inhabited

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
  hdr31 : Bool := false
  iflags : Array (Name × IndFlags) := #[]

def Dec.profile (d : Dec) : KProfile := KProfile.ofShape (d.hdr31 || !d.header)

/-- No 3.2.0 header read yet. -/
def Dec.not32 (d : Dec) : Bool := d.hdr31 || !d.header

theorem Dec.profile_of_hdr31 {d : Dec} (h : d.header = true → d.hdr31 = true) : d.profile = .k436 := by
  cases hh : d.header <;> simp_all [Dec.profile, KProfile.ofShape]

/-- The node table: `snodes[i].denote exprs = exprs[i]` (`U.SStore`). -/
@[inline] def Dec.snodes (d : Dec) : U.KTab := ⟨d.exprs, d.kids⟩

abbrev DM := StateT Dec (Except String)

def malformedTag : String := "malformed: "

namespace Rd

@[inline] def bad (m : String) : String := malformedTag ++ m

@[inline] def nat (j : JV) (k : String) : DM Nat := match j.getObjValAs? Nat k with
  | .ok n => pure n | .error e => throw (bad s!"{k}: {e}")
@[inline] def bool (j : JV) (k : String) : DM Bool := match j.getObjValAs? Bool k with
  | .ok b => pure b | .error e => throw (bad s!"{k}: {e}")
@[inline] def at! {α} [Inhabited α] (a : Array α) (i : Nat) (what : String) : DM α :=
  if h : i < a.size then pure a[i] else throw s!"{what} {i} not yet defined"
@[inline] def name (j : JV) (k : String) : DM Name := do at! (← get).names (← nat j k) "name"
@[inline] def expr (j : JV) (k : String) : DM Expr := do at! (← get).exprs (← nat j k) "expr"
@[inline] def eid (j : JV) (k : String) : DM (Nat × Expr) := do
  let i ← nat j k
  return (i, ← at! (← get).exprs i "expr")
@[inline] def idxs (j : JV) (k : String) : DM (List Nat) := match j.getObjValAs? (Array Nat) k with
  | .ok a => pure a.toList | .error _ => throw (bad s!"{k}: not an index array")
def names (j : JV) (k : String) : DM (List Name) := do
  let t ← get; (← idxs j k).mapM fun i => at! t.names i "name"
def levelsOf (j : JV) (k : String) : DM (List Level) := do
  let t ← get; (← idxs j k).mapM fun i => at! t.levels i "level"

def binfo : String → DM BinderInfo
  | "default" => pure .default | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit | "instImplicit" => pure .instImplicit
  | s => throw (bad s!"binderInfo {s}")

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

/-- LeanExport's `scanQuotedNat` (Scan/Scanner.lean, not in this repository): decimal digits only (`String.toNat?` also
takes `_`). -/
def natLit? (s : String) : Option Nat := if s.all Char.isDigit then s.toNat? else none

/-- A `natVal` string: `String.toNat?` at k436, decimal digits only at k438. -/
def natRead (p : KProfile) (s : String) : Option Nat := if p.statedFlags then natLit? s else s.toNat?

theorem natRead_k436 (s : String) : natRead KProfile.k436 s = s.toNat? := rfl

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else none

def hexBytes? (s : String) : Option ByteArray := go s.toList .empty
where
  go : List Char → ByteArray → Option ByteArray
    | [], r => some r
    | a :: b :: cs, r => match hexDigit? a, hexDigit? b with
      | some x, some y => go cs (r.push (UInt8.ofNat (16 * x + y)))
      | _, _ => none
    | [_], _ => none

def byteLitName (hex : String) : Name := .str (.str .anonymous "_litb") hex

def byteLitBytes? : Name → Option ByteArray
  | .str (.str .anonymous "_litb") hex => hexBytes? hex
  | _ => none

def hexOf (b : ByteArray) : String :=
  b.foldl (init := "") fun s x => s.push (Nat.digitChar (x.toNat / 16)) |>.push (Nat.digitChar (x.toNat % 16))

/-- Every byte array literal as the constant `byteLitName`, the decoder's reading of a `byteArrayVal` record. -/
def byteLitNormExpr (e : Expr) : Expr :=
  e.replace fun
    | .lit (.byteArrayVal b) => some (.const (byteLitName (hexOf b)) [])
    | _ => none

def byteLitNorm : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo { v with type := byteLitNormExpr v.type }
  | .defnInfo v => .defnInfo { v with type := byteLitNormExpr v.type, value := byteLitNormExpr v.value }
  | .thmInfo v => .thmInfo { v with type := byteLitNormExpr v.type, value := byteLitNormExpr v.value }
  | .opaqueInfo v => .opaqueInfo { v with type := byteLitNormExpr v.type, value := byteLitNormExpr v.value }
  | .quotInfo v => .quotInfo { v with type := byteLitNormExpr v.type }
  | .inductInfo v => .inductInfo { v with type := byteLitNormExpr v.type }
  | .ctorInfo v => .ctorInfo { v with type := byteLitNormExpr v.type }
  | .recInfo v => .recInfo { v with
      type := byteLitNormExpr v.type, rules := v.rules.map fun r => { r with rhs := byteLitNormExpr r.rhs } }

def exprOf (j : JV) : DM (Expr × U.SNode) := do
  if let .ok v := j.getObjValAs? Nat "bvar" then return (.bvar v, .bvar v)
  if let .ok v := j.getObjValAs? Nat "sort" then
    let u ← at! (← get).levels v "level"; return (.sort u, .sort u)
  if let .ok s := j.getObjValAs? String "natVal" then
    let st ← get
    let some n := natRead st.profile s | throw (bad s!"natVal {s}")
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
  if let .ok s := j.getObjValAs? String "byteArrayVal" then
    if (← get).not32 then throw (bad "record shape: byteArrayVal outside a 3.2.0 export")
    match hexBytes? s with
    | some _ => return (.const (byteLitName s) [], .const (byteLitName s) [])
    | none => throw (bad s!"byteArrayVal {s}: not pairs of lowercase hexadecimal digits")
  throw (bad "unknown expression record")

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
  throw (bad "unknown level record")

def nameOf (j : JV) : DM Name := do
  if let .ok s := j.getObjVal? "str" then
    let (p, str) := ((← name s "pre"), (s.getObjValAs? String "str").toOption.getD "")
    return .str p str
  if let .ok s := j.getObjVal? "num" then return .num (← name s "pre") (← nat s "i")
  throw (bad "unknown name record")

def cval (d : JV) : DM ConstantVal := do
  return { name := (← name d "name"), levelParams := (← names d "levelParams"), type := (← exprD d "type") }

def arr (d : JV) (k : String) : DM (Array JV) := match d.getObjValAs? (Array JV) k with
  | .ok a => pure a | .error e => throw (bad s!"{k}: {e}")

def piArity : Expr → Nat
  | .forallE _ _ b _ => piArity b + 1
  | _ => 0

def piTail : Expr → Expr
  | .forallE _ _ b _ => piTail b
  | e => e

def flagKeys : List String := ["isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"]

/-- A type record's flags under a 3.2.0 header: all five, no `isReflexive` (LeanExport's Scan/Scanner.lean, not in this
repository: its missing-key and unknown-key errors). -/
def flags? (t : JV) : DM (Option IndFlags) := do
  if (← get).hdr31 then return none
  let n := (flagKeys.filter fun k => (t.getObjVal? k).toOption.isSome).length
  let refl := (t.getObjVal? "isReflexive").toOption.isSome
  unless n == flagKeys.length && !refl do
    throw (bad s!"record shape: a type record with {n} of {flagKeys.length} flags, isReflexive {refl}")
  return some ⟨← bool t "isImpredicative", ← bool t "isK", ← bool t "hasProjections", ← bool t "hasEta",
    ← bool t "hasLargeElim"⟩

def inductive_ (d : JV) : DM KDecl := do
  let ctor (c : JV) : DM (Name × Expr) := do return ((← name c "name"), (← expr c "type"))
  let ctors ← (← arr d "ctors").mapM ctor
  let tys ← (← arr d "types").toList.mapM fun t => do
    let b ← cval t
    let cs ← (← names t "ctors").mapM fun c => match ctors.find? (·.1 == c) with
      | some (_, ty) => pure (⟨c, ty⟩ : Constructor)
      | none => throw s!"inductive {b.name}: constructor {c} absent from the record"
    return (b, (← nat t "numParams"), (← bool t "isUnsafe"), (← names t "all"), (⟨b.name, b.type, cs, false, false, false, false, false⟩ : InductiveType))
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
  let fls ← (← arr d "types").toList.mapM fun t => do return ((← name t "name"), (← flags? t))
  modify fun s => { s with iflags := s.iflags ++ (fls.filterMap fun (n, f) => f.map (n, ·)).toArray }
  return ⟨.inductDecl b0.levelParams nps (tys.map (·.2.2.2.2)) uns, recs⟩

def hintsOf (d : JV) : DM ReducibilityHints := match d.getObjVal? "hints" with
  | .ok h => match h.getStr? with
    | .ok "abbrev" => pure .abbrev
    | .ok "opaque" => pure .opaque
    | _ => do pure (.regular (UInt32.ofNat (← nat h "regular")))
  | .error e => throw (bad e)

def declOf (j : JV) : DM KDecl := do
  if let .ok d := j.getObjVal? "def" then
    let safety ← match d.getObjValAs? String "safety" with
      | .ok "safe" => pure DefinitionSafety.safe | .ok "unsafe" => pure .unsafe
      | .ok "partial" => pure .partial | _ => throw (bad "safety")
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
  throw (bad "unknown record")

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
    unless fv == some "3.1.0" || fv == some "3.2.0" do throw s!"export format {fv}: only 3.1.0 and 3.2.0 are read"
    if (← get).header then throw "a second header"
    modify fun t => { t with header := true, hdr31 := fv == some "3.1.0" }
  else
    unless (← get).header do throw "a declaration before the header"
    modify fun t => { t with cur := #[] }; let e ← frozen (declOf j)
    modify fun t => { t with out := t.out.push e, eids := t.eids.push t.cur }

end Rd

def errText (hdr31 : Bool) (e : String) : String :=
  if hdr31 && e.startsWith malformedTag && !e.startsWith (malformedTag ++ "record shape") then
    (e.drop malformedTag.length).toString
  else e

/-- A `\u` escape of a UTF-16 surrogate outside a high-low pair (`JV.escaped` reads it as U+FFFD). -/
def loneSurrogate (b : ByteArray) : Bool := go 0 b.size
where
  go (i : Nat) : Nat → Bool
    | 0 => false
    | fuel + 1 =>
      if JV.byteN b i != 92 then (if i < b.size then go (i + 1) fuel else false)
      else if JV.byteN b (i + 1) != 117 then go (i + 2) fuel
      else match JV.hex4 b (i + 2) with
        | none => go (i + 2) fuel
        | some v =>
          if v < 0xD800 || 0xE000 ≤ v then go (i + 6) fuel
          else if v < 0xDC00 && (JV.lowSurrogate b (i + 6) v).isSome then go (i + 12) fuel
          else true

def decodeLineAny (s : Dec) (l : ByteArray) : Except String Dec :=
  let s := { s with line := s.line + 1 }
  if s.profile.statedFlags && loneSurrogate l then
    .error s!"line {s.line}: {errText s.hdr31 (Rd.bad "unpaired surrogate escape")}" else
  match JV.parse l with
  | .error e => .error s!"line {s.line}: {errText s.hdr31 (Rd.bad e)}"
  | .ok j => match (Rd.record j).run s with
    | .ok ((), s') => .ok s'
    | .error e => .error s!"line {s.line}: {errText s.hdr31 e}"

def decodeLinesAny (ls : List ByteArray) : Except String (List KDecl) := do
  let s ← ls.foldlM decodeLineAny {}
  unless s.header do throw "no header line"
  return s.out.toList

/-- `decodeLineAny` on lean4export 3.1.0 only: a 3.2.0 header is refused. -/
def decodeLine (s : Dec) (l : ByteArray) : Except String Dec :=
  match decodeLineAny s l with
  | .ok s' => if s'.header && !s'.hdr31 then .error s!"line {s'.line}: export format 3.2.0: only 3.1.0 is read" else .ok s'
  | .error e => .error e

def decodeLines (ls : List ByteArray) : Except String (List KDecl) := do
  let s ← ls.foldlM decodeLine {}
  unless s.header do throw "no header line"
  return s.out.toList

theorem decodeLine_any {s s' : Dec} {l : ByteArray} (h : decodeLine s l = .ok s') :
    decodeLineAny s l = .ok s' ∧ (s'.header = true → s'.hdr31 = true) := by
  unfold decodeLine at h
  split at h
  · rename_i s'' h''
    split at h
    · cases h
    · cases h; exact ⟨h'', by simp_all⟩
  · cases h

theorem foldlM_decodeLine_any : ∀ {ls : List ByteArray} {s d : Dec}, (s.header = true → s.hdr31 = true) →
    ls.foldlM decodeLine s = .ok d → ls.foldlM decodeLineAny s = .ok d ∧ (d.header = true → d.hdr31 = true)
  | [], s, d, hs, h => by cases h; exact ⟨rfl, hs⟩
  | l :: ls, s, d, _, h => by
    simp only [List.foldlM_cons] at h ⊢
    cases h1 : decodeLine s l with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      obtain ⟨h2, h3⟩ := decodeLine_any h1
      rw [h2]
      exact foldlM_decodeLine_any h3 h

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
        match decodeLineAny s (buf.extract st j) with
        | .ok s => go fuel (j + 1) s
        | .error e => .error e
      else .ok (s, st)

def Dec.tableLits (d : Dec) : Array Name := d.names.filter fun n => (Rd.byteLitBytes? n).isSome

/-- Byte array literals come only from `byteArrayVal`; the name table holds only the export's own names. -/
def Dec.hasByteLit (d : Dec) : Bool :=
  let t := d.tableLits
  d.exprs.any fun e => match e with
    | .const nm [] => (Rd.byteLitBytes? nm).isSome && !t.contains nm
    | _ => false

/-- `d` is `decodeLineAny`'s fold over some list of lines. -/
def DecodedOK (d : Dec) : Prop := ∃ ls : List ByteArray, ls.foldlM decodeLineAny {} = .ok d

theorem DecodedOK.foldlM {s s' : Dec} (h : DecodedOK s) {ls : List ByteArray} (h2 : ls.foldlM decodeLineAny s = .ok s') :
    DecodedOK s' :=
  let ⟨l0, h0⟩ := h
  ⟨l0 ++ ls, by rw [List.foldlM_append, h0]; exact h2⟩

theorem foldLines_go_ok (buf : ByteArray) : ∀ fuel st (s s' : Dec) st',
    foldLines.go buf fuel st s = .ok (s', st') → ∃ ls : List ByteArray, ls.foldlM decodeLineAny s = .ok s'
  | 0, _, s, s', _, h => by
    simp only [foldLines.go, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨[], by rw [← h.1]; rfl⟩
  | fuel + 1, st, s, s', st', h => by
    unfold foldLines.go at h
    dsimp only at h
    split at h
    · split at h
      · rename_i s1 h1
        obtain ⟨ls, hls⟩ := foldLines_go_ok buf fuel _ s1 s' st' h
        refine ⟨buf.extract st (nlFrom buf (USize.ofNat buf.size) (ofNat_size_le buf) (USize.ofNat st)).toNat :: ls, ?_⟩
        rw [List.foldlM_cons, h1]
        exact hls
      · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨[], by rw [← h.1]; rfl⟩

def decodeFileC (path : System.FilePath) : IO {d : Dec // DecodedOK d} := do
  let h ← IO.FS.Handle.mk path .read
  let mut s : {d : Dec // DecodedOK d} := ⟨{}, [], rfl⟩
  let mut rest : ByteArray := .empty
  repeat
    let chunk ← h.read chunkBytes
    if chunk.isEmpty then break
    let buf := rest ++ chunk
    match hf : foldLines buf 0 s.1 with
    | .ok (s', st) =>
      s := ⟨s', let ⟨_, hl⟩ := foldLines_go_ok buf _ _ _ _ _ hf; s.2.foldlM hl⟩
      rest := buf.extract st buf.size
    | .error e => throw (IO.userError e)
  unless rest.isEmpty do
    match hl : decodeLineAny s.1 rest with
    | .ok s' => s := ⟨s', s.2.foldlM (ls := [rest]) (by simp only [List.foldlM_cons, List.foldlM_nil, hl]; rfl)⟩
    | .error e => throw (IO.userError e)
  unless s.1.header do throw (IO.userError "no header line")
  if s.1.profile.byteLits then
    if let some n := s.1.tableLits[0]? then
      throw (IO.userError s!"line {s.1.line}: name {n}: an export name of the byte array literal form, read under v4.38.0")
  if !s.1.profile.byteLits && s.1.hasByteLit then
    throw (IO.userError s!"line {s.1.line}: {Rd.bad "record shape: a byte array literal in an export read under v4.36.0"}")
  return s

def decodeFile (path : System.FilePath) : IO Dec := (·.1) <$> decodeFileC path

end Sgcheck
