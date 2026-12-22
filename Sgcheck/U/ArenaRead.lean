module

public import Sgcheck.U.Outcome

@[expose] public section

/-! `decodeLineAny` on lines that state nothing it drops; keys as in LeanExport/Scan/Scanner.lean. -/

namespace Sgcheck.U.Sweep
open Sgcheck.JV

def cvKeys : List String := ["name", "levelParams", "type"]

def declKeys : List (String × List String) :=
  [("def", cvKeys ++ ["value", "hints", "safety", "all"]), ("thm", cvKeys ++ ["value", "all"]),
   ("opaque", cvKeys ++ ["value", "isUnsafe", "all"]), ("axiom", cvKeys ++ ["isUnsafe"]), ("quot", cvKeys ++ ["kind"]),
   ("inductive", ["types", "ctors", "recs"])]

def typeKeys (hdr31 : Bool) : List String :=
  cvKeys ++ ["numParams", "numIndices", "numNested", "all", "ctors", "isRec", "isUnsafe"] ++
    if hdr31 then ["isReflexive"] else Rd.flagKeys

def ctorKeys : List String := cvKeys ++ ["induct", "cidx", "numParams", "numFields", "isUnsafe"]

def recKeys : List String :=
  cvKeys ++ ["all", "numParams", "numIndices", "numMotives", "numMinors", "rules", "k", "isUnsafe"]

def ruleKeys : List String := ["ctor", "nfields", "rhs"]

def countKeys (t : Array Nat) (e q : USize) (n : Nat) : Nat :=
  if h : q < e then
    if hq : q < next t (q + 3) then countKeys t e (next t (q + 3)) (n + 1) else n
  else n
termination_by e.toNat - q.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; have := USize.lt_iff_toNat_lt.mp hq; omega

/-- `j` is an object with the keys `ks` and no other (`JV.parse` refuses a repeated key). -/
def hasKeys (ks : List String) (j : JV) : Bool :=
  let e := pos j.t (j.p + 1)
  j.tag == 8 && countKeys j.t e (j.p + 2) 0 == ks.length && ks.all fun k => findKey j.b j.t k e (j.p + 2) != 0

def allObj (j : JV) (k : String) (p : JV → Bool) : Bool := (j.getObjValAs? (Array JV) k).toOption.any (·.all p)

def inductiveOk (hdr31 : Bool) (d : JV) : Bool :=
  allObj d "types" (hasKeys (typeKeys hdr31)) && allObj d "ctors" (hasKeys ctorKeys) &&
    allObj d "recs" fun r => hasKeys recKeys r && allObj r "rules" (hasKeys ruleKeys)

def declOk (hdr31 : Bool) (j : JV) (q : USize) : Bool :=
  let v := { j with p := q + 3 }
  match declKeys.find? fun r => strIs j.b j.t q r.1 with
  | none => strIs j.b j.t q "meta"
  | some (k, ks) => hasKeys ks v && match k with
    | "def" => (v.getObjVal? "hints").toOption.any fun h => h.tag != 8 || hasKeys ["regular"] h
    | "inductive" => inductiveOk hdr31 v
    | _ => true

def entryKeys (b : ByteArray) (t : Array Nat) (q : USize) : Nat :=
  if strIs b t q "app" || strIs b t q "const" || strIs b t q "str" || strIs b t q "num" then 2
  else if strIs b t q "lam" || strIs b t q "forallE" then 4
  else if strIs b t q "proj" then 3
  else if strIs b t q "letE" then 5
  else 0

/-- `Rd.record` requires every key of an entry except a name's `str`, so a count finds any other key. -/
def entryOk (j : JV) (q : USize) : Bool :=
  cell j.t (q + 3) != 8 ||
    countKeys j.t (pos j.t (q + 4)) (q + 5) 0 == entryKeys j.b j.t q &&
      (!strIs j.b j.t q "str" || (JV.getObjValAs? { j with p := q + 3 } String "str").toOption.isSome)

def isIndex (j : JV) (q : USize) : Bool :=
  strIs j.b j.t q "ie" || strIs j.b j.t q "in" || strIs j.b j.t q "il"

/-- A line the reader took states one record: a table's index and entry, or one declaration or header. -/
def lineOk (hdr31 : Bool) (j : JV) : Bool :=
  let e := pos j.t (j.p + 1)
  let q := j.p + 2
  let r := next j.t (q + 3)
  if r == e then declOk hdr31 j q
  else next j.t (r + 3) == e && if isIndex j q then entryOk j r else isIndex j r && entryOk j q

def noEscape (b : ByteArray) (i : USize) : Bool :=
  if h : i < b.usize then b.uget i (toNat_lt_of_lt h) != 92 && noEscape b (i + 1) else true
termination_by b.usize.toNat - i.toNat
decreasing_by exact sub_succ_lt h

theorem noEscape_get {b : ByteArray} (hs : b.usize.toNat = b.size) {i : USize} (h : noEscape b i = true) (k : Nat)
    (hk : i.toNat ≤ k) : byteN b k ≠ 92 := by
  unfold noEscape at h
  split at h
  · rename_i hi
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    by_cases he : k = i.toNat
    · subst he
      simp only [byteN, toNat_lt_of_lt hi, ↓reduceDIte]
      exact h.1
    · exact noEscape_get hs h.2 k (by rw [toNat_succ hi]; omega)
  · rename_i hi
    have hb : ¬ k < b.size := by rw [USize.lt_iff_toNat_lt] at hi; omega
    simp [byteN, hb]
termination_by b.usize.toNat - i.toNat
decreasing_by exact sub_succ_lt (by assumption)

theorem loneSurrogate_go {b : ByteArray} (h : ∀ k, byteN b k ≠ 92) : ∀ fuel i, loneSurrogate.go b i fuel = false
  | 0, _ => rfl
  | fuel + 1, i => by
    unfold loneSurrogate.go
    simp only [bne_iff_ne, ne_eq, h i, not_false_eq_true, ↓reduceIte, loneSurrogate_go h fuel, ite_self]

def loneSurrogateF (b : ByteArray) : Bool :=
  if b.usize.toNat = b.size ∧ noEscape b 0 = true then false else loneSurrogate b

theorem loneSurrogateF_eq (b : ByteArray) : loneSurrogateF b = loneSurrogate b := by
  unfold loneSurrogateF
  split
  · rename_i h
    exact (loneSurrogate_go (fun k => noEscape_get h.1 h.2 k (Nat.zero_le k)) _ _).symm
  · rfl

/-- `decodeLineAny` past `JV.parse`. -/
def readParsed (s : Dec) (l : ByteArray) (j : JV) : Except String Dec :=
  let s := { s with line := s.line + 1 }
  if s.profile.statedFlags && loneSurrogateF l then
    .error s!"line {s.line}: {errText s.hdr31 (Rd.bad "unpaired surrogate escape")}" else
  match (Rd.record j).run s with
  | .ok ((), s') => .ok s'
  | .error e => .error s!"line {s.line}: {errText s.hdr31 e}"

theorem readParsed_eq {l : ByteArray} {j : JV} (h : JV.parse l = .ok j) (s : Dec) :
    readParsed s l j = decodeLineAny s l := by
  simp only [readParsed, loneSurrogateF_eq, decodeLineAny, h]; rfl

def decodeLineA (s : Dec) (l : ByteArray) : Except String Dec :=
  match JV.parse l with
  | .error _ => decodeLineAny s l
  | .ok j =>
    let n := s.line + 1
    match readParsed s l j with
    | .error e => .error (if (j.getObjVal? "mdata").toOption.isSome then s!"line {n}: mdata records are not read" else e)
    | .ok s' =>
      if !s'.header then .error s!"line {n}: a record before the header"
      else if lineOk s'.hdr31 j then .ok s'
      else .error s!"line {n}: {errText s'.hdr31 (Rd.bad "keys other than the record's")}"

theorem decodeLineA_ok {s s' : Dec} {l : ByteArray} (h : decodeLineA s l = .ok s') : decodeLineAny s l = .ok s' := by
  unfold decodeLineA at h
  split at h
  · exact h
  · rename_i j hj
    dsimp only at h
    split at h
    · cases h
    · rename_i s1 h1
      split at h
      · cases h
      · split at h
        · cases h; rw [← readParsed_eq hj, h1]
        · cases h

def foldLinesA (buf : ByteArray) : Nat → Nat → {d : Dec // DecodedOK d} → Except String ({d : Dec // DecodedOK d} × Nat)
  | 0, st, s => .ok (s, st)
  | fuel + 1, st, s =>
    let j := (nlFrom buf (USize.ofNat buf.size) (ofNat_size_le buf) (USize.ofNat st)).toNat
    if j < buf.size then
      match h : decodeLineA s.1 (buf.extract st j) with
      | .ok s' => foldLinesA buf fuel (j + 1)
          ⟨s', s.2.foldlM (ls := [buf.extract st j]) (by simp only [List.foldlM_cons, decodeLineA_ok h]; rfl)⟩
      | .error e => .error e
    else .ok (s, st)

/-- The state is an argument, so each chunk's fold owns the tables it extends. -/
partial def foldChunks (h : IO.FS.Handle) (rest : ByteArray) (s : {d : Dec // DecodedOK d}) :
    IO (Except DeclineReason {d : Dec // DecodedOK d}) := do
  let chunk ← h.read chunkBytes
  if chunk.isEmpty && rest.isEmpty then return .ok s
  let buf := if chunk.isEmpty then rest.push 10 else rest ++ chunk
  match foldLinesA buf (buf.size + 1) 0 s with
  | .ok (s', st) => foldChunks h (buf.extract st buf.size) s'
  | .error e => return .error (decodeDecline e)

def decodeFileA (path : System.FilePath) : IO (Except DeclineReason {d : Dec // DecodedOK d}) := do
  try
    match ← foldChunks (← IO.FS.Handle.mk path .read) .empty ⟨{}, [], rfl⟩ with
    | .error dr => return .error dr
    | .ok s =>
      unless s.1.header do return .error (.decodeError "no header line")
      if s.1.profile.byteLits then
        if let some n := s.1.tableLits[0]? then
          return .error (.decodeError
            s!"line {s.1.line}: name {n}: an export name of the byte array literal form, read under v4.38.0")
      return .ok s
  catch e => return .error (.ioError (toString e))

end Sgcheck.U.Sweep
