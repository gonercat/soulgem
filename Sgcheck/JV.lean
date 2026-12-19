module

public import Init.Data.ByteArray
public import Init.Data.String.Basic

@[expose] public section

/-! `JV.parse`: `Lean.Json.parse` (`Json.Parser.any`) on bytes, total by fuel, onto a tape; `JV` is a value on it. -/

namespace Sgcheck

structure JV where
  b : ByteArray
  t : Array Nat
  p : USize

namespace JV

theorem toNat_lt_of_lt {i : USize} {n : Nat} (h : i < n.toUSize) : i.toNat < n := by
  have := USize.lt_iff_toNat_lt.mp h
  rw [Nat.toUSize_eq, USize.toNat_ofNat'] at this
  exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)

theorem toNat_succ {i n : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 : n.toNat < 2 ^ System.Platform.numBits := USize.toNat_lt_size n
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]

theorem sub_succ_lt {i n : USize} (h : i < n) : n.toNat - (i + 1).toNat < n.toNat - i.toNat := by
  have := toNat_succ h; have := USize.lt_iff_toNat_lt.mp h; omega

/-- The byte at `i`, `0` past the end. `0` is refused wherever a byte is read, as the end of input is. -/
@[inline] def byte (b : ByteArray) (i : USize) : UInt8 :=
  if h : i < b.usize then b.uget i (toNat_lt_of_lt h) else 0

@[inline] def byteN (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

@[inline] def cell (t : Array Nat) (r : USize) : Nat :=
  if h : r < t.usize then t.uget r (toNat_lt_of_lt h) else 0

@[inline] def pos (t : Array Nat) (r : USize) : USize := (cell t r).toUSize

def ws (b : ByteArray) (i : USize) : USize :=
  if h : i < b.usize then
    let c := b.uget i (toNat_lt_of_lt h)
    if c == 9 || c == 10 || c == 13 || c == 32 then ws b (i + 1) else i
  else i
termination_by b.usize.toNat - i.toNat
decreasing_by exact sub_succ_lt h

@[inline] def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

def digitsEnd (b : ByteArray) (i : USize) : USize :=
  if h : i < b.usize then if isDigit (b.uget i (toNat_lt_of_lt h)) then digitsEnd b (i + 1) else i else i
termination_by b.usize.toNat - i.toNat
decreasing_by exact sub_succ_lt h

def digitsVal (b : ByteArray) (i j : USize) (acc : UInt64) : UInt64 :=
  if h : i < j then digitsVal b (i + 1) j (10 * acc + (byte b i - 48).toUInt64) else acc
termination_by j.toNat - i.toNat
decreasing_by exact sub_succ_lt h

def plain (b : ByteArray) (i : USize) : USize :=
  if h : i < b.usize then
    let c := b.uget i (toNat_lt_of_lt h)
    if c == 34 || c == 92 || c < 32 then i else plain b (i + 1)
  else i
termination_by b.usize.toNat - i.toNat
decreasing_by exact sub_succ_lt h

def digits (b : ByteArray) (i acc n : Nat) : Nat × Nat × Nat :=
  if h : i < b.size then
    let c := b[i]
    if isDigit c then digits b (i + 1) (10 * acc + (c - 48).toNat) (n + 1) else (acc, n, i)
  else (acc, n, i)
termination_by b.size - i

def hexVal (c : UInt8) : Option Nat :=
  if isDigit c then some (c - 48).toNat
  else if 97 ≤ c && c ≤ 102 then some (c - 87).toNat
  else if 65 ≤ c && c ≤ 70 then some (c - 55).toNat
  else none

def hex4 (b : ByteArray) (i : Nat) : Option Nat := do
  let a ← hexVal (byteN b i); let c ← hexVal (byteN b (i + 1))
  let d ← hexVal (byteN b (i + 2)); let e ← hexVal (byteN b (i + 3))
  some (a * 4096 + c * 256 + d * 16 + e)

def lowSurrogate (b : ByteArray) (i hi : Nat) : Option (Char × Nat) := do
  unless byteN b i == 92 && byteN b (i + 1) == 117 && (byteN b (i + 2) == 100 || byteN b (i + 2) == 68) do none
  let a ← hexVal (byteN b (i + 3)); let c ← hexVal (byteN b (i + 4)); let d ← hexVal (byteN b (i + 5))
  let v := a * 256 + c * 16 + d
  if v < 0xC00 then none
  some (Char.ofNat ((hi % 1024) * 1024 + v % 1024 + 0x10000), i + 6)

def escaped (b : ByteArray) (i : Nat) : Option (Char × Nat) :=
  match byteN b i with
  | 92 => some ('\\', i + 1) | 34 => some ('"', i + 1) | 47 => some ('/', i + 1)
  | 98 => some ('\x08', i + 1) | 102 => some ('\x0c', i + 1) | 110 => some ('\n', i + 1)
  | 114 => some ('\x0d', i + 1) | 116 => some ('\t', i + 1)
  | 117 => do
    let v ← hex4 b (i + 1)
    let j := i + 5
    if v < 0xD800 then some (Char.ofNat v, j)
    else if v < 0xE000 then
      if v < 0xDC00 then some ((lowSurrogate b j v).getD ('�', j)) else some ('�', j)
    else some (Char.ofNat v, j)
  | _ => none

def readStr (b : ByteArray) : Nat → Nat → String → Except Nat (String × Nat)
  | 0, i, _ => .error i
  | fuel + 1, i, acc =>
    let j := (plain b i.toUSize).toNat
    match String.fromUTF8? (b.extract i j) with
    | none => .error i
    | some s =>
      let acc := acc ++ s
      match byteN b j with
      | 34 => .ok (acc, j + 1)
      | 92 => match escaped b (j + 1) with
        | some (c, k) => readStr b fuel k (acc.push c)
        | none => .error j
      | _ => .error j

/-- UTF-8 sequence length from a valid lead byte at or above 0x80. -/
@[inline] def leadLen (c : UInt8) : Nat := if c < 0xE0 then 2 else if c < 0xF0 then 3 else 4

/-- `String.fromUTF8? (b.extract i j)` succeeds, for `j` at an ASCII byte or the end (no sequence crosses `j`). -/
def utf8OkN (b : ByteArray) (i j : Nat) : Bool :=
  if h : i < j then
    let c := byteN b i
    if c < 128 then utf8OkN b (i + 1) j
    else
      have : 1 ≤ leadLen (byteN b i) := by unfold leadLen; split <;> (try split) <;> omega
      b.validateUTF8At i && utf8OkN b (i + leadLen c) j
  else true
termination_by j - i

def utf8Ok (b : ByteArray) (i j : USize) : Bool :=
  if h : i < j then
    if byte b i < 128 then utf8Ok b (i + 1) j else utf8OkN b i.toNat j.toNat
  else true
termination_by j.toNat - i.toNat
decreasing_by exact sub_succ_lt h

def lit (b : ByteArray) (i : USize) (w : List UInt8) : Option USize :=
  match w with
  | [] => some i
  | c :: w => if byte b i == c then lit b (i + 1) w else none

/-- A number: `some n` where `Json` reads a `Nat`, `none` for any other number. -/
def readNum (b : ByteArray) (i : Nat) : Except Nat (Option Nat × Nat) :=
  let (neg, i) := if byteN b i == 45 then (true, i + 1) else (false, i)
  let sign (n : Nat) : Int := if neg then -(n : Int) else n
  let ofNum (m : Int) (e : Nat) : Option Nat := if e = 0 ∧ 0 ≤ m then some m.toNat else none
  let c := byteN b i
  let whole : Option (Nat × Nat) :=
    if c == 48 then some (0, i + 1)
    else if 49 ≤ c && c ≤ 57 then let (v, _, j) := digits b i 0 0; some (v, j) else none
  match whole with
  | none => .error i
  | some (w, i) =>
    let dec : Option (Int × Nat × Nat) :=
      if byteN b i == 46 then
        if isDigit (byteN b (i + 1)) then
          let (n, d, j) := digits b (i + 1) 0 0
          if d > USize.size then none else some (sign (w * 10 ^ d + n), d, j)
        else none
      else some (sign w, 0, i)
    match dec with
    | none => .error i
    | some (m, e, i) =>
      let c := byteN b i
      if c == 101 || c == 69 then
        let c := byteN b (i + 1)
        if c == 45 then
          if isDigit (byteN b (i + 2)) then
            let (n, _, j) := digits b (i + 2) 0 0
            .ok (ofNum m (e + n), j)
          else .error (i + 2)
        else
          let k := if c == 43 then i + 2 else i + 1
          if isDigit (byteN b k) then
            let (n, _, j) := digits b k 0 0
            if n > 100000 then .error k else .ok (ofNum (m * (10 ^ (n - e) : Nat)) (e - n), j)
          else .error k
      else .ok (ofNum m e, i)

/-- Index past the value whose tag is at `r`. -/
@[inline] def next (t : Array Nat) (r : USize) : USize :=
  match cell t r with
  | 3 => r + 2 | 5 | 6 => r + 3 | 7 | 8 => pos t (r + 1) | _ => r + 1

def strAt (b : ByteArray) (t : Array Nat) (r : USize) : String :=
  let s := cell t (r + 1)
  if cell t r == 5 then (String.fromUTF8? (b.extract s (cell t (r + 2)))).getD ""
  else match readStr b (b.size + 1) s "" with
    | .ok (v, _) => v
    | .error _ => ""

def bytesEq (b : ByteArray) (i j n k : USize) : Bool :=
  if h : k < n then byte b (i + k) == byte b (j + k) && bytesEq b i j n (k + 1) else true
termination_by n.toNat - k.toNat
decreasing_by exact sub_succ_lt h

def strEq (b : ByteArray) (t : Array Nat) (q r : USize) : Bool :=
  if cell t q == 5 && cell t r == 5 then
    let (s, e) := (pos t (q + 1), pos t (q + 2))
    let (s', e') := (pos t (r + 1), pos t (r + 2))
    e - s == e' - s' && bytesEq b s s' (e - s) 0
  else strAt b t q == strAt b t r

def litEq (b : ByteArray) (k : String) (i : USize) (n : Nat) : Bool :=
  if h : n < k.utf8ByteSize then byte b (i + n.toUSize) == k.getUTF8Byte ⟨n⟩ h && litEq b k i (n + 1) else true
termination_by k.utf8ByteSize - n

@[inline] def strIs (b : ByteArray) (t : Array Nat) (r : USize) (k : String) : Bool :=
  if cell t r == 5 then
    let s := pos t (r + 1)
    (pos t (r + 2) - s).toNat == k.utf8ByteSize && litEq b k s 0
  else strAt b t r == k

/-- Some field key from `q` up to `kp` equals the key at `kp`. -/
def dupKey (b : ByteArray) (t : Array Nat) (kp q : USize) : Bool :=
  if h : q < kp then
    if strEq b t q kp then true
    else
      if hq : q < next t (q + 3) then dupKey b t kp (next t (q + 3)) else false
  else false
termination_by kp.toNat - q.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; have := USize.lt_iff_toNat_lt.mp hq; omega

structure TB where
  t : Array Nat
  i : USize
  ok : Bool

@[inline] def TB.fail (s : TB) : TB := { s with ok := false }
@[inline] def TB.close (s : TB) (p : Nat) (i : USize) : TB := { s with t := s.t.set! (p + 1) s.t.size, i := i }

/-- A string body from `s.i` (`readStr`'s acceptance, nothing decoded): its cell, then `s.i` past the quote. -/
def str (b : ByteArray) : Nat → USize → Bool → TB → TB
  | 0, _, _, s => s.fail
  | fuel + 1, st, esc, s =>
    let j := plain b s.i
    if !utf8Ok b s.i j then s.fail else
    match byte b j with
    | 34 => { t := ((s.t.push (if esc then 6 else 5)).push st.toNat).push j.toNat, i := j + 1, ok := true }
    | 92 => match escaped b (j + 1).toNat with
      | some (_, k) => str b fuel st true { s with i := k.toUSize }
      | none => { s with i := j, ok := false }
    | _ => { s with i := j, ok := false }

def num (b : ByteArray) (s : TB) : TB :=
  let i := s.i
  let c := byte b i
  let j := if c == 48 then i + 1 else digitsEnd b i
  let d := byte b j
  if isDigit c && j - i ≤ 19 && d != 46 && d != 101 && d != 69 then
    { s with t := (s.t.push 3).push (digitsVal b i j 0).toNat, i := j }
  else match readNum b i.toNat with
    | .ok (some n, j) => { s with t := (s.t.push 3).push n, i := j.toUSize }
    | .ok (none, j) => { s with t := s.t.push 4, i := j.toUSize }
    | .error j => { s with i := j.toUSize, ok := false }

mutual
def value (b : ByteArray) : Nat → TB → TB
  | 0, s => s.fail
  | fuel + 1, s =>
    let i := s.i
    match byte b i with
    | 91 =>
      let p := s.t.size
      let s := { s with t := (s.t.push 7).push 0, i := ws b (i + 1) }
      if byte b s.i == 93 then s.close p (ws b (s.i + 1)) else elems b fuel p s
    | 123 =>
      let p := s.t.size
      let s := { s with t := (s.t.push 8).push 0, i := ws b (i + 1) }
      if byte b s.i == 125 then s.close p (ws b (s.i + 1)) else fields b fuel p s
    | 34 =>
      let s := str b (b.size + 1) (i + 1) false { s with i := i + 1 }
      if s.ok then { s with i := ws b s.i } else s
    | 102 => match lit b (i + 1) [97, 108, 115, 101] with
      | some j => { s with t := s.t.push 1, i := ws b j } | none => s.fail
    | 116 => match lit b (i + 1) [114, 117, 101] with
      | some j => { s with t := s.t.push 2, i := ws b j } | none => s.fail
    | 110 => match lit b (i + 1) [117, 108, 108] with
      | some j => { s with t := s.t.push 0, i := ws b j } | none => s.fail
    | c => if c == 45 || isDigit c then
        let s := num b s
        if s.ok then { s with i := ws b s.i } else s
      else s.fail

def elems (b : ByteArray) : Nat → Nat → TB → TB
  | 0, _, s => s.fail
  | fuel + 1, p, s =>
    let s := value b fuel s
    if !s.ok then s else
    match byte b s.i with
    | 93 => s.close p (ws b (s.i + 1))
    | 44 => elems b fuel p { s with i := ws b (s.i + 1) }
    | _ => s.fail

def fields (b : ByteArray) : Nat → Nat → TB → TB
  | 0, _, s => s.fail
  | fuel + 1, p, s =>
    if byte b s.i != 34 then s.fail else
    let kp := s.t.size
    let s := str b (b.size + 1) (s.i + 1) false { s with i := s.i + 1 }
    if !s.ok then s else
    let j := ws b s.i
    if dupKey b s.t kp.toUSize (p + 2).toUSize || byte b j != 58 then { s with i := j, ok := false } else
    let s := value b fuel { s with i := ws b (j + 1) }
    if !s.ok then s else
    match byte b s.i with
    | 125 => s.close p (ws b (s.i + 1))
    | 44 => fields b fuel p { s with i := ws b (s.i + 1) }
    | _ => s.fail
end

def parse (b : ByteArray) : Except String JV :=
  let s := value b (b.size + 1) { t := Array.mkEmpty 64, i := ws b 0, ok := true }
  if !s.ok then .error s!"offset {s.i}: JSON syntax"
  else if s.i.toNat = b.size then .ok ⟨b, s.t, 0⟩
  else .error s!"offset {s.i}: expected end of input"

@[inline] def tag (j : JV) : Nat := cell j.t j.p

def findKey (b : ByteArray) (t : Array Nat) (k : String) (e q : USize) : USize :=
  if h : q < e then
    if strIs b t q k then q + 3
    else
      if hq : q < next t (q + 3) then findKey b t k e (next t (q + 3)) else 0
  else 0
termination_by e.toNat - q.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; have := USize.lt_iff_toNat_lt.mp hq; omega

@[inline] def getObjVal? (j : JV) (k : String) : Except String JV :=
  if j.tag != 8 then .error "object expected" else
  let q := findKey j.b j.t k (pos j.t (j.p + 1)) (j.p + 2)
  if q == 0 then .error "property not found" else .ok { j with p := q }

@[inline] def getNat? (j : JV) : Except String Nat :=
  if j.tag == 3 then .ok (cell j.t (j.p + 1)) else .error "Natural number expected"

@[inline] def getBool? (j : JV) : Except String Bool :=
  match j.tag with
  | 1 => .ok false | 2 => .ok true | _ => .error "Bool expected"

@[inline] def getStr? (j : JV) : Except String String :=
  if j.tag == 5 || j.tag == 6 then .ok (strAt j.b j.t j.p) else .error "String expected"

def elemsFrom (j : JV) (e q : USize) (acc : Array JV) : Array JV :=
  if h : q < e then
    if hq : q < next j.t q then elemsFrom j e (next j.t q) (acc.push { j with p := q }) else acc
  else acc
termination_by e.toNat - q.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; have := USize.lt_iff_toNat_lt.mp hq; omega

def getArr? (j : JV) : Except String (Array JV) :=
  if j.tag == 7 then .ok (elemsFrom j (pos j.t (j.p + 1)) (j.p + 2) #[]) else .error "array expected"

class FromJV (α : Type) where
  fromJV? : JV → Except String α

instance : FromJV Nat := ⟨getNat?⟩
instance : FromJV Bool := ⟨getBool?⟩
instance : FromJV String := ⟨getStr?⟩
instance : FromJV JV := ⟨.ok⟩
instance {α : Type} [FromJV α] : FromJV (Array α) := ⟨fun j => do (← getArr? j).mapM FromJV.fromJV?⟩

@[inline] def getObjValAs? (j : JV) (α : Type) [FromJV α] (k : String) : Except String α := do
  FromJV.fromJV? (← j.getObjVal? k)

end JV
end Sgcheck
