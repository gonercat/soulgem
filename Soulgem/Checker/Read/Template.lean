module

public import Soulgem.Checker.Evaluate.R
public import Soulgem.Checker.Read.Digits
public import Soulgem.Statement.Spells

@[expose] public section

namespace Soulgem.Reader

open R

scoped infixr:60 " ;; " => Stmt.seq

/-! Column `tx` holds the bytes, `dg` the words read. Locals: 40 position, 41 end of output, 42 to 49 scratch, from 50
on two for each open list. -/

def IN (e : Exp) : Exp := .load .tx e
def P : Exp := .var 40
def O : Exp := .var 41

def At (f : Nat → Nat) : Nat → List Nat → Prop
  | _, [] => True
  | p, w :: ws => f p = w ∧ At f (p + 1) ws

def enc (s : List Char) : List UInt8 := s.flatMap String.utf8EncodeChar

def bytes (s : List Char) : List Nat := (enc s).map UInt8.toNat

abbrev Has (m : Mem) (p : Nat) (s : List Char) : Prop := At (rd m .tx) p (bytes s)

theorem at_append {f : Nat → Nat} {p : Nat} {a b : List Nat} :
    At f p (a ++ b) ↔ At f p a ∧ At f (p + a.length) b := by
  induction a generalizing p with
  | nil => simp [At]
  | cons x a ih => simp only [List.cons_append, At, ih, and_assoc, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem at_congr {f g : Nat → Nat} {p : Nat} {ws : List Nat}
    (h : ∀ i < ws.length, g (p + i) = f (p + i)) (hf : At f p ws) : At g p ws := by
  induction ws generalizing p with
  | nil => trivial
  | cons w ws ih =>
    refine ⟨(h 0 (by simp)).trans hf.1, ih (fun i hi => ?_) hf.2⟩
    have := h (i + 1) (by simpa using hi)
    rwa [show p + (i + 1) = p + 1 + i by omega] at this

theorem bytes_append (a b : List Char) : bytes (a ++ b) = bytes a ++ bytes b := by simp [bytes, enc]

theorem bytes_lt {s : List Char} : ∀ a ∈ bytes s, a < 256 := by
  intro a h; obtain ⟨b, -, rfl⟩ := List.mem_map.mp h; exact b.toNat_lt

theorem has_append {m : Mem} {p : Nat} {a b : List Char} :
    Has m p (a ++ b) ↔ Has m p a ∧ Has m (p + (bytes a).length) b := by
  simp [Has, bytes_append, at_append]

/-- What a number stands for. -/
inductive Kind
  | plain | name | level | term
  deriving DecidableEq

/-- The text, and the cells from `2 ^ 31` on of column `rc`, which hold the numbers of a file that does not number in order. -/
structure Src where
  text : Nat → Nat
  cell : Nat → Nat

def src (m : Mem) : Src := ⟨rd m .tx, fun i => rd m .rc (2 ^ 31 + i)⟩

/-- Numbers of names, levels and terms are below this in a file that does not number in order. -/
def IDS : Nat := 2 ^ 24
def Kind.at_ (k : Kind) (back : Nat) : Nat := (2 * k.ctorIdx + back) * IDS

/-- The number `v` of the file is number `w` in order. -/
def Kind.Same (k : Kind) (g : Nat → Nat) (v w : Nat) : Prop :=
  if g 0 = 2 then v < IDS ∧ w < IDS ∧ g (k.at_ 0 + v) = w ∧ g (k.at_ 1 + w) = v ∧ (k = .term ∨ (v = 0 ↔ w = 0)) else v = w

inductive Fixed
  | str (s : List Char)
  | bool (b : Bool)

def Fixed.text : Fixed → List Char
  | str s => '"' :: s ++ ['"']
  | bool true => ['t', 'r', 'u', 'e']
  | bool false => ['f', 'a', 'l', 's', 'e']

def Fixed.json : Fixed → Json
  | str s => .str (.ofList s)
  | bool b => .bool b

mutual

inductive Tm
  | num                                     -- below 2 ^ 32
  | ref (k : Kind)                          -- one of the file's numbers; its place in order is written
  | one (cs : List Fixed)                   -- one of these; its place is written
  | str
  | text                                    -- a string with any escapes; its canonical spelling is written
  | list (t : Tm)
  | many (t : Tm)                           -- a list with white space
  | obj (ms : Ms)
  | any (ms : Ms)                           -- in any order, with white space; the words stay in this order
  | either (c : Cnd) (a b : Tm)             -- 1 and the first, or 0 and the second

inductive Ms
  | last (k : List Char) (t : Tm)
  | more (k : List Char) (t : Tm) (ms : Ms)

end

def hexChar (k : Nat) : Char := .ofNat (if k < 10 then 48 + k else 87 + k)

def spellChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n'] else if c = '\r' then ['\\', 'r']
  else if c.toNat < 0x20 then
    ['\\', 'u', '0', '0', hexChar (c.toNat / 16), hexChar (c.toNat % 16)]
  else [c]

def spell (s : List Char) : List Char := s.flatMap spellChar

def IsStr (f : Nat → Nat) (a n : Nat) (s : String) : Prop :=
  ∃ ds, At f a (bytes (spell ds)) ∧ n = (bytes (spell ds)).length ∧ s = .ofList ds

mutual

inductive Enc (f : Src) : Tm → List Nat → Json → Prop
  | num {w : Nat} : w < 2 ^ 32 → Enc f .num [w] (.num w)
  | ref {k} {v w : Nat} : w < 2 ^ 32 → k.Same f.cell v w → Enc f (.ref k) [w] (.num v)
  | one {cs i c} : cs[i]? = some c → Enc f (.one cs) [i] c.json
  | str {a n s} : IsStr f.text a n s → Enc f .str [a, n] (.str s)
  | text {ds} : Enc f .text ((bytes (spell ds)).length :: bytes (spell ds)) (.str (.ofList ds))
  | list {t ws js} : Encs f t ws js → Enc f (.list t) (js.length :: ws) (.arr js)
  | many {t ws js} : Encs f t ws js → Enc f (.many t) (js.length :: ws) (.arr js)
  | obj {ms ws kvs} : EncM f ms ws kvs → Enc f (.obj ms) ws (.obj kvs)
  | any {ms ws kvs kvs'} : EncM f ms ws kvs → kvs'.Perm kvs → Enc f (.any ms) ws (.obj kvs')
  | left {c a b ws j} : Enc f a ws j → Enc f (.either c a b) (1 :: ws) j
  | right {c a b ws j} : Enc f b ws j → Enc f (.either c a b) (0 :: ws) j

inductive Encs (f : Src) : Tm → List Nat → List Json → Prop
  | nil {t} : Encs f t [] []
  | snoc {t ws js us j} : Encs f t ws js → Enc f t us j → Encs f t (ws ++ us) (js ++ [j])

inductive EncM (f : Src) : Ms → List Nat → List (String × Json) → Prop
  | last {k t ws j} : Enc f t ws j → EncM f (.last k t) ws [(.ofList k, j)]
  | more {k t ms ws j us kvs} : Enc f t ws j → EncM f ms us kvs →
      EncM f (.more k t ms) (ws ++ us) ((.ofList k, j) :: kvs)

end

def plain (s : List Char) : Bool := s.all fun c => 0x20 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\'

def Fixed.ok (c : Fixed) : Bool :=
  (bytes c.text).length ≤ 30 && match c with | .str s => plain s | .bool _ => true

def high : Nat := 2 ^ 31

mutual

def Tm.size : Tm → Nat
  | .num | .ref _ => 11
  | .one _ => 31
  | .str => 10
  | .text => 20
  | .list t | .many t => t.size + 5
  | .obj ms => ms.size
  | .any ms => ms.size + 2
  | .either _ a b => 1 + a.size + b.size

def Ms.size : Ms → Nat
  | .last k t => (bytes k).length + 5 + t.size
  | .more k t ms => (bytes k).length + 4 + t.size + ms.size

end

mutual

def Tm.ok : Tm → Bool
  | .num | .ref _ | .str | .text => true
  | .one cs => cs.length < 2 ^ 32 && cs.all Fixed.ok
  | .list t | .many t => t.ok
  | .obj ms | .any ms => ms.ok
  | .either _ a b => a.ok && b.ok

def Ms.ok : Ms → Bool
  | .last k t => plain k && t.ok
  | .more k t ms => plain k && t.ok && ms.ok

end

def same (n : Nat) (bs : List Nat) : Cnd :=
  if bs.length ≤ 8 then .eq (.text bs.length (.add P (.lit n))) (.lit (lanes bs))
  else .and (.eq (.text 8 (.add P (.lit n))) (.lit (lanes (bs.take 8)))) (same (n + 8) (bs.drop 8))
termination_by bs.length

def skipBy (n : Nat) : Stmt := .set 40 (.add P (.lit n))

def need (c : Cnd) : Stmt := .ite c .skip .refuse

def lit (s : List Char) : Stmt := need (same 0 (bytes s)) ;; skipBy (bytes s).length

def push (e : Exp) : Stmt := .store .dg O e ;; .set 41 (.add O (.lit 1))

def digit : Exp := .sub (IN P) (.lit 48)

/-- One more digit, if there is one, and then `s`. -/
def digit1 (s : Stmt) : Stmt := .ite (.lt digit (.lit 10))
  (.set 42 (.add (.mul (.var 42) (.lit 10)) digit) ;; skipBy 1 ;; s) .skip

def value : Stmt :=
  .set 42 (.and (.add (.mul (.var 42) (.lit 10)) (.shr 8 (.var 42))) (.lit 0x00FF00FF00FF00FF)) ;;
  .set 42 (.and (.add (.mul (.var 42) (.lit 100)) (.shr 16 (.var 42))) (.lit 0x0000FFFF0000FFFF)) ;;
  .set 42 (.low 32 (.add (.mul (.var 42) (.lit 10000)) (.shr 32 (.var 42))))

def first0 : Cnd := .eq (.low 8 (.var 42)) (.lit 0)

def number : Stmt :=
  .set 42 (.sub (.text 8 P) (.lit 0x3030303030303030)) ;;
  .set 43 (.and (.or (.add (.var 42) (.lit 0x0606060606060606)) (.var 42)) (.lit 0xF0F0F0F0F0F0F0F0)) ;;
  .ite (.eq (.var 43) (.lit 0))
    (need (.not first0) ;; value ;; skipBy 8 ;; digit1 (digit1 (need (.lt (.var 42) (.lit (2 ^ 32))))))
    (.set 43 (.shr 3 (.ctz (.var 43))) ;; need (.not (.eq (.var 43) (.lit 0))) ;;
      need (.or (.not first0) (.eq (.var 43) (.lit 1))) ;;
      .set 42 (.shlv (.var 42) (.sub (.lit 64) (.shl 3 (.var 43)))) ;; value ;;
      .set 40 (.add P (.var 43))) ;;
  push (.var 42)

/-- Puts the place in order of the number just read in its place. -/
def order (k : Kind) : Stmt :=
  .ite (.eq (.load .rc (.lit (2 ^ 31))) (.lit 2))
    (.set 42 (.load .dg (.sub O (.lit 1))) ;; .set 43 (.load .rc (.add (.lit (2 ^ 31 + k.at_ 0)) (.var 42))) ;;
      need (.and (.lt (.var 42) (.lit IDS)) (.and (.lt (.var 43) (.lit IDS)) (.and (.eq (.load .rc (.add (.lit (2 ^ 31 + k.at_ 1)) (.var 43))) (.var 42))
        (.or (.eq (.lit k.ctorIdx) (.lit 3)) (.or (.eq (.var 42) (.var 43)) (.and (.lt (.lit 0) (.var 42)) (.lt (.lit 0) (.var 43)))))))) ;;
      .store .dg (.sub O (.lit 1)) (.var 43)) .skip

def choice (i : Nat) : List Fixed → Stmt
  | [] => .refuse
  | c :: cs => .ite (same 0 (bytes c.text)) (skipBy (bytes c.text).length ;; push (.lit i))
      (choice (i + 1) cs)

/-- One character of a string, as JSON writes it; of the `\u` escapes only `\u00xx`. -/
def next (n : Nat) : Exp := IN (.add P (.lit n))
def among (e : Exp) (lo n : Nat) : Cnd := .lt (.sub e (.lit lo)) (.lit n)
def tail (n : Nat) : Cnd := among (next n) 0x80 0x40
def isHex (n : Nat) : Cnd := .or (among (next n) 48 10) (among (next n) 97 6)
def oneOf (e : Exp) : List Nat → Cnd
  | [] => .lt e e
  | w :: ws => .or (.eq e (.lit w)) (oneOf e ws)

def character : Stmt :=
  .set 44 (IN P) ;;
  .ite (.lt (.var 44) (.lit 0x80))
    (.ite (.eq (.var 44) (.lit 92))
      (.ite (oneOf (next 1) [34, 92, 110, 114]) (skipBy 2)
        (need (.and (.eq (next 1) (.lit 117)) (.and (.eq (next 2) (.lit 48))
          (.and (.eq (next 3) (.lit 48)) (.and (among (next 4) 48 2) (.and (isHex 5)
            (.not (.and (.eq (next 4) (.lit 48)) (oneOf (next 5) [97, 100])))))))) ;; skipBy 6))
      (need (.not (.lt (.var 44) (.lit 0x20))) ;; skipBy 1))
    (.ite (among (.var 44) 0xC2 30) (need (tail 1) ;; skipBy 2)
      (.ite (among (.var 44) 0xE0 16)
        (need (.and (tail 1) (.and (tail 2) (.and
          (.not (.and (.eq (.var 44) (.lit 0xE0)) (.lt (next 1) (.lit 0xA0))))
          (.not (.and (.eq (.var 44) (.lit 0xED)) (.not (.lt (next 1) (.lit 0xA0)))))))) ;; skipBy 3)
        (need (.and (among (.var 44) 0xF0 5) (.and (tail 1) (.and (tail 2) (.and (tail 3) (.and
          (.not (.and (.eq (.var 44) (.lit 0xF0)) (.lt (next 1) (.lit 0x90))))
          (.not (.and (.eq (.var 44) (.lit 0xF4)) (.not (.lt (next 1) (.lit 0x90)))))))))) ;;
          skipBy 4)))

def string : Stmt :=
  lit ['"'] ;; .set 43 P ;;
  .loop (.and (.not (.eq (IN P) (.lit 34))) (.lt P (.lit high))) character ;;
  .set 42 (.sub P (.var 43)) ;; lit ['"'] ;; push (.var 43) ;; push (.var 42)

def quoted (k : List Char) : List Char := '"' :: k ++ ['"']
def key (k : List Char) : List Char := '"' :: k ++ ['"', ':']

def anyHex (n : Nat) : Cnd := .or (isHex n) (among (next n) 65 6)
def hexAt (n : Nat) : Exp := .add (.low 4 (next n)) (.mul (.lit 9) (.shr 6 (next n)))

def codeUnit (r : Nat) : Stmt :=
  need (.and (.eq (IN P) (.lit 92)) (.and (.eq (next 1) (.lit 117)) (.and (anyHex 2) (.and (anyHex 3) (.and (anyHex 4) (anyHex 5)))))) ;;
  .set r (.add (.shl 4 (.add (.shl 4 (.add (.shl 4 (hexAt 2)) (hexAt 3))) (hexAt 4))) (hexAt 5)) ;; skipBy 6

def pushes : List Exp → Stmt
  | [] => .skip
  | e :: es => push e ;; pushes es

def spellOut : Stmt :=
  let v : Exp := .var 45
  let six (k : Nat) : Exp := .add (.lit 128) (.low 6 (.shr k v))
  .ite (.lt v (.lit 128))
    (.ite (oneOf v [34, 92]) (pushes [.lit 92, v])
    (.ite (.eq v (.lit 10)) (pushes [.lit 92, .lit 110])
    (.ite (.eq v (.lit 13)) (pushes [.lit 92, .lit 114])
    (.ite (.lt v (.lit 32)) (pushes [.lit 92, .lit 117, .lit 48, .lit 48, .add (.lit 48) (.shr 4 v),
        .add (.add (.lit 48) (.low 4 v)) (.mul (.lit 39) (.shr 4 (.add (.low 4 v) (.lit 6))))])
      (pushes [v])))))
    (.ite (.lt v (.lit 0x800)) (pushes [.add (.lit 192) (.shr 6 v), six 0])
    (.ite (.lt v (.lit 0x10000)) (pushes [.add (.lit 224) (.shr 12 v), six 6, six 0])
      (pushes [.add (.lit 240) (.shr 18 v), six 12, six 6, six 0])))

def shortEscape : List (Nat × Nat) → Stmt
  | [] => .refuse
  | (e, v) :: r => .ite (.eq (next 1) (.lit e)) (.set 45 (.lit v) ;; skipBy 2 ;; spellOut) (shortEscape r)

def item : Stmt :=
  .ite (.and (.eq (IN P) (.lit 92)) (.not (oneOf (next 1) [34, 92, 110, 114])))
    (.ite (.eq (next 1) (.lit 117))
      (codeUnit 45 ;; .ite (among (.var 45) 0xD800 0x800)
        (need (.lt (.var 45) (.lit 0xDC00)) ;; codeUnit 46 ;; need (among (.var 46) 0xDC00 0x400) ;;
          .set 45 (.add (.lit 0x10000) (.add (.shl 10 (.sub (.var 45) (.lit 0xD800))) (.sub (.var 46) (.lit 0xDC00)))) ;; spellOut)
        spellOut)
      (shortEscape [(47, 47), (98, 8), (102, 12), (116, 9)]))
    (.set 47 P ;; character ;; .loop (.lt (.var 47) P) (push (IN (.var 47)) ;; .set 47 (.add (.var 47) (.lit 1))))

def text (d : Nat) : Stmt :=
  lit ['"'] ;; .set d O ;; .set 41 (.add O (.lit 1)) ;;
  .loop (.and (.not (.eq (IN P) (.lit 34))) (.and (.lt P (.lit high)) (.lt O (.lit high)))) item ;;
  lit ['"'] ;; .store .dg (.var d) (.sub O (.add (.var d) (.lit 1)))

def more : Cnd := .and (.eq (IN P) (.lit 44)) (.and (.lt P (.lit high)) (.lt O (.lit high)))

def gapLoop : Stmt := .loop (.and (oneOf (IN P) [32, 9, 13]) (.lt P (.lit high))) (skipBy 1)

def gap : Stmt := .call 40 .readgap [P]
def gapProc : Stmt := .set 40 (.var 0) ;; gapLoop ;; .set 0 P

def listGen (d : Nat) (g s : Stmt) : Stmt :=
  lit ['['] ;; .set d O ;; .set 41 (.add O (.lit 1)) ;; .set (d + 1) (.lit 0) ;; g ;;
  .ite (.eq (IN P) (.lit 93)) .skip
    (s ;; g ;; .set (d + 1) (.lit 1) ;;
      .loop more (lit [','] ;; g ;; s ;; g ;; .set (d + 1) (.add (.var (d + 1)) (.lit 1)))) ;;
  lit [']'] ;; .store .dg (.var d) (.var (d + 1))

def at1 (d i : Nat) : Nat := d + 3 + 2 * i
def at2 (d i : Nat) : Nat := d + 4 + 2 * i

def Ms.keys : Ms → List (List Char)
  | .last k _ => [k]
  | .more k _ ms => k :: ms.keys

def mark (d i : Nat) : List (List Char) → Stmt
  | [] => .skip
  | k :: ks => .ite (.eq (.text (min 8 (bytes (quoted k)).length) (.var (d + 1))) (.lit (lanes ((bytes (quoted k)).take 8))))
      (.set (at1 d i) (.var (d + 1))) (mark d (i + 1) ks)

def on (d n : Nat) : Stmt := .set (d + 1) (.add (.var (d + 1)) (.lit n))
def here (d : Nat) : Exp := IN (.var (d + 1))
def inside (d : Nat) : Cnd := .and (.not (.eq (here d) (.lit 10))) (.lt (.var (d + 1)) (.lit high))

def pass (d : Nat) : Stmt :=
  .set (d + 2) (.lit 0) ;;
  .loop (.and (inside d) (.not (.and (.eq (.var (d + 2)) (.lit 0)) (oneOf (here d) [44, 93, 125]))))
    (.ite (.eq (here d) (.lit 34))
      (on d 1 ;; .loop (.and (inside d) (.not (.eq (here d) (.lit 34)))) (.ite (.eq (here d) (.lit 92)) (on d 2) (on d 1)))
      (.ite (oneOf (here d) [91, 123]) (.set (d + 2) (.add (.var (d + 2)) (.lit 1)))
        (.ite (oneOf (here d) [93, 125]) (.set (d + 2) (.sub (.var (d + 2)) (.lit 1))) .skip)) ;; on d 1)

def clear (d : Nat) : List Nat → Stmt
  | [] => .skip
  | i :: is => .set (at1 d i) (.lit 0) ;; clear d is

def blanks (d : Nat) : Stmt := .call (d + 1) .readgap [.var (d + 1)]

def passProc : Stmt :=
  .set 51 (.var 0) ;; pass 50 ;;
  .ite (.eq (here 50) (.lit 44)) (on 50 1 ;; .loop (.and (inside 50) (oneOf (here 50) [32, 9, 13])) (on 50 1)) .skip ;; .set 0 (.var 51)

def scan (d : Nat) (ks : List (List Char)) : Stmt :=
  clear d (List.range ks.length) ;; .set (d + 1) (.add (.var d) (.lit 1)) ;; blanks d ;;
  .loop (.and (inside d) (.eq (here d) (.lit 34)))
    (mark d 0 ks ;; .call (d + 1) .readpass [.var (d + 1)])

def pick (d : Nat) : List Nat → Stmt
  | [] => .refuse
  | i :: is => .ite (.eq P (.var (at1 d i))) (.set 40 (.var (at2 d i))) (pick d is)

def tile (d n : Nat) : Stmt :=
  .set (d + 2) (.lit n) ;;
  .loop (.lt (.lit 1) (.var (d + 2))) (pick d (List.range n) ;; lit [','] ;; gap ;; .set (d + 2) (.sub (.var (d + 2)) (.lit 1))) ;;
  pick d (List.range n) ;; lit ['}'] ;; .skip

def memb (d i : Nat) (k : List Char) (s : Stmt) : Stmt :=
  .set 40 (.var (at1 d i)) ;; need (.lt P (.lit high)) ;; lit (quoted k) ;; gap ;; lit [':'] ;; gap ;; s ;; gap ;; .set (at2 d i) P ;; .set 40 (.var d)

/-! A procedure gets the position and the output position, and returns both in local 0. -/

def proc (s : Stmt) : Stmt := .set 40 (.var 0) ;; .set 41 (.var 1) ;; s ;; .set 0 (.add (.shl 32 O) P)
def via (f : Fn) : Stmt := .call 42 f [P, O] ;; .set 41 (.shr 32 (.var 42)) ;; .set 40 (.low 32 (.var 42))

def Tm.fn? : Tm → Option Fn
  | .num => some .readnum
  | .list .num => some .readnums
  | .many .num => some .readmany
  | .text => some .readtext
  | .ref .name => some .readname
  | .ref .level => some .readlevel
  | .ref .term => some .readterm
  | _ => none

def inline (_ : Tm) : Option Fn := none

def part (o : Option Fn) (s : Stmt) : Stmt := match o with
  | some f => via f
  | none => s

mutual

def Tm.gen (q : Tm → Option Fn) (d : Nat) : Tm → Stmt
  | .num => number
  | .ref k => number ;; order k
  | .one cs => choice 0 cs
  | .str => string
  | .text => text d
  | .list t => listGen d .skip (part (q t) (t.gen q (d + 2)))
  | .many t => listGen d gap (part (q t) (t.gen q (d + 2)))
  | .obj ms => ms.gen q d ['{']
  | .any ms =>
    .set d P ;; scan d ms.keys ;; ms.genAny q d (at1 d ms.keys.length) 0 ;; lit ['{'] ;; gap ;; tile d ms.keys.length
  | .either c a b => .ite c (push (.lit 1) ;; part (q a) (a.gen q d)) (push (.lit 0) ;; part (q b) (b.gen q d))

def Ms.gen (q : Tm → Option Fn) (d : Nat) (open_ : List Char) : Ms → Stmt
  | .last k t => lit (open_ ++ key k) ;; part (q t) (t.gen q d) ;; lit ['}']
  | .more k t ms => lit (open_ ++ key k) ;; part (q t) (t.gen q d) ;; ms.gen q d [',']

def Ms.genAny (q : Tm → Option Fn) (d d' i : Nat) : Ms → Stmt
  | .last k t => memb d i k (part (q t) (t.gen q d'))
  | .more k t ms => memb d i k (part (q t) (t.gen q d')) ;; ms.genAny q d d' (i + 1)

end

def procOf : Fn → Stmt
  | .readnum => proc (Tm.num.gen inline 50)
  | .readnums => proc ((Tm.list .num).gen inline 50)
  | .readmany => proc ((Tm.many .num).gen inline 50)
  | .readtext => proc (Tm.text.gen inline 50)
  | .readname => proc ((Tm.ref .name).gen inline 50)
  | .readlevel => proc ((Tm.ref .level).gen inline 50)
  | .readterm => proc ((Tm.ref .term).gen inline 50)
  | .readgap => gapProc
  | .readpass => passProc
  | _ => .refuse

class Procs (Pr : Fn → Stmt) : Prop where
  ok : ∀ {t : Tm} {f : Fn}, t.fn? = some f → Pr f = proc (t.gen inline 50)
  gap : Pr .readgap = gapProc
  pass : Pr .readpass = passProc

end Soulgem.Reader
