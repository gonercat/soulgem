module

public import Soulgem.Checker.Evaluate.R

@[expose] public section

namespace Soulgem.R

infixr:60 " ;; " => Stmt.seq
infixr:70 " ⋏ " => Cnd.and
infixr:65 " ⋎ " => Cnd.or
infix:75 " ≐ " => Cnd.eq
infix:75 " ≺ " => Cnd.lt
infix:62 " ≔ " => Stmt.set
infixl:80 " ⊞ " => Exp.add
infixl:80 " ⊟ " => Exp.sub
prefix:max "#" => Exp.lit
prefix:max "&" => Exp.var

abbrev L (c : Col) (e : Exp) : Exp := .load c e
abbrev C (i : Nat) : Exp := .load .gl (.lit i)
def need (c : Cnd) : Stmt := .ite c .skip .refuse
/-- Counter of the refusal reason, the exit code: 0 none, 1 a fault of the file, `noRoom` a table of values that may not grow, else a limit.
`again` moves it to `lastReason`. -/
abbrev reason : Nat := 256
abbrev lastReason : Nat := 257
abbrev noRoom : Nat := 2
def must (c : Cnd) (v : Exp) : Stmt := .ite c .skip (.store .gl #reason v ;; .refuse)
def formE (v : Exp) : Exp := .shl 32 (.shr 28 (L .vh v)) ⊞ L .va v
def when (c : Cnd) (s : Stmt) : Stmt := .ite c s .skip

def border : Nat := 2 ^ 24

/-- Cells of `st` for a pair that must be equal first; the stack ends below. -/
def gap : Nat := 2 ^ 31

/-- Cell of `sl`, above every slot: evaluations and typings that were not looked up, since the last `reset`. -/
def missed : Nat := 2 ^ 31

/-- Cell of `sl`, above every slot: the last row of the hash tables. -/
def lastRow : Nat := 2 ^ 31 + 1

def noPair : Stmt := .store .st #gap #0

def fnE (w : Exp) : Exp := .low 31 (.shr 31 w)
def argE (w : Exp) : Exp := .low 31 w
def idxE (w : Exp) : Exp := .low 31 (.shr 27 w)
def listE (w : Exp) : Exp := .low 27 w

def cell (s v : Exp) : Exp := .shl 32 s ⊞ v
def scopeOf (F : Exp) : Exp := .shr 32 (L .cx (F ⊟ #1))
def k1 : Nat := 0x9e3779b97f4a7c15
def wideE (m : Exp) : Cnd := .not (.low 1 (.shr 30 m) ≐ #0)
def reads0 (m : Exp) : Cnd := .not (.low 1 m ≐ #0)
def rangeE (m : Exp) : Exp := .low 16 (.shr 14 m)
def lenE (m : Exp) : Exp := .shr 6 (rangeE m) ⊞ #1
def chunksE (m : Exp) : Exp := .shr 9 (rangeE m) ⊞ #1

/-- Row of a hash table for the key `h`. -/
def hashRow (h : Exp) : Exp := .and (.shr 47 (.mul h #k1)) (L .sl #lastRow)

def countS : Stmt := .store .sl #missed (L .sl #missed ⊞ #1)

/-- Work repeats: it is above `2 ^ r` times the number of values made. -/
def busy (r : Nat) : Cnd := .shl r (C 0) ⊞ #(2 ^ 12) ≺ L .sl #missed

/-- The hash tables start with `2 ^ 13` rows, which fit in the second cache, and grow with the table of values where work repeats. -/
def growS : Stmt := when (busy 1) (.store .sl #lastRow (.or (.shr 4 (C 5)) #(2 ^ 13 - 1)))

/-- The open term `t` gets a value of its own that keeps its result. A lookup reads up to its range of variables, so a wide
term waits for `2 ^ 4` misses for each: no growing file loses, as at `2 ^ 0`; from `2 ^ 6` on one does. -/
def nodal (r : Nat) (t : Exp) : Cnd := busy r ⋏ .not (.low 31 (L .mk t) ≐ #0) ⋏
  (.not (wideE (L .mk t)) ⋎ rangeE (L .mk t) ≺ #2000 ⋏ .shl 4 (rangeE (L .mk t)) ≺ L .sl #missed)

def makeP : Stmt := countS ;; .ite (&4 ≺ #(2 ^ 62) ⋏ .not (busy 2)) (.call 0 .evalapp [&0, &6, &1, &2, &3, &7])
  (.call 0 .miss [&0, &6, &1, &2, &3, &7])

def fetch (x w : Nat) (a f i s : Exp) : Stmt :=
  w ≔ L .nd a ;; .ite (.shr 58 &w ≐ #48) (x ≔ .low 32 (L .cx (f ⊟ #1 ⊟ idxE &w))) (.call x .eval [a, f, i, s])

/-- Locals: 0 term, 1 frame, 2 levels, 3 top; 4 node, 5 mask, 6 key, 7 memo row. -/
def evalP : Stmt :=
  4 ≔ L .nd &0 ;;
  .ite (.shr 58 &4 ≐ #48) (0 ≔ .low 32 (L .cx (&1 ⊟ #1 ⊟ idxE &4))) (
  5 ≔ L .mk &0 ;;
  .ite (wideE &5) (.call 6 .wlow [&0] ;; 6 ≔ .shr 32 (L .cx (&1 ⊟ #1 ⊟ &6))) (.ite (.low 30 &5 ≐ #0)
    (.ite (&5 ≺ #(2 ^ 31)) (6 ≔ C 4) (.call 6 .instkey [&2]))
    (6 ≔ .shr 32 (L .cx (&1 ⊟ #1 ⊟ .ctz (.low 30 &5))))) ;;
  7 ≔ hashRow (cell &0 &6) ;;
  .ite (L .ft &7 ≐ &0 ⋏ L .fk &7 ≐ &6) (0 ≔ L .fv &7) makeP)

def given (e : Exp) : Stmt := need (.not (C 2 ≺ e))

def remember (r : Nat) : Stmt :=
  given &1 ;; .store .ft &5 &0 ;; .store .fk &5 &1 ;; .store .fv &5 &r ;; 0 ≔ &r

/-- Locals: 0 term, 1 key, 2 frame, 3 levels, 4 top, 5 memo row; 6 node, 7 result, 8 value or levels, 9 part or scope,
10 11 parts, 12 frame, 13 top, 14 closure of the term, whose `m2` keeps the result. -/
def missP : Stmt :=
  6 ≔ L .nd &0 ;;
  .ite (.not (&6 ≺ #(2 ^ 62)) ⋏ &6 ≺ #(3 * 2 ^ 62)) (.call 7 .closure [.shr 62 &6 ⊞ #5, &0, &2, &3]) (
  .ite (.shr 58 &6 ≐ #50) (.call 8 .levels [listE &6, &3] ;; .call 7 .mkcapp [idxE &6, &8, C 3, #0]) (
    14 ≔ #0 ;; 7 ≔ #0 ;; when (nodal 2 &0) (.call 14 .closure [#6, &0, &2, &3] ;; 7 ≔ L .m2 &14) ;;
    when (&7 ≐ #0) (value ;; when (.not (&14 ≐ #0)) (.store .m2 &14 &7)))) ;;
  remember 7
where
  value : Stmt := .ite (&6 ≺ #(2 ^ 62)) (.call 7 .evalapp [&0, &1, &2, &3, &4, &5]) (.ite (.shr 58 &6 ≐ #51) letE
    (.call 7 .other [&0, &2, &3, &4]))
  letE : Stmt := 9 ≔ .mul (idxE &6) #3 ;;
    .ite (&0 ≺ #(2 ^ 30)) (10 ≔ L .lt (&9 ⊞ #1) ;; 11 ≔ L .lt (&9 ⊞ #2))
      (10 ≔ L .wt (&9 ⊞ #1) ;; 11 ≔ L .wt (&9 ⊞ #2)) ;;
    .ite (reads0 (L .mk &11)) (.call 8 .eval [&10, &2, &3, &4]) (8 ≔ #0) ;;
    need (&2 ≺ #(2 ^ 30) ⋏ (&2 ⊞ #1 ≺ #border ⋎ .not (&2 ≺ #border))) ;; .call 9 .scope [scopeOf &2, &8] ;; .store .cx &2 (cell &9 &8) ;;
    12 ≔ &2 ⊞ #1 ;; 13 ≔ &4 ;; when (&4 ≺ &12) (13 ≔ &12) ;;
    .call 7 .eval [&11, &12, &3, &13]

def scopeP : Stmt :=
  2 ≔ hashRow (cell &0 &1) ;;
  .ite (L .sp &2 ≐ &0 ⋏ L .sv &2 ≐ &1) (0 ≔ L .ss &2)
    add
where
  add : Stmt := 3 ≔ C 2 ⊞ #1 ;; need (&3 ≺ #(2 ^ 32) ⋏ &0 ≺ &3) ;; .store .gl #2 &3 ;; .store .sp &2 &0 ;;
    .store .sv &2 &1 ;; .store .ss &2 &3 ;; 0 ≔ &3

/-- The terms of a declaration have numbers in a row, so up to `2 ^ 23` of them do not meet. -/
def setRows : Nat := 2 ^ 23

/-- Word `j` of the set at `a`, which lists the places of its chunks of 8 words, `0` for an empty chunk. -/
def readWord (a : Nat) (j : Exp) (r : Nat) : Stmt :=
  r ≔ L .xw (&a ⊞ .shr 3 j) ;; when (.not (&r ≐ #0)) (r ≔ L .xw (&r ⊞ .low 3 j))

def wordOf (x a : Nat) (j : Exp) (r : Nat) : Stmt :=
  .ite (wideE (L .mk &x)) (.ite (j ≺ lenE (L .mk &x)) (readWord a j r) (r ≔ #0))
    (.ite (j ≐ #0) (r ≔ .low 30 (L .mk &x)) (r ≔ #0))

def placeIn (x a : Nat) (c : Exp) (r : Nat) : Stmt :=
  .ite (wideE (L .mk &x) ⋏ c ≺ chunksE (L .mk &x)) (r ≔ L .xw (&a ⊞ c)) (r ≔ #0)

/-- Locals: 0 term, 1 row, 2 node, 3 number of chunks, 4 5 6 parts, 7 whether the last is under a binder, 8 9 10 their sets,
11 set, 12 chunk, 13 end, 14 word of the chunk, 15 union of its words, 16 its place, 17 18 19 places in the parts, 20 word, 21 22 its parts, 23 its number, 24 the near row. -/
def wsetP : Stmt :=
  .ite (.not (wideE (L .mk &0))) (0 ≔ #0) (row ;;
  .ite (L .xt &1 ≐ &0 ⋏ L .xk &1 ≐ C 4) (0 ≔ L .xs &1) (
  2 ≔ L .nd &0 ;; 3 ≔ chunksE (L .mk &0) ;; .ite bvar .skip (parts ;; sets) ;;
  11 ≔ #0 ;; when (L .xk #setRows ≐ C 4) (11 ≔ L .xs #setRows) ;; 13 ≔ &11 ⊞ &3 ;; need (&13 ⊞ .shl 3 &3 ≺ #(2 ^ 28)) ;;
  12 ≔ #0 ;; .loop (&12 ≺ &3) (chunk ;; .store .xw (&11 ⊞ &12) &16 ;; 12 ≔ &12 ⊞ #1) ;;
  .store .xk #setRows (C 4) ;; .store .xs #setRows &13 ;;
  .store .xt &1 &0 ;; .store .xk &1 (C 4) ;; .store .xs &1 &11 ;; 0 ≔ &11))
where
  /-- Stored terms lie far apart, so one takes a row among the last 2^16, near the others, unless another term of this epoch has it. -/
  row : Stmt := 1 ≔ .low 23 &0 ;; when (&0 ≺ #(2 ^ 30)) (24 ≔ #(setRows - 2 ^ 16) ⊞ .low 16 &0 ;;
    when (L .xt &24 ≐ &0 ⋎ .not (L .xk &24 ≐ C 4)) (1 ≔ &24))
  bvar : Cnd := .shr 58 &2 ≐ #48
  parts : Stmt := 7 ≔ #0 ;;
    .ite (&2 ≺ #(2 ^ 62)) (4 ≔ fnE &2 ;; 5 ≔ argE &2) (
    .ite (&2 ≺ #(3 * 2 ^ 62)) (4 ≔ fnE &2 ;; 5 ≔ fnE &2 ;; 6 ≔ argE &2 ;; 7 ≔ #1) (
    14 ≔ .mul (idxE &2) #3 ;;
    .ite (.shr 58 &2 ≐ #51) (7 ≔ #1 ;; .ite (&0 ≺ #(2 ^ 30))
        (4 ≔ L .lt (&14 ⊞ #0) ;; 5 ≔ L .lt (&14 ⊞ #1) ;; 6 ≔ L .lt (&14 ⊞ #2))
        (4 ≔ L .wt (&14 ⊞ #0) ;; 5 ≔ L .wt (&14 ⊞ #1) ;; 6 ≔ L .wt (&14 ⊞ #2)))
      (need (.shr 58 &2 ≐ #52) ;;
        .ite (&0 ≺ #(2 ^ 30)) (4 ≔ L .jt (&14 ⊞ #2)) (4 ≔ L .jw (&14 ⊞ #2)) ;; 5 ≔ &4)))
  sets : Stmt := .call 8 .wset [&4] ;; .call 9 .wset [&5] ;; when (&7 ≐ #1) (.call 10 .wset [&6])
  word : Stmt := .ite bvar
    (20 ≔ #0 ;; when (.shr 6 (idxE &2) ≐ &23) (20 ≔ .shlv #1 (.low 6 (idxE &2))))
    (wordOf 4 8 &23 20 ;; wordOf 5 9 &23 21 ;; 20 ≔ .or &20 &21 ;;
      when (&7 ≐ #1) (wordOf 6 10 &23 21 ;; wordOf 6 10 (&23 ⊞ #1) 22 ;;
        20 ≔ .or &20 (.or (.shr 1 &21) (.shl 63 &22))))
  fill : Stmt := 14 ≔ #0 ;; 15 ≔ #0 ;;
    .loop (&14 ≺ #8) (23 ≔ .shl 3 &12 ⊞ &14 ;; word ;; .store .xw (&13 ⊞ &14) &20 ;; 15 ≔ .or &15 &20 ;; 14 ≔ &14 ⊞ #1) ;;
    16 ≔ #0 ;; when (.not (&15 ≐ #0)) (16 ≔ &13 ;; 13 ≔ &13 ⊞ #8)
  whole : Cnd := .not (&12 ≐ #0) ⋎ wideE (L .mk &4) ⋏ wideE (L .mk &5) ⋏ (.not (&7 ≐ #1) ⋎ wideE (L .mk &6))
  places : Stmt := placeIn 4 8 &12 16 ;; placeIn 5 9 &12 17 ;; 18 ≔ #0 ;; 19 ≔ #0 ;;
    when (&7 ≐ #1) (placeIn 6 10 &12 18 ;; placeIn 6 10 (&12 ⊞ #1) 19)
  one : Cnd := &18 ≐ #0 ⋏ &19 ≐ #0 ⋏ (&16 ≐ #0 ⋎ &17 ≐ #0 ⋎ &16 ≐ &17)
  chunk : Stmt := .ite bvar fill (places ;; .ite (whole ⋏ one) (when (&16 ≐ #0) (16 ≔ &17)) fill)

def wlowP : Stmt :=
  .call 1 .wset [&0] ;; 2 ≔ lenE (L .mk &0) ;; 3 ≔ #0 ;; readWord 1 &3 4 ;;
  .loop (&4 ≐ #0 ⋏ &3 ⊞ #1 ≺ &2) (3 ≔ &3 ⊞ #1 ;; readWord 1 &3 4) ;;
  .ite (&4 ≐ #0) (0 ≔ #0) (0 ≔ .shl 6 &3 ⊞ .ctz &4)

def eachBit (x : Nat) (s : Stmt) : Stmt := .loop (.not (&x ≐ #0)) (s ;; x ≔ .drop &x)

def eachWord (a n j b x : Nat) (s : Stmt) : Stmt :=
  j ≔ #0 ;; .loop (&j ≺ &n) (readWord a &j x ;; b ≔ .shl 6 &j ;; eachBit x s ;; j ≔ &j ⊞ #1)

def closureP : Stmt :=
  4 ≔ L .mk &1 ;; 6 ≔ #0 ;; 7 ≔ C 3 ;;
  .ite (wideE &4) (.call 8 .wset [&1] ;; 9 ≔ lenE &4 ;; eachWord 8 9 10 11 5 (put (&11 ⊞ .ctz &5)) ;; need (&6 ≺ #4096))
    (5 ≔ .low 30 &4 ;; eachBit 5 (put (.ctz &5))) ;;
  when (&4 ≺ #(2 ^ 31)) (3 ≔ #1) ;;
  .call 0 .intern [.shl 28 &0 ⊞ .shl 16 &6, &1, &3, &7, &6]
where
  put (i : Exp) : Stmt := .store .st (&7 ⊞ &6) (.low 32 (L .cx (&2 ⊟ #1 ⊟ i))) ;; 6 ≔ &6 ⊞ #1

def ifArg (n c i : Exp) (x : Nat) : Stmt := .ite (n ≐ #1) (x ≔ c) (x ≔ L .av (c ⊞ i))

def enterP : Stmt :=
  2 ≔ L .va &0 ;; 3 ≔ L .mk &2 ;; 4 ≔ L .vm &0 ;;
  numbers ;;
  .ite (wideE &3)
    (.call 12 .wset [&2] ;; 13 ≔ lenE &3 ;; 6 ≔ &1 ⊞ #1 ⊞ rangeE &3 ;; start ;;
      eachWord 12 13 14 15 5 (put (&15 ⊞ .ctz &5)))
    (5 ≔ .low 30 &3 ;; 6 ≔ &1 ⊞ #30 ;; start ;; eachBit 5 (put (.ctz &5))) ;; 0 ≔ &6
where
  numbers : Stmt := .ite (C 4 ≺ &4) .skip (5 ≔ #32 ;; when (wideE &3) (5 ≔ #32 ⊞ rangeE &3) ;; 4 ≔ C 2 ⊞ #1 ;;
    need (&4 ⊞ &5 ≺ #(2 ^ 32)) ;; .store .gl #2 (C 2 ⊞ &5) ;; .store .vm &0 &4)
  start : Stmt := need (&6 ≺ #(2 ^ 30)) ;; .store .cx (&6 ⊟ #1) (cell &4 #0) ;;
    7 ≔ #0 ;; 8 ≔ .low 12 (.shr 16 (L .vh &0)) ;; 9 ≔ L .vc &0
  put (i : Exp) : Stmt := 11 ≔ i ;; ifArg &8 &9 &7 10 ;; .store .cx (&6 ⊟ #1 ⊟ &11) (cell (&4 ⊞ &11) &10) ;;
    7 ≔ &7 ⊞ #1

def mix (h x : Exp) : Exp := .mul (.xor h x) #k1
def fold (r : Nat) : Stmt := r ≔ .xor &r (.shr 32 &r)
/-- Where the search for the hash `h` starts, before it is reduced to the size of the table. -/
def slot (h : Exp) : Exp := .shr 34 h
def nextSlot (r : Nat) : Stmt := need (&r ≺ #(2 ^ 31 - 1)) ;; r ≔ &r ⊞ #1

/-- Arguments are hashed two at a time. -/
def internP : Stmt :=
  6 ≔ mix (cell &1 &2) (.shr 16 &0) ;; 7 ≔ &3 ;; 5 ≔ &4 ;;
  .loop (#1 ≺ &5) (fold 6 ;; 6 ≔ mix &6 (cell (L .st &7) (L .st (&7 ⊞ #1))) ;; 7 ≔ &7 ⊞ #2 ;; 5 ≔ &5 ⊟ #2) ;;
  when (&5 ≐ #1) (fold 6 ;; 6 ≔ mix &6 (L .st &7)) ;;
  8 ≔ slot &6 ;; 10 ≔ #0 ;;
  .loop (&10 ≐ #0) (9 ≔ L .sl (.and &8 (C 5)) ;; .ite (&9 ≐ #0) add (
      when (.shr 26 &9 ≐ .shr 58 &6) (12 ≔ .low 26 &9 ;;
        when (&12 ≺ C 0 ⋏ L .va &12 ≐ &1 ⋏ L .vb &12 ≐ &2 ⋏ .shr 16 (L .vh &12) ≐ .shr 16 &0) compare)) ;;
    when (&10 ≐ #0) (nextSlot 8)) ;;
  0 ≔ &10
where
  compare : Stmt := 13 ≔ L .vc &12 ;;
    .ite (&4 ≐ #1) (when (&13 ≐ L .st &3) (10 ≔ &12))
      (7 ≔ #0 ;; .loop (&7 ≺ &4 ⋏ L .av (&13 ⊞ &7) ≐ L .st (&3 ⊞ &7)) (7 ≔ &7 ⊞ #1) ;;
        when (.not (&7 ≺ &4)) (10 ≔ &12))
  bound (v : Nat) : Stmt := 9 ≔ .low 16 (L .vh &v) ;; when (&17 ≺ &9) (17 ≔ &9)
  add : Stmt := 16 ≔ #0 ;; 17 ≔ .low 16 &0 ;; fields ;; new
  fields : Stmt := .ite (&4 ≐ #1) (16 ≔ L .st &3 ;; bound 16) (when (#1 ≺ &4)
    (16 ≔ C 1 ;; need (&16 ⊞ &4 ≺ #(15 * 2 ^ 28)) ;; .store .gl #1 (&16 ⊞ &4) ;; 7 ≔ #0 ;;
      .loop (&7 ≺ &4) (15 ≔ L .st (&3 ⊞ &7) ;; .store .av (&16 ⊞ &7) &15 ;; bound 15 ;; 7 ≔ &7 ⊞ #1)))
  new : Stmt := 10 ≔ C 0 ;; .store .gl #0 (&10 ⊞ #1) ;; .store .vh &10 (.shl 16 (.shr 16 &0) ⊞ &17) ;;
    .store .va &10 &1 ;; .store .vb &10 &2 ;; .store .vc &10 &16 ;; clear .vm ;; clear .m2 ;; clear .m3 ;; clear .m4 ;;
    .store .sl (.and &8 (C 5)) (.shl 26 (.shr 58 &6) ⊞ &10) ;;
    .ite (C 5 ≺ #(2 ^ 21)) (more (.shr 1 (C 5))) (more (.shr 3 (.shl 3 (C 5) ⊟ C 5)))
  more (full : Exp) : Stmt := when (full ≺ C 0) (.call 9 .resize [])
  clear (c : Col) : Stmt := when (.not (L c &10 ≐ #0)) (.store c &10 #0)

def mkcappP : Stmt :=
  4 ≔ #0 ;; when (&0 ≐ C 6 ⋎ &0 ≐ C 7) (.call 4 .conlit [&0, &1, &2, &3]) ;;
  .ite (.not (&4 ≐ #0)) (0 ≔ &4) (
  need (&3 ≺ #4096) ;; proofs 5 &0 6 ;; 5 ≔ .low 48 &5 ;; blanks ;;
  .call 0 .intern [#(8 * 2 ^ 28) ⊞ .shl 16 &3, &0, &1, &2, &3])
where
  blanks : Stmt := eachBit 5 (6 ≔ .ctz &5 ;; when (&6 ≺ &3) (.store .st (&2 ⊞ &6) #1))
  proofs (r : Nat) (name : Exp) (t : Nat) : Stmt :=
    r ≔ L .pr (L .ci name) ;; when (&r ≐ #0) (.call t .marks [name] ;; r ≔ L .pr (L .ci name))

def binds (g p k i v s : Nat) : Stmt :=
  i ≔ #0 ;; .loop (&i ≺ &k)
    (v ≔ L .st (&p ⊞ &i) ;; .call s .scope [scopeOf &g, &v] ;; .store .cx &g (cell &s &v) ;;
      g ≔ &g ⊞ #1 ;; i ≔ &i ⊞ #1)

def isLam (y : Exp) : Cnd := .shr 62 (L .nd y) ≐ #1

/-- Locals: 0 function, 1 argument base, 2 count, 3 top. -/
def applyP : Stmt :=
  .loop (.not (&2 ≐ #0) ⋏ .not (&0 ≐ #1))
    (4 ≔ L .vh &0 ;; 5 ≔ .shr 28 &4 ;; .ite (&5 ≐ #6) beta (
      need (&2 ≺ #4096) ;; .ite (&5 ≐ #8 ⋎ &5 ≐ #9) more (
      need (&5 ≐ #5 ⋎ &5 ≐ #10) ;;
      .call 0 .intern [#(9 * 2 ^ 28) ⊞ .shl 16 &2 ⊞ .low 16 &4, &0, #0, &1, &2]) ;; 2 ≔ #0))
where
  beta : Stmt :=
    6 ≔ L .va &0 ;; 7 ≔ L .vb &0 ;; .call 8 .enter [&0, &3] ;; 9 ≔ #0 ;;
    .loop (&9 ≺ &2 ⋏ isLam &6) (6 ≔ argE (L .nd &6) ;; 9 ≔ &9 ⊞ #1) ;;
    need (&8 ⊞ &9 ≺ #(2 ^ 31)) ;; binds 8 1 9 10 11 12 ;;
    1 ≔ &1 ⊞ &9 ;; 2 ≔ &2 ⊟ &9 ;; .call 0 .eval [&6, &8, &7, &8]
  more : Stmt :=
    13 ≔ .low 12 (.shr 16 &4) ;; need (&13 ⊞ &2 ≺ #4096) ;; 14 ≔ C 3 ;; 15 ≔ L .vc &0 ;; 10 ≔ #0 ;;
    .loop (&10 ≺ &13) (ifArg &13 &15 &10 11 ;; .store .st (&14 ⊞ &10) &11 ;; 10 ≔ &10 ⊞ #1) ;;
    10 ≔ #0 ;;
    .loop (&10 ≺ &2) (.store .st (&14 ⊞ &13 ⊞ &10) (L .st (&1 ⊞ &10)) ;; 10 ≔ &10 ⊞ #1) ;;
    2 ≔ &13 ⊞ &2 ;; 6 ≔ L .va &0 ;;
    .ite (&5 ≐ #8) (.call 0 .mkcapp [&6, L .vb &0, &14, &2])
      (.call 0 .intern [#(9 * 2 ^ 28) ⊞ .shl 16 &2 ⊞ .low 16 (L .vh &6), &6, #0, &14, &2])

/-- Locals: 0 term, 1 key, 2 frame, 3 levels, 4 top, 5 memo row. -/
def evalappP : Stmt :=
  6 ≔ C 3 ;; 7 ≔ #0 ;; 8 ≔ &0 ;; 9 ≔ L .nd &0 ;;
  .loop (&9 ≺ #(2 ^ 62)) (need (&7 ≺ #(2 ^ 30 - 2)) ;; down ;; when (&9 ≺ #(2 ^ 62)) down) ;;
  need (&6 ⊞ &7 ≺ #(2 ^ 31)) ;; .store .gl #3 (&6 ⊞ &7) ;; 10 ≔ #0 ;; 11 ≔ #0 ;;
  .ite (.shr 58 &9 ≐ #50)
    (12 ≔ idxE &9 ;; .call 13 .levels [listE &9, &3] ;; mkcappP.proofs 14 &12 21 ;; 10 ≔ .low 48 &14)
  (.ite (.shr 62 &9 ≐ #1)
    (.loop (&11 ≺ &7 ⋏ isLam &8) (8 ≔ argE (L .nd &8) ;;
      .ite (reads0 (L .mk &8) ⋎ .not (&11 ≺ #48)) .skip (10 ≔ &10 ⊞ .shlv #1 &11) ;; 11 ≔ &11 ⊞ #1))
    (.call 15 .eval [&8, &2, &3, &4])) ;;
  args ;; last ;; .store .gl #3 &6 ;; remember 15
where
  down : Stmt := 7 ≔ &7 ⊞ #1 ;; 8 ≔ fnE &9 ;; 9 ≔ L .nd &8
  args : Stmt := .ite (&10 ≐ #0) (argsBut #0) (argsBut &10)
  argsBut (blanks : Exp) : Stmt := 16 ≔ &7 ;; 17 ≔ &0 ;;
    .loop (.not (&16 ≐ #0)) (18 ≔ L .nd &17 ;; 16 ≔ &16 ⊟ #1 ;;
      .ite (&16 ≺ #48 ⋏ .not (.low 1 (.shrv blanks &16) ≐ #0)) (19 ≔ #0)
        (fetch 19 25 (argE &18) &2 &3 &4) ;;
      .store .st (&6 ⊞ &16) &19 ;; 17 ≔ fnE &18)
  last : Stmt := .ite (.shr 58 &9 ≐ #50) (.call 15 .mkcapp [&12, &13, &6, &7])
    (.ite (.shr 62 &9 ≐ #1)
      (20 ≔ &2 ;; need (&2 ⊞ &11 ≺ #(2 ^ 31) ⋏ (&2 ⊞ &11 ≺ #border ⋎ .not (&2 ≺ #border))) ;;
        binds 20 6 11 21 22 23 ;; 24 ≔ &4 ;; when (&4 ≺ &20) (24 ≔ &20) ;;
        .call 15 .eval [&8, &20, &3, &24] ;;
        when (&11 ≺ &7) (.call 15 .apply [&15, &6 ⊞ &11, &7 ⊟ &11, &4]))
      (.call 15 .apply [&15, &6, &7, &4]))

/-- Empties the slots, a multiple of 8. -/
def wipe (x : Nat) : Stmt :=
  x ≔ #0 ;; .loop (.not (.low 32 (C 5) ≺ &x)) (.store .sl &x #0 ;; .store .sl (&x ⊞ #1) #0 ;; .store .sl (&x ⊞ #2) #0 ;; .store .sl (&x ⊞ #3) #0 ;;
    .store .sl (&x ⊞ #4) #0 ;; .store .sl (&x ⊞ #5) #0 ;; .store .sl (&x ⊞ #6) #0 ;; .store .sl (&x ⊞ #7) #0 ;; x ≔ &x ⊞ #8)

def resetP : Stmt :=
  fewer ;; clear ;; anew
where
  fewer : Stmt := when (.not (C 5 ≺ #(2 ^ 16))) (.store .gl #5 #(2 ^ 16 - 1))
  clear : Stmt := .store .sl #lastRow #(2 ^ 13 - 1) ;; .store .sl #missed #0 ;; wipe 0
  anew : Stmt := 1 ≔ C 2 ⊞ #1 ;; need (&1 ≺ #(2 ^ 32)) ;; .store .gl #0 #2 ;; .store .gl #1 #0 ;; .store .gl #2 &1 ;;
    .store .gl #3 #0 ;; .store .gl #4 &1 ;; .store .gl #8 #0

/-- Doubles the table, from 2^20 slots on twice at once if that fits. `tight` halvings, once the workers' groups stand in `cu`, keep
the tables of several processes together as small as one. -/
def resizeP : Stmt :=
  0 ≔ C 5 ⊞ C 5 ⊞ #1 ;; 1 ≔ #(2 ^ 27) ;; .ite (L .cu #16385 ≐ #0) .skip (1 ≔ .shrv &1 (L .tx #tight)) ;; 2 ≔ &0 ⊞ &0 ⊞ #1 ;;
  .ite (&0 ≐ #(2 ^ 21 - 1) ⋏ &2 ≺ &1) (0 ≔ &2) .skip ;; grow
where
  grow : Stmt := must (&0 ≺ &1) #noRoom ;; need (.not (.shr 1 &0 ≺ C 0)) ;; .store .gl #5 &0 ;; fill
  fill : Stmt :=
    growS ;; wipe 1 ;; 1 ≔ #2 ;;
    .loop (&1 ≺ C 0) (2 ≔ L .vh &1 ;; 3 ≔ .low 12 (.shr 16 &2) ;; 7 ≔ L .vc &1 ;;
      4 ≔ mix (cell (L .va &1) (L .vb &1)) (.shr 16 &2) ;;
      .ite (&3 ≐ #1) (fold 4 ;; 4 ≔ mix &4 &7) (5 ≔ &7 ;; 6 ≔ &3 ;;
        .loop (#1 ≺ &6) (fold 4 ;; 4 ≔ mix &4 (cell (L .av &5) (L .av (&5 ⊞ #1))) ;; 5 ≔ &5 ⊞ #2 ;; 6 ≔ &6 ⊟ #2) ;;
        when (&6 ≐ #1) (fold 4 ;; 4 ≔ mix &4 (L .av &5))) ;;
      9 ≔ slot &4 ;; .loop (.not (L .sl (.and &9 &0) ≐ #0)) (nextSlot 9) ;;
      .store .sl (.and &9 &0) (.shl 26 (.shr 58 &4) ⊞ &1) ;; 1 ≔ &1 ⊞ #1)

def prog (X : Fn → Stmt) : Fn → Stmt
  | .eval => evalP | .miss => missP | .scope => scopeP | .closure => closureP | .enter => enterP
  | .intern => internP | .mkcapp => mkcappP | .apply => applyP | .evalapp => evalappP | .reset => resetP
  | .resize => resizeP | .wset => wsetP | .wlow => wlowP
  | f => X f

syntax "evloc" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| evloc $[$l]?) => `(tactic| evloc [] $[$l]?)
  | `(tactic| evloc [$hs,*] $[$l]?) => `(tactic| simp only [Exp.eval, Cnd.holds, set, args, List.getD_cons_zero,
      List.getD_cons_succ, List.getD_nil, List.map_cons, List.map_nil, Nat.reduceEqDiff, ite_true, ite_false,
      Nat.succ_ne_zero, $hs,*] $[$l]?)

variable {P : Fn → Stmt} {n : Nat} {m : Mem} {l : Loc} {Q : Mem → Loc → Prop}

theorem wp_need {c : Cnd} (h : c.holds m l → Q m l) : wp P (fun _ => True) n (need c) Q m l :=
  wp_ite (fun h' => wp_skip (h h')) fun _ => wp_refuse trivial

theorem wp_must {c : Cnd} {v : Exp} (h : c.holds m l → Q m l) : wp P (fun _ => True) n (must c v) Q m l :=
  wp_ite (fun hc => wp_skip (h hc)) fun _ => wp_seq (wp_store (wp_refuse trivial))

theorem wp_when {c : Cnd} {s : Stmt} (h1 : c.holds m l → wp P (fun _ => True) n s Q m l)
    (h2 : ¬ c.holds m l → Q m l) : wp P (fun _ => True) n (when c s) Q m l :=
  wp_ite h1 fun h => wp_skip (h2 h)

theorem rd_wr (m : Mem) (c c' : Col) (i v j : Nat) : rd (wr m c i v) c' j =
    if c' = c ∧ j % 2 ^ 32 = i % 2 ^ 32 then v % c.size else rd m c' j := by
  unfold rd wr; split <;> simp_all

end Soulgem.R
