module

public import Soulgem.Checker.Evaluate.Evaluator
public import Soulgem.Theory.Truth.Words
public import Soulgem.Theory.Gate.Table
public import Soulgem.Statement.TrueLine

/-! The program that writes the report. Column `ou` holds the text. Cells of `rp`: 0 length of the text, 1 next free
type, from 3 on the types `a → b`, `a` in the low half, from 2^31 on the tables below. A type is 1 `Prop`, 2 `Nat`
or such a cell; 0 is none. Column `rs` holds two cells for each binder: its type, or 0 at an arrow, and its number. -/

@[expose] public section

namespace Soulgem.Report

open R

/-- The bytes of a word of at most 8 letters, the first one lowest. -/
def pack : List Char → Nat
  | [] => 0
  | c :: s => c.toNat + 256 * pack s

/-- The text is cut at this length. -/
def CUT : Nat := 2 ^ 31 - 1

abbrev pos : Exp := L .rp #0
def fits : Cnd := pos ≺ #CUT
def say (s : String) : Stmt := .call 15 .say [#(pack s.toList)]
def num (e : Exp) : Stmt := .call 15 .digit [e, #1]

def sayP : Stmt := .loop (.not (&0 ≐ #0)) (when fits (1 ≔ pos ;; .store .ou &1 &0 ;; .store .rp #0 (&1 ⊞ #1)) ;; 0 ≔ .shr 8 &0)

/-- The digits of `&0 / &1`; the result is `&0 % &1`. -/
def digitP : Stmt :=
  need (&1 ≺ #(2 ^ 60)) ;; when (.not (&0 ≺ .mul #10 &1)) (.call 0 .digit [&0, .mul #10 &1]) ;;
  2 ≔ #48 ;; .loop (.not (&0 ≺ &1)) (0 ≔ &0 ⊟ &1 ;; 2 ≔ &2 ⊞ #1) ;; .call 15 .say [&2]

def visible (c : Exp) : Cnd := .not (c ≺ #33) ⋏ c ≺ #127 ⋏ .not (c ≐ #35) ⋏ .not (c ≐ #37) ⋏ .not (c ≐ #46)
def hexE (x : Nat) (d : Exp) : Stmt := .ite (d ≺ #10) (x ≔ d ⊞ #48) (x ≔ d ⊞ #55)

def nameCell (k : Nat) : Exp := L .nm (.shl 2 &0 ⊞ #k)
def spellP : Stmt :=
  when (.not (nameCell 0 ≐ #0)) (.call 15 .spell [nameCell 1] ;;
    .ite (nameCell 0 ≐ #1) (say "." ;; 1 ≔ nameCell 2 ;; 2 ≔ #0 ;; .loop (&2 ≺ nameCell 3) (
        3 ≔ L .nb (&1 ⊞ &2) ;; .ite (visible &3) (.call 15 .say [&3])
          (hexE 4 (.shr 4 &3) ;; hexE 5 (.low 4 &3) ;; say "%" ;; .call 15 .say [&4] ;; .call 15 .say [&5]) ;; 2 ≔ &2 ⊞ #1))
      (say "#" ;; num (nameCell 2)))

/-! Conditions on the cell `w` of a term. -/

def isApp (w : Exp) : Cnd := w ≺ #(2 ^ 62)
def isLam (w : Exp) : Cnd := .shr 62 w ≐ #1
def isPi (w : Exp) : Cnd := .shr 62 w ≐ #2
def isVar (w : Exp) : Cnd := .shr 58 w ≐ #48
def isProp (w : Exp) : Cnd := .shr 58 w ≐ #49 ⋏ idxE w ≐ C 135
/-- The constant `i` of `ownNames`; `one`: at level 1. -/
def isOwn (i : Nat) (one : Bool) (w : Exp) : Cnd :=
  .shr 58 w ≐ #50 ⋏ idxE w ≐ C (128 + i) ⋏ listE w ≐ if one then C 134 else #0
def ownNames : List Name := [`Nat, `Nat.zero, `Nat.succ, `Nat.rec, `False, `Eq]

/-- The type `a → b`, at one place while the table of 2^20 cells remembers it. -/
def pair (x : Nat) (a b : Exp) : Stmt :=
  need (L .rp #1 ≺ #(2 ^ 31)) ;; 14 ≔ a ⊞ .shl 32 b ;; 15 ≔ #(2 ^ 31) ⊞ .shr 44 (.mul &14 #k1) ;;
  .ite (#2 ≺ L .rp &15 ⋏ L .rp &15 ≺ L .rp #1 ⋏ L .rp (L .rp &15) ≐ &14) (x ≔ L .rp &15) (
    .store .rp &15 (L .rp #1) ;; .store .rp (L .rp #1) &14 ;; .store .rp #1 (L .rp #1 ⊞ #1) ;; x ≔ L .rp &15)

/-- Writes the type that the term `&0` spells. -/
def typP : Stmt :=
  1 ≔ L .nd &0 ;; 0 ≔ #0 ;; when fits (
    .ite (isProp &1) (say "Prop " ;; 0 ≔ #1) (.ite (isOwn 0 false &1) (say "Nat " ;; 0 ≔ #2) (when (isPi &1) (
      say "( " ;; .call 2 .typ [fnE &1] ;; when (.not (&2 ≐ #0)) (
      say "-> " ;; .call 3 .typ [argE &1] ;; when (.not (&3 ≐ #0)) (say ") " ;; pair 0 &2 &3))))))

def truth (c : Cnd) : Stmt := .ite c (0 ≔ #1) (0 ≔ #0)

/-- Whether the term `&0` spells the type `&1`. -/
def fitsP : Stmt :=
  2 ≔ L .nd &0 ;; .ite (&1 ≐ #1) (truth (isProp &2)) (.ite (&1 ≐ #2) (truth (isOwn 0 false &2)) (
    .ite (isPi &2) (3 ≔ L .rp &1 ;; .call 4 .fits [fnE &2, .low 32 &3] ;;
      .ite (&4 ≐ #1) (.call 0 .fits [argE &2, .shr 32 &3]) (0 ≔ #0)) (0 ≔ #0)))

/-- Whether the types `&0` and `&1` are equal. -/
def sameP : Stmt :=
  .ite (&0 ≐ &1) (0 ≔ #1) (.ite (#2 ≺ &0 ⋏ #2 ≺ &1) (2 ≔ L .rp &0 ;; 3 ≔ L .rp &1 ;; .call 4 .same [.low 32 &2, .low 32 &3] ;;
    .ite (&4 ≐ #1) (.call 0 .same [.shr 32 &2, .shr 32 &3]) (0 ≔ #0)) (0 ≔ #0))

/-- The words, and what each abbreviates. -/
def ops : List (Tree × Word) :=
  let f {a : Ty} (o : Op a) : Tree × Word := ((o.core (Γ := [])).enc id, o.word)
  [f .add, f .sub, f .mul, f .div, f .mod, f .pow, f .gcd, f .le, f .lt, f .dvd, f .and, f .or, f .prime]

/-- Goes on with `s` if the term `&x` is the tree; a tree of `known` is left to a call. -/
def _root_.Soulgem.Tree.code (known : List Tree) (t : Tree) (x : Nat) (s : Stmt) : Stmt :=
  if t ∈ known then .call (x + 1) .isword [&x, #(known.idxOf t)] ;; when (&(x + 1) ≐ #1) s else
  match t with
  | .app f a => when (isApp (L .nd &x)) (x + 1 ≔ fnE (L .nd &x) ;; f.code known (x + 1) (x + 1 ≔ argE (L .nd &x) ;; a.code known (x + 1) s))
  | .lam f a => when (isLam (L .nd &x)) (x + 1 ≔ fnE (L .nd &x) ;; f.code known (x + 1) (x + 1 ≔ argE (L .nd &x) ;; a.code known (x + 1) s))
  | .pi f a => when (isPi (L .nd &x)) (x + 1 ≔ fnE (L .nd &x) ;; f.code known (x + 1) (x + 1 ≔ argE (L .nd &x) ;; a.code known (x + 1) s))
  | .bvar i => when (isVar (L .nd &x) ⋏ idxE (L .nd &x) ≐ #i) s
  | .sort .zero => when (isProp (L .nd &x)) s
  | .const c us => when (isOwn (ownNames.idxOf c) (us == [.succ .zero]) (L .nd &x)) s
  | _ => .skip

/-- Whether the term `&0` is what word `&1` abbreviates. -/
def iswordP : Stmt := 2 ≔ &0 ;; 0 ≔ #0 ;; go 0 (ops.map (·.1))
where
  go (i : Nat) : List Tree → Stmt
    | [] => .skip
    | t :: l => .ite (&1 ≐ #i) (t.code ((ops.map (·.1)).take i) 2 (0 ≔ #1)) (go (i + 1) l)

/-- Writes the term `&0` below `&1` binders, `&2` of them with a name; the result is its type, or 0. `&3`: 0 a term without
brackets, 1 an operand, 2 an operand that is no numeral. -/
def tellP : Stmt :=
  4 ≔ L .nd &0 ;; 5 ≔ #0 ;; when fits (.ite (isApp &4) app (.ite (isLam &4) lam (.ite (isPi &4) all leaf))) ;; 0 ≔ &5
where
  sub (x : Nat) (e : Exp) : Stmt := .call x .tell [e, &1, &2, #1]
  put (x : Nat) : Stmt := .call 15 .say [&x]
  known (x : Nat) (s : Stmt) : Stmt := when (.not (&x ≐ #0)) s
  opens : Stmt := known 3 (say "( ")
  closes : Stmt := known 3 (say ") ")
  leaf : Stmt :=
    .ite (isVar &4) (when (idxE &4 ≺ &1) (6 ≔ .shl 1 (&1 ⊟ #1 ⊟ idxE &4) ;; 7 ≔ L .rs &6 ;;
      known 7 (say "x" ;; num (L .rs (&6 ⊞ #1)) ;; say " " ;; 5 ≔ &7))) (
    .ite (isOwn 4 false &4) (say "False " ;; 5 ≔ #1) (
    when (isOwn 1 false &4 ⋏ .not (&3 ≐ #2)) (say "0 " ;; 5 ≔ #2)))
  /-- The word `&14`, a variable of the type `e`, which goes into 7. -/
  bind (e : Exp) : Stmt := opens ;; put 14 ;; num &2 ;; say " : " ;; .call 7 .typ [e]
  /-- The type of `e` goes into 8. -/
  body (e : Exp) (t n b : Exp) : Stmt := need (&1 ≺ #(2 ^ 30)) ;; .store .rs (.shl 1 &1) t ;; .store .rs (.shl 1 &1 ⊞ #1) &2 ;;
    .call 8 .tell [e, &1 ⊞ #1, n, b]
  lam : Stmt := 14 ≔ #(pack "fun x".toList) ;; bind (fnE &4) ;; known 7 (say "=> " ;; body (argE &4) &7 (&2 ⊞ #1) #0 ;;
    known 8 (closes ;; pair 5 &7 &8))
  /-- 13 becomes the last part of the type `&6` of a variable, which is `Prop` or `Nat` at every type and at no sentence. -/
  all : Stmt :=
    9 ≔ L .nd (fnE &4) ;; 10 ≔ L .nd (argE &9) ;; 11 ≔ L .nd (argE &4) ;; 13 ≔ #0 ;;
    .ite (isOwn 4 false &11) (
      when (isPi &9 ⋏ isPi &10 ⋏ isOwn 4 false (L .nd (argE &10))) (14 ≔ #(pack "exists x".toList) ;; 12 ≔ fnE &10 ;; 6 ≔ fnE &9 ;; 13 ≔ L .nd &6))
      (14 ≔ #(pack "forall x".toList) ;; 12 ≔ argE &4 ;; 6 ≔ fnE &4 ;; 13 ≔ &9) ;;
    .loop (isPi &13) (13 ≔ L .nd (argE &13)) ;;
    .ite (.not (isProp &13) ⋏ .not (isOwn 0 false &13)) (
    .ite (isOwn 4 false &11) (say "not " ;; sub 8 (fnE &4) ;; when (&8 ≐ #1) (5 ≔ #1)) (
      say "( " ;; sub 8 (fnE &4) ;; when (&8 ≐ #1) (say "-> " ;; body (argE &4) #0 &2 #1 ;; when (&8 ≐ #1) (say ") " ;; 5 ≔ #1)))) (
    bind &6 ;; known 7 (say ", " ;; body &12 &7 (&2 ⊞ #1) #0 ;; when (&8 ≐ #1) (closes ;; 5 ≔ #1)))
  app : Stmt :=
    6 ≔ fnE &4 ;; 7 ≔ L .nd &6 ;; 8 ≔ argE &4 ;;
    .ite (isOwn 2 false &7) succ (
    head ;; .ite (&9 ≐ #2) recursor (.ite (&9 ≐ #15) (say "prime " ;; sub 11 &8 ;; when (&11 ≐ #2) (5 ≔ #1)) two))
  /-- 9 becomes 0 at a plain application, 1 at an equation, 2 at a recursion, 3 + i at the word i. -/
  head : Stmt :=
    9 ≔ #0 ;; 10 ≔ &6 ;; when (isApp &7) (10 ≔ fnE &7) ;; 11 ≔ L .nd &10 ;;
    .ite (isLam &11) (11 ≔ #0 ;; 12 ≔ #0 ;; .loop (&12 ≐ #0 ⋏ &11 ≺ #13) (.call 12 .isword [&10, &11] ;; 11 ≔ &11 ⊞ #1) ;;
        when (&12 ≐ #1) (.ite (isApp &7) (when (&11 ≺ #13) (9 ≔ &11 ⊞ #2)) (when (&11 ≐ #13) (9 ≔ #15)))) (
      when (isApp &7 ⋏ isApp &11) (12 ≔ L .nd (fnE &11) ;; .ite (isOwn 5 true &12) (9 ≔ #1) (
        when (isApp &12 ⋏ isOwn 3 true (L .nd (fnE &12)) ⋏ isLam (L .nd (argE &12))) (9 ≔ #2))))
  succ : Stmt := 9 ≔ #1 ;; when (.not (&3 ≐ #2)) (10 ≔ &8 ;; .loop (isApp (L .nd &10) ⋏ isOwn 2 false (L .nd (fnE (L .nd &10))))
      (need (&9 ≺ #(2 ^ 32)) ;; 10 ≔ argE (L .nd &10) ;; 9 ≔ &9 ⊞ #1)) ;;
    .ite (.not (&3 ≐ #2) ⋏ isOwn 1 false (L .nd &10)) (num &9 ;; say " " ;; 5 ≔ #2) (
      say "( succ " ;; .call 10 .tell [&8, &1, &2, #2] ;; when (&10 ≐ #2) (say ") " ;; 5 ≔ #2))
  recursor : Stmt := say "( rec " ;; 13 ≔ L .nd (argE (L .nd (fnE &11))) ;; sub 10 (argE &11) ;; known 10 (sub 11 (argE &7) ;; when (#2 ≺ &11) (
    sub 12 &8 ;; when (&12 ≐ #2) (
    9 ≔ L .rp &11 ;; when (.low 32 &9 ≐ #2 ⋏ #2 ≺ .shr 32 &9 ⋏ isOwn 0 false (L .nd (fnE &13))) (
    9 ≔ L .rp (.shr 32 &9) ;; .call 14 .same [.low 32 &9, &10] ;; .call 12 .same [.shr 32 &9, &10] ;; .call 11 .fits [argE &13, &10] ;;
    when (&14 ≐ #1 ⋏ &12 ≐ #1 ⋏ &11 ≐ #1) (say ") " ;; 5 ≔ &10)))))
  between : Stmt := .ite (&9 ≐ #0) (14 ≔ #(pack "$ ".toList)) (
    .ite (&9 ≐ #1) (.ite (&12 ≐ #1) (14 ≔ #(pack "<-> ".toList)) (14 ≔ #(pack "= ".toList))) (words 3 ops)) ;; put 14
  words (i : Nat) : List (Tree × Word) → Stmt
    | [] => .skip
    | w :: l => .ite (&9 ≐ #i) (14 ≔ #(pack (w.2 ++ [' ']))) (words (i + 1) l)
  two : Stmt := say "( " ;; when (.not (&9 ≐ #0)) (6 ≔ argE &7) ;; sub 12 &6 ;; known 12 (between ;; sub 13 &8 ;; known 13 (say ") " ;;
    .ite (&9 ≐ #0) (when (#2 ≺ &12) (6 ≔ L .rp &12 ;; .call 14 .same [.low 32 &6, &13] ;; when (&14 ≐ #1) (5 ≔ .shr 32 &6))) (
    .ite (&9 ≐ #1) (.call 14 .same [&12, &13] ;; .call 11 .fits [argE &11, &12] ;; when (&14 ≐ #1 ⋏ &11 ≐ #1) (5 ≔ #1)) (
    when (&12 ≐ &13) (.ite (&9 ≺ #13) (when (&12 ≐ #2) (.ite (&9 ≺ #10) (5 ≔ #2) (5 ≔ #1))) (when (&12 ≐ #1) (5 ≔ #1)))))))

def SIZE : Nat := 2 ^ 31 + 2 ^ 28
def LEFT : Nat := 2 ^ 31 + 2 ^ 28 + 1

/-- The length of a word: a letter plus 127 has bit 7. -/
def letters (e : Exp) : Exp := .pop (.and (e ⊞ #0x7f7f7f7f7f7f7f7f) #0x8080808080808080)
def grow (e : Exp) : Stmt := .store .rp #SIZE (L .rp #SIZE ⊞ e)

/-- The program with a length in place of its text, 1 for a number; every term and type goes to `can`. -/
def _root_.Soulgem.R.Stmt.mute : Stmt → Stmt
  | .call _ .say es => grow (letters (es.headD #0))
  | .call _ .digit _ => grow #1
  | .call x .tell es => .call x .can es
  | .call x .typ es => .call x .can (es ++ [#0, #0, #3])
  | .call x .fits [e, a] => 20 ≔ L .rp #SIZE ;; .call x .can [e, #0, #0, #3] ;; .store .rp #SIZE &20 ;; .call x .same [&x, a]
  | .seq s t => .seq s.mute t.mute
  | .ite c s t => .ite c s.mute t.mute
  | .loop c s => .loop c s.mute
  | s => s

def TERMS : Nat := 2 ^ 31 + 2 ^ 28 + 2
def MASK : Nat := 2 ^ 31 + 2 ^ 28 + 3
def AROUND : Nat := 2 ^ 31 + 2 ^ 30
def KNOWN : Nat := 2 ^ 31 + 2 ^ 29

/-- The result of `tell`, or of `typ` if `&3` is 3, found without a text. A term is looked at once for each list of types of its
variables, or of all binders if it has one beyond 30. A place of `KNOWN` holds the term with that list, then the result with the
length. The table has `MASK` + 1 places, four for each of the `TERMS` it was given. `SIZE` is the length for the line so far, `LEFT`
the new terms that it may still look at. -/
def canP : Stmt :=
  16 ≔ L .rp #SIZE ;; .ite (.not (&16 ≺ #CUT ⋏ #0 ≺ L .rp #LEFT)) (0 ≔ #0) (
  4 ≔ #0 ;; when (.not (&1 ≐ #0)) (5 ≔ &1 ⊟ #1 ;; pair 4 (L .rp (#AROUND ⊞ &5)) (L .rs (.shl 1 &5)) ;; .store .rp (#AROUND ⊞ &1) &4) ;;
  6 ≔ .low 31 (L .mk &0) ;; when (&6 ≺ #(2 ^ 30)) (4 ≔ #0 ;; .loop (.not (&6 ≐ #0)) (
    pair 4 &4 (L .rs (.shl 1 (&1 ⊟ #1 ⊟ .ctz &6))) ;; 6 ≔ .drop &6)) ;;
  17 ≔ &0 ⊞ .shl 31 &4 ⊞ .shl 62 &3 ;; 18 ≔ .and (.shr 43 (.mul &17 #k1)) (L .rp #MASK) ;;
  19 ≔ #64 ;; .loop (.not (&19 ≐ #0) ⋏ .not (term ≐ #0) ⋏ .not (term ≐ &17)) (18 ≔ .and (&18 ⊞ #1) (L .rp #MASK) ;; 19 ≔ &19 ⊟ #1) ;;
  .ite (term ≐ &17) (.store .rp #SIZE (&16 ⊞ .shr 32 found) ;; 0 ≔ .low 32 found) (
  .store .rp #LEFT (L .rp #LEFT ⊟ #1) ;; .store .rp #TERMS (L .rp #TERMS ⊞ #4) ;;
  when (L .rp #MASK ≺ L .rp #TERMS ⋏ L .rp #MASK ≺ #(2 ^ 20)) (.store .rp #MASK (.shl 1 (L .rp #MASK) ⊞ #1)) ;;
  .store .rp slot &17 ;; .ite (&3 ≐ #3) typP.mute tellP.mute ;;
  .ite (L .rp #SIZE ≺ #CUT ⋏ #0 ≺ L .rp #LEFT) (.store .rp slot &17 ;; .store .rp (slot ⊞ #1) (&0 ⊞ .shl 32 (L .rp #SIZE ⊟ &16))) (.store .rp slot #0)))
where
  slot : Exp := #KNOWN ⊞ .shl 1 &18
  term : Exp := L .rp slot
  found : Exp := L .rp (slot ⊞ #1)

def named (e : Exp) : Cnd := .not (L .co (e ⊞ #1) ≐ #0)

/-- The result is the length of the text. In `&4` are the new terms that lines without a text may still look at. -/
def reportP : Stmt :=
  need (C 145 ≺ #(2 ^ 32)) ;; .store .rp #MASK #255 ;; .store .rp #0 #0 ;; .store .rp #1 #3 ;; 1 ≔ #0 ;; 4 ≔ #(2 ^ 24) ⊞ C 137 ;;
  0 ≔ #0 ;; .loop (&0 ≺ C 145) (when (named &0) (say "UNPROVED" ;; say " " ;; .call 15 .spell [L .gc (.shl 4 &0)] ;; say " ;\n" ;; 1 ≔ &1 ⊞ #1) ;; 0 ≔ &0 ⊞ #1) ;;
  0 ≔ #0 ;; .loop (&0 ≺ C 145) (when (.not (named &0) ⋏ L .ck (&0 ⊞ #1) ≐ #1 ⋏ L .gc (.shl 4 &0 ⊞ #6) ≺ #(2 ^ 31)) line ;; 0 ≔ &0 ⊞ #1) ;;
  say "ACCEPT " ;; num (C 137) ;; say " BYTES " ;; num &1 ;; say " LINES\n" ;; need fits ;; 0 ≔ pos
where
  line : Stmt := 2 ≔ pos ;; 5 ≔ #(2 ^ 12) ⊞ .shr 1 &4 ;; .store .rp #SIZE #0 ;; .store .rp #LEFT &5 ;;
    .call 3 .can [L .ct (&0 ⊞ #1), #0, #0, #0] ;; .store .rp #0 &2 ;; need (#2 ≺ L .rp #1) ;;
    .ite (&3 ≐ #1 ⋏ &2 ⊞ L .rp #SIZE ≺ #(CUT - 2 ^ 10)) print (5 ≔ &5 ⊟ L .rp #LEFT ;; .ite (&5 ≺ &4) (4 ≔ &4 ⊟ &5) (4 ≔ #0))
  print : Stmt := say "TRUE " ;; .call 3 .tell [L .ct (&0 ⊞ #1), #0, #0, #0] ;; say ";\n" ;; .ite (&3 ≐ #1 ⋏ fits) (1 ≔ &1 ⊞ #1) (.store .rp #0 &2)

end Soulgem.Report
