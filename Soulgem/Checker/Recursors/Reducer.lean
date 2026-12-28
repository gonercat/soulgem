module

public import Soulgem.Checker.Evaluate.Evaluator

/-! Reduction of values. A step builds the reduct from the cells of the stack; the value 0 is no step. -/

@[expose] public section

namespace Soulgem.R

/-- Rows of `rr`. Recursor: major premise plus 1, arguments before the indices, first rule, tag (1 + 4 * type for eta, 2 + 4 *
type of the major premise for K). Type of one constructor: 0, constructor plus 1, parameters, 2 * (fields + 1) for a structure
plus 1 if every field projects. Constructor: 0, 0, index, 2 * arguments + 1. Definition: last cell 1 unfolds, 2 projection.
`ru`: recursor, constructor, fields, right side plus 1; then for K: 0, constructor type, type name, parameters. -/
def rowE (a : Exp) : Exp := .shl 2 (L .ci a)
def rkindE (v : Exp) : Exp := .shr 28 (L .vh v)
def rcntE (v : Exp) : Exp := .low 12 (.shr 16 (L .vh v))

def fill (o : Exp) (n i x : Nat) (s : Stmt) : Stmt :=
  i ≔ #0 ;; .loop (&i ≺ &n) (s ;; .store .st (o ⊞ &i) &x ;; i ≔ &i ⊞ #1)

def fireP : Stmt :=
  need (&0 ≺ #(2 ^ 31) ⋏ &4 ≺ #(2 ^ 30) ⋏ &5 ≺ #(2 ^ 30)) ;;
  .call 6 .conty [&0, &1] ;; .call 7 .instkey [&6] ;; .store .cx &5 (cell &7 #0) ;; 8 ≔ &5 ⊞ #1 ;; 9 ≔ #0 ;;
  .loop (&9 ≺ &4 ⋏ isLam &2) (2 ≔ argE (L .nd &2) ;; 9 ≔ &9 ⊞ #1) ;;
  binds 8 3 9 10 11 12 ;; .call 13 .eval [&2, &8, &6, &8] ;; .call 0 .apply [&13, &3 ⊞ &9, &4 ⊟ &9, &5]

def unfoldP : Stmt :=
  5 ≔ L .ci &0 ;; 6 ≔ L .cp &5 ;;
  .ite (L .ck &5 ≐ #4 ⋏ .not (&6 ≐ #0)) (6 ≔ &6 ⊟ #1 ;; 7 ≔ #0 ;; when (L .rr (.shl 2 &5 ⊞ #3) ≐ #2) direct ;;
    .ite (&7 ≐ #0) (.call 0 .fire [&0, &1, &6, &2, &3, &4]) (0 ≔ &7)) (0 ≔ #0)
where
  direct : Stmt :=
    8 ≔ &6 ;; (9 ≔ #0 ;; .loop (&9 ≺ &3 ⋏ isLam &8) (8 ≔ argE (L .nd &8) ;; 9 ≔ &9 ⊞ #1)) ;;
    10 ≔ .mul (idxE (L .nd &8)) #3 ;;
    when (.shr 58 (L .nd &8) ≐ #52 ⋏ &8 ≺ #(2 ^ 30) ⋏ L .nd (L .jt (&10 ⊞ #2)) ≐ #(48 * 2 ^ 58) ⋏ .not (&9 ≐ #0)) (
      .call 7 .field [L .jt &10, L .jt (&10 ⊞ #1), L .st (&2 ⊞ &9 ⊟ #1), &4, #1] ;;
      when (.not (&7 ≐ #0)) (.call 7 .apply [&7, &2 ⊞ &9, &3 ⊟ &9, &4]))

def iotaP : Stmt :=
  5 ≔ rowE &0 ;; 6 ≔ L .rr &5 ;;
  .ite (&6 ≐ #0 ⋎ &3 ≺ &6) (0 ≔ #0) (
  10 ≔ L .rr (&5 ⊞ #1) ;; 8 ≔ L .rr (&5 ⊞ #2) ;; 11 ≔ L .rr (&5 ⊞ #3) ;; 9 ≔ #0 ;; 13 ≔ #1 ;;
  .ite (.low 2 &11 ≐ #2) (7 ≔ #1 ;; .call 13 .krule [&0, &1, &2, &6, .shr 2 &11, &8, &4]) find ;;
  .ite (&13 ≐ #0) (0 ≔ #0) (put fields))
where
  put (fields : Stmt) : Stmt :=
    17 ≔ &3 ⊟ &6 ;; 18 ≔ L .ru (.shl 2 &8 ⊞ #3) ;; 12 ≔ C 3 ;; 22 ≔ &10 ⊞ &9 ⊞ &17 ;;
    need (&9 ≺ #(2 ^ 30) ⋏ &12 ⊞ &22 ≺ #(2 ^ 31)) ;; .store .gl #3 (&12 ⊞ &22) ;;
    before ;; fields ;; rest ;;
    .ite (&18 ≐ #0) (.call 0 .apply [L .st (&2 ⊞ #3), &12 ⊞ &10, &9 ⊞ &17, &4])
      (.call 0 .fire [&0, &1, &18 ⊟ #1, &12, &22, &4]) ;;
    .store .gl #3 &12
  find : Stmt :=
    7 ≔ L .st (&2 ⊞ &6 ⊟ #1) ;; .ite (.low 2 &11 ≐ #1) (.call 7 .cheap [&7, #0, &4]) (.call 7 .whnf [&7, &4]) ;;
    when (rkindE &7 ≐ #2) (.call 7 .natcon [&7]) ;;
    14 ≔ &8 ⊞ L .rr (rowE (L .va &7) ⊞ #2) ;; 9 ≔ L .ru (.shl 2 &14 ⊞ #2) ;;
    .ite (rkindE &7 ≐ #8 ⋏ L .ru (.shl 2 &14) ≐ &0 ⋏ L .ru (.shl 2 &14 ⊞ #1) ≐ L .va &7 ⋏ .not (rcntE &7 ≺ &9) ⋏
        rcntE &7 ≐ .shr 1 (L .rr (rowE (L .va &7) ⊞ #3))) (11 ≔ #0 ;; 8 ≔ &14)
      (.ite (.low 2 &11 ≐ #1 ⋏ .not (&7 ≐ #0) ⋏ L .ru (.shl 2 &8) ≐ &0) (9 ≔ L .ru (.shl 2 &8 ⊞ #2)) (13 ≔ #0))
  before : Stmt := fill &12 10 14 15 (15 ≔ L .st (&2 ⊞ &14))
  rest : Stmt := fill (&12 ⊞ &10 ⊞ &9) 17 14 15 (15 ≔ L .st (&2 ⊞ &6 ⊞ &14))
  fields : Stmt := .ite (.low 2 &11 ≐ #1)
    (fill (&12 ⊞ &10) 9 14 15 (.ite (&7 ≐ #1) (15 ≔ #1) (.store .st (&12 ⊞ &10 ⊞ &14) &7 ;;
      .call 15 .intern [#(10 * 2 ^ 28 + 2 ^ 16) ⊞ .low 16 (L .vh &7), .shr 2 &11, &14, &12 ⊞ &10 ⊞ &14, #1])))
    (16 ≔ rcntE &7 ;; 19 ≔ L .vc &7 ;; 20 ≔ &16 ⊟ &9 ;;
      fill (&12 ⊞ &10) 9 14 15 (21 ≔ &20 ⊞ &14 ;; ifArg &16 &19 &21 15))

def fieldP : Stmt :=
  .ite (&4 ≐ #0) (.call 2 .cheap [&2, #0, &3]) (.call 2 .whnf [&2, &3]) ;;
  .ite (rkindE &2 ≐ #3 ⋎ rkindE &2 ≐ #4) (.call 0 .litfield [&0, &1, &2]) (
  3 ≔ rowE &0 ;;
  4 ≔ rcntE &2 ;; 5 ≔ L .rr (&3 ⊞ #2) ⊞ &1 ;; 6 ≔ L .vc &2 ;;
  .ite (rkindE &2 ≐ #8 ⋏ L .rr &3 ≐ #0 ⋏ L .rr (&3 ⊞ #1) ≐ L .va &2 ⊞ #1 ⋏ &5 ≺ &4)
    (ifArg &4 &6 &5 0) (0 ≔ #0))

def moves (v : Exp) : Cnd := .not (rkindE v ≺ #8) ⋏ rkindE v ≺ #11

def noted : Nat := gap + 2 ^ 13

def keepAt (d : Col) (v r : Nat) : Stmt :=
  .ite (L .st #gap ≐ #0) (.store d &v &r) (when (L .st #noted ≺ #(2 ^ 15)) (
    .store .st (#(noted + 1) ⊞ L .st #noted) &v ;; .store .st #noted (L .st #noted ⊞ #1) ;; .store d &v &r))

def undo (i v : Nat) : Stmt :=
  i ≔ L .st #noted ;; .loop (.not (&i ≐ #0)) (i ≔ &i ⊟ #1 ;; v ≔ L .st (#(noted + 1) ⊞ &i) ;; .store .m2 &v #0 ;; .store .m3 &v #0 ;;
    .store .st #noted &i)

def kept (how : Exp) (x v top : Nat) : Stmt :=
  x ≔ L .m3 &v ;; when (&x ≐ #0) (.call x .core [&v, how, &top] ;; when (.not (&x ≐ #0)) (keepAt .m3 v x))

def tick (x : Nat) : Stmt := x ≔ &x ⊞ #1 ;; need (&x ≺ C 0)

def undone (v : Exp) : Cnd := moves v ⋏ L .m2 v ≐ #0 ⋏ L .st #gap ≐ #0
def binary (v : Exp) : Cnd :=
  rkindE v ≐ #8 ⋏ .not (L .na (L .va v) ≐ #0) ⋏ L .na (L .va v) ≺ #15 ⋏ rcntE v ≐ #2 ⋏ L .vb v ≐ #0

/-- `whnf` of the first operands below `&0`, the lowest first, so that none is reached by recursion: only the memos change. -/
def deep : Stmt :=
  7 ≔ C 3 ;; 8 ≔ &7 ;; 9 ≔ #0 ;; 11 ≔ &0 ;; push ;;
  .loop (.not (&8 ≐ &7) ⋏ &9 ≺ #(2 ^ 32)) (
    2 ≔ L .st (&8 ⊟ #1) ;; need (#0 ≺ &2 ⋏ &2 ≺ C 0) ;; 10 ≔ &2 ;; 5 ≔ #1 ;; 11 ≔ #0 ;; 9 ≔ &9 ⊞ #1 ;;
    .loop (.not (&5 ≐ #0) ⋏ undone &10 ⋏ .not (binary &10)) (9 ≔ &9 ⊞ #1 ;; kept #2 5 10 1 ;; when (.not (&5 ≐ #0)) (10 ≔ &5)) ;;
    when (undone &10 ⋏ binary &10) (
      11 ≔ L .av (L .vc &10) ;; 12 ≔ &11 ;; when (moves &11) (12 ≔ L .m2 &11) ;;
      when (rkindE &12 ≐ #2) (11 ≔ L .av (L .vc &10 ⊞ #1))) ;;
    .ite (undone &11) push (.call 2 .whnf [&2, &1] ;; 8 ≔ &8 ⊟ #1 ;; .store .gl #3 &8 ;; when (.not (L .st #gap ≐ #0)) (8 ≔ &7))) ;;
  .store .gl #3 &7
where
  push : Stmt := need (&8 ⊞ #1 ≺ #(2 ^ 31)) ;; .store .gl #3 (&8 ⊞ #1) ;; .store .st &8 &11 ;; 8 ≔ &8 ⊞ #1

def numofP : Stmt :=
  when (undone &0) deep ;;
  .call 2 .whnf [&0, &1] ;; 3 ≔ #0 ;;
  .loop (rkindE &2 ≐ #8 ⋏ L .va &2 ≐ C 7 ⋏ L .vb &2 ≐ #0 ⋏ rcntE &2 ≐ #1)
    (need (&3 ≺ #(2 ^ 30) ⋏ &3 ≺ C 0) ;; 6 ≔ L .va &2 ;; .call 2 .whnf [L .vc &2, &1] ;; 3 ≔ &3 ⊞ #1) ;;
  .ite (rkindE &2 ≐ #2) (
    when (.not (&3 ≐ #0)) (
      4 ≔ C 3 ;; need (&4 ⊞ #1 ≺ #(2 ^ 31)) ;; .store .gl #3 (&4 ⊞ #1) ;;
      .loop (.not (&3 ≐ #0)) (.store .st &4 &2 ;; .call 2 .mkcapp [&6, #0, &4, #1] ;; 3 ≔ &3 ⊟ #1) ;;
      .store .gl #3 &4) ;;
    0 ≔ &2) (0 ≔ #0)

def coreP : Stmt :=
  3 ≔ rkindE &0 ;;
  .ite (&3 ≐ #8 ⋏ (.not (L .rr (rowE (L .va &0)) ≐ #0) ⋎ .not (&1 ≐ #0) ⋏ L .ck (L .ci (L .va &0)) ≐ #4) ⋎
      &3 ≐ #9 ⋏ rkindE (L .va &0) ≐ #10)
    (4 ≔ rcntE &0 ;; 5 ≔ C 3 ;; 6 ≔ #0 ;; 9 ≔ L .va &0 ;; need (&5 ⊞ &4 ≺ #(2 ^ 31)) ;;
      .store .gl #3 (&5 ⊞ &4) ;; 11 ≔ L .vc &0 ;; fill &5 4 14 15 (ifArg &4 &11 &14 15) ;;
      .ite (&3 ≐ #8) capp happ ;; .store .gl #3 &5 ;; 0 ≔ &6)
    (.ite (&3 ≐ #10) (.call 0 .field [L .va &0, L .vb &0, L .vc &0, &2, &1]) (0 ≔ #0))
where
  capp : Stmt :=
    10 ≔ L .vb &0 ;;
    when (.not (L .na &9 ≐ #0) ⋏ (&1 ≐ #2 ⋎ &1 ≐ #4)) (.ite (&4 ≐ #2 ⋏ &10 ≐ #0 ⋏ L .na &9 ≺ #15)
      (.call 7 .numof [L .st &5, &2] ;; when (.not (&7 ≐ #0)) (.call 8 .numof [L .st (&5 ⊞ #1), &2] ;;
        when (.not (&8 ≐ #0)) (.call 6 .natcall [&9, &7, &8])))
      (when (.not (L .na &9 ≺ #15)) (.call 6 .litcall [&9, &10, &5, &4, &2]))) ;;
    when (&6 ≐ #0) (.call 6 .iota [&9, &10, &5, &4, &2]) ;;
    when (&6 ≐ #0 ⋏ (&1 ≐ #2 ⋎ &1 ≐ #3)) (.call 6 .walk [&9, &10, &5, &4, &2]) ;;
    when (&6 ≐ #0 ⋏ (&1 ≐ #2 ⋎ &1 ≐ #3)) (.call 6 .unfold [&9, &10, &5, &4, &2])
  happ : Stmt :=
    .call 7 .field [L .va &9, L .vb &9, L .vc &9, &2, &1] ;; when (.not (&7 ≐ #0)) (.call 6 .apply [&7, &5, &4, &2])

def plugP : Stmt :=
  need (&3 ≺ #(2 ^ 30) ⋏ &4 ≺ #(2 ^ 30)) ;; .call 5 .instkey [&1] ;; .store .cx &4 (cell &5 #0) ;; 6 ≔ &4 ⊞ #1 ;;
  binds 6 2 3 7 8 9 ;; .call 0 .eval [&0, &6, &1, &6]

def triedE (a : Exp) : Exp := #(gap + 2 ^ 12) ⊞ .low 12 a

def nearDepth : Nat := 4

def nearP : Stmt :=
  .call 4 .eqsame [&0, &1] ;;
  when (&4 ≐ #0 ⋏ .not (&2 ≐ #0)) (
    .call 0 .whnf [&0, &3] ;; .call 1 .whnf [&1, &3] ;; .call 4 .eqsame [&0, &1] ;;
    when (&4 ≐ #0 ⋏ rkindE &0 ≐ #8 ⋏ .shr 16 (L .vh &0) ≐ .shr 16 (L .vh &1) ⋏ L .va &0 ≐ L .va &1 ⋏ L .vb &0 ≐ L .vb &1) (
      4 ≔ #1 ;; 5 ≔ #0 ;; 6 ≔ rcntE &0 ;; 9 ≔ L .vc &0 ;; 10 ≔ L .vc &1 ;;
      .loop (.not (&4 ≐ #0) ⋏ &5 ≺ &6) (
        ifArg &6 &9 &5 7 ;; ifArg &6 &10 &5 8 ;; .call 4 .near [&7, &8, &2 ⊟ #1, &3] ;; 5 ≔ &5 ⊞ #1))) ;;
  0 ≔ &4

/-- The place of a pair in `.st`: its two values and the epoch in which the search refused it for good. Such a pair is not noted
again, but put into the two cells after. -/
def finalE (a b : Exp) : Exp := #(gap + 2 ^ 17) ⊞ .shl 2 (.low 8 (.mul a #31 ⊞ b))
def final (a b : Exp) : Cnd := L .st (finalE a b) ≐ a ⋏ L .st (finalE a b ⊞ #1) ≐ b ⋏ L .st (finalE a b ⊞ #2) ≐ C 4

def kruleP : Stmt :=
  .ite (L .ru (.shl 2 &5) ≐ &0 ⋏ &0 ≺ #(2 ^ 31)) (
  .call 7 .conty [&0, &1] ;; .call 8 .plug [&4, &7, &2, &3 ⊟ #1, &6] ;; .call 8 .whnf [&8, &6] ;;
  10 ≔ L .ru (.shl 2 &5 ⊞ #1) ;; 11 ≔ L .ru (.shl 2 &5 ⊞ #7) ;; 17 ≔ rcntE &8 ;;
  .ite (rkindE &8 ≐ #8 ⋏ L .va &8 ≐ L .ru (.shl 2 &5 ⊞ #6) ⋏ .not (&17 ≺ &11))
    (13 ≔ C 3 ;; need (&13 ⊞ &11 ≺ #(2 ^ 31) ⋏ &10 ≺ #(2 ^ 31)) ;; .store .gl #3 (&13 ⊞ &11) ;; 12 ≔ L .vc &8 ;;
      fill &13 11 16 15 (ifArg &17 &12 &16 15) ;;
      .call 7 .conty [&10, L .vb &8] ;; .call 14 .plug [L .ru (.shl 2 &5 ⊞ #5), &7, &13, &11, &6] ;; .store .gl #3 &13 ;;
      .call 0 .near [&8, &14, #nearDepth, &6] ;; when (&0 ≐ #0) (
          .ite (final &8 &14) (.store .st #(gap + 2) &8 ;; .store .st #(gap + 3) &14) (.store .st #gap &8 ;; .store .st #(gap + 1) &14)))
    (0 ≔ #0)) (0 ≔ #0)

def whnfP : Stmt :=
  when (moves &0) (
    2 ≔ &0 ;; 3 ≔ #1 ;; 5 ≔ #0 ;;
    .loop (.not (&3 ≐ #0) ⋏ moves &2)
      (tick 5 ;; 4 ≔ L .m2 &2 ;; .ite (&4 ≐ #0) (kept #2 3 2 1 ;; when (.not (&3 ≐ #0)) (2 ≔ &3)) (2 ≔ &4 ;; 3 ≔ #0)) ;;
    keepAt .m2 0 2 ;; 0 ≔ &2)

def cheapP : Stmt :=
  3 ≔ #1 ;; 4 ≔ #0 ;; .loop (.not (&3 ≐ #0) ⋏ moves &0)
    (tick 4 ;; .ite (rkindE &0 ≐ #8 ⋏ L .ck (L .ci (L .va &0)) ≐ #4) (3 ≔ #0) (kept &1 3 0 2 ;; when (.not (&3 ≐ #0)) (0 ≔ &3)))

def structofP : Stmt :=
  1 ≔ rowE (L .va &0) ;; 2 ≔ L .rr (&1 ⊞ #3) ;;
  .ite (rkindE &0 ≐ #8 ⋏ L .rr &1 ≐ #0 ⋏ .not (L .rr (&1 ⊞ #1) ≐ #0)) (0 ≔ .shr 1 &2) (0 ≔ #0)

/-- With 16 added to the way, the pair noted last is final. -/
def settle : Stmt := when (.not (&1 ≺ #16)) (1 ≔ &1 ⊟ #16 ;; 3 ≔ finalE (L .st #gap) (L .st #(gap + 1)) ;;
  .store .st &3 (L .st #gap) ;; .store .st (&3 ⊞ #1) (L .st #(gap + 1)) ;; .store .st (&3 ⊞ #2) (C 4)) ;;
  .store .st #(gap + 2) #0

def reductP : Stmt :=
  need (#0 ≺ &0 ⋏ &0 ≺ C 0) ;; settle ;; undo 2 3 ;; noPair ;; 2 ≔ #border ;; main ;; undo 2 3
where
  main : Stmt :=
  .ite (&1 ≐ #2) (.call 0 .whnf [&0, &2]) (
  .ite (&1 ≺ #2) (.call 0 .cheap [&0, #1 ⊟ &1, &2]) (
  .ite (&1 ≐ #6 ⋏ rkindE &0 ≐ #8) (.call 0 .numof [&0, &2]) (
  .ite (&1 ≐ #8 ⋏ rkindE &0 ≐ #2) (.call 0 .natcon [&0]) (
  .ite (moves &0) (
    .ite (&1 ≐ #7) (.call 0 .core [&0, #4, &2]) (
    .ite (&1 ≐ #5) (0 ≔ L .m3 &0) unfolded)) (0 ≔ #0)))))
  unfolded : Stmt :=
    .ite (L .na (L .va &0) ≐ #0) (kept #3 3 0 2) (.call 3 .core [&0, #3, &2]) ;;
    .ite (&3 ≐ #0) (0 ≔ #0) (
      .ite (&1 ≐ #4 ⋏ L .rr (rowE (L .va &0) ⊞ #3) ≐ #2) (4 ≔ #1) (4 ≔ #0) ;; .call 0 .cheap [&3, &4, &2])

end Soulgem.R
