module

public import Soulgem.Checker.Evaluate.Evaluator

/-! Equality rows: a hash table of pairs and a stack of goals. A procedure returns 0 if it has nothing to say. -/

@[expose] public section

namespace Soulgem.R

def inUse (x : Exp) : Cnd := #0 ≺ x ⋏ x ≺ C 0
def kindE (v : Exp) : Exp := .shr 28 (L .vh v)
def bndE (v : Exp) : Exp := .low 16 (L .vh v)
def current : Cnd := C 64 ≐ C 4

def eqfresh (t : Nat) : Stmt := .ite current .skip (.call t .eqstart [])

def pairKey : Stmt := .ite (&0 ≺ &1) (2 ≔ cell &0 &1) (2 ≔ cell &1 &0)

/-- Probes the table of size 5 + 1 for key 2: 3 is the place found or a free one, 4 its content. -/
def probe : Stmt :=
  3 ≔ .shr 36 (.mul &2 #k1) ;; 4 ≔ L .eq (&5 ⊞ #1 ⊞ .and &3 &5) ;;
  .loop (.not (&4 ≐ #0) ⋏ .not (&4 ≐ &2)) (nextSlot 3 ;; 4 ≔ L .eq (&5 ⊞ #1 ⊞ .and &3 &5)) ;; 3 ≔ .and &3 &5

def eqstartP : Stmt :=
  .store .gl #64 #0 ;; 0 ≔ #0 ;; .loop (&0 ≺ #16384) (.store .eq (#16384 ⊞ &0) #0 ;; 0 ≔ &0 ⊞ #1) ;;
  .store .gl #65 #16384 ;; .store .gl #67 #0 ;; .store .gl #68 #0 ;; .store .ga #0 #0 ;; .store .gl #64 (C 4)

def eqsameP : Stmt :=
  .ite (&0 ≐ &1) (.ite (inUse &0 ⋏ .not (kindE &0 ≐ #11)) (0 ≔ #1) (0 ≔ #0)) (
  .ite (current ⋏ inUse &0 ⋏ inUse &1)
    (pairKey ;; 5 ≔ C 65 ⊟ #1 ;; probe ;; .ite (&4 ≐ &2) (0 ≔ #1) (0 ≔ #0)) (0 ≔ #0))

def eqgrowP : Stmt :=
  0 ≔ C 65 ;; need (&0 ≺ #(2 ^ 29)) ;; 5 ≔ .shl 1 &0 ⊟ #1 ;; 1 ≔ #0 ;;
  .loop (&1 ≺ .shl 1 &0) (.store .eq (.shl 1 &0 ⊞ &1) #0 ;; 1 ≔ &1 ⊞ #1) ;; 1 ≔ #0 ;;
  .loop (&1 ≺ &0) (2 ≔ L .eq (&0 ⊞ &1) ;;
    when (.not (&2 ≐ #0)) (probe ;; .store .eq (&5 ⊞ #1 ⊞ &3) &2) ;; 1 ≔ &1 ⊞ #1) ;;
  .store .gl #65 (&5 ⊞ #1)

def eqrowP : Stmt :=
  eqfresh 7 ;; .ite (&0 ≐ &1) .skip (pairKey ;; 5 ≔ C 65 ⊟ #1 ;; probe ;; when (.not (&4 ≐ &2)) (
    .store .eq (&5 ⊞ #1 ⊞ &3) &2 ;; 6 ≔ C 68 ⊞ #1 ;; .store .gl #68 &6 ;;
    when (&5 ⊟ .shr 2 &5 ≺ &6) (.call 7 .eqgrow []))) ;; 0 ≔ #1

/-- Goal: 0 and 1 are the same if the 3 pairs from cell 2 of the stack are. -/
def eqgoalP : Stmt :=
  eqfresh 7 ;; 4 ≔ C 67 ;; 5 ≔ L .ga &4 ;;
  need (&4 ≺ #(2 ^ 30) ⋏ &3 ≺ #(2 ^ 30) ⋏ &5 ⊞ #1 ⊞ &3 ≺ #(2 ^ 32)) ;;
  .store .gp &5 (cell &0 &1) ;; 7 ≔ #0 ;;
  .loop (&7 ≺ &3) (.store .gp (&5 ⊞ #1 ⊞ &7)
    (cell (L .st (&2 ⊞ .shl 1 &7)) (L .st (&2 ⊞ .shl 1 &7 ⊞ #1))) ;; 7 ≔ &7 ⊞ #1) ;;
  .store .ga (&4 ⊞ #1) (&5 ⊞ #1 ⊞ &3) ;; .store .gl #67 (&4 ⊞ #1) ;; 0 ≔ &4 ⊞ #1

def eqpushP : Stmt :=
  .ite (inUse &0 ⋏ inUse &1)
    (.store .st (C 3) &0 ;; .store .st (C 3 ⊞ #1) &1 ;; .call 0 .eqgoal [&0, &1, C 3, #1]) (0 ≔ #0)

def isGoal : Cnd := current ⋏ #0 ≺ &0 ⋏ .not (C 67 ≺ &0)

def eqcloseP : Stmt :=
  .ite isGoal (
    1 ≔ L .ga (&0 ⊟ #1) ;; 2 ≔ L .ga &0 ;; 3 ≔ L .gp &1 ;; .store .gl #67 (&0 ⊟ #1) ;; 4 ≔ &1 ⊞ #1 ;; 5 ≔ #1 ;;
    .loop (&4 ≺ &2 ⋏ .not (&5 ≐ #0))
      (6 ≔ L .gp &4 ;; .call 5 .eqsame [.shr 32 &6, .low 32 &6] ;; 4 ≔ &4 ⊞ #1) ;;
    .ite (&5 ≐ #0) (0 ≔ #0) (.call 0 .eqrow [.shr 32 &3, .low 32 &3])) (0 ≔ #0)

def eqgoP : Stmt :=
  .ite (isGoal ⋏ &1 ≺ #2) (
    3 ≔ L .ga (&0 ⊟ #1) ⊞ #1 ;; .ite (&3 ≺ L .ga &0) (
      4 ≔ L .gp &3 ;; .ite (&1 ≐ #0) (5 ≔ .shr 32 &4) (5 ≔ .low 32 &4) ;;
      .call 6 .reduct [&5, &2, #border] ;;
      when (.not (&6 ≐ #0))
        (.ite (&1 ≐ #0) (4 ≔ cell &6 (.low 32 &4)) (4 ≔ cell (.shr 32 &4) &6) ;; .store .gp &3 &4) ;;
      0 ≔ &6) (0 ≔ #0)) (0 ≔ #0)

def eqcongP : Stmt :=
  .ite (inUse &0 ⋏ inUse &1 ⋏ .shr 16 (L .vh &0) ≐ .shr 16 (L .vh &1)) (
    4 ≔ kindE &0 ;; 5 ≔ #0 ;; .ite (&4 ≐ #2) (.call 5 .ncmp [&0, &1] ;; .ite (&5 ≐ #0) (.call 0 .eqrow [&0, &1]) (0 ≔ #0)) (
    .ite ((&4 ≐ #3 ⋎ &4 ≐ #4) ⋏ L .vb &0 ≐ L .vb &1) (
      9 ≔ #0 ;; .loop (&9 ≺ L .vb &0 ⋏ L .nb (L .va &0 ⊞ &9) ≐ L .nb (L .va &1 ⊞ &9)) (9 ≔ &9 ⊞ #1) ;;
      .ite (&9 ≐ L .vb &0) (.call 0 .eqrow [&0, &1]) (0 ≔ #0)) (
    .ite (&4 ≐ #9) (.call 5 .eqsame [L .va &0, L .va &1]) (
      when (L .va &0 ≐ L .va &1 ⋏ L .vb &0 ≐ L .vb &1)
        (.ite (&4 ≐ #10) (.call 5 .eqsame [L .vc &0, L .vc &1])
          (when (#5 ≺ &4 ⋏ &4 ≺ #9) (5 ≔ #1)))) ;;
    6 ≔ .low 12 (.shr 16 (L .vh &0)) ;; 7 ≔ L .vc &0 ;; 8 ≔ L .vc &1 ;; 9 ≔ #0 ;;
    .loop (&9 ≺ &6 ⋏ .not (&5 ≐ #0))
      (ifArg &6 &7 &9 10 ;; ifArg &6 &8 &9 11 ;; .call 5 .eqsame [&10, &11] ;; 9 ≔ &9 ⊞ #1) ;;
    .ite (&5 ≐ #0) (0 ≔ #0) (.call 0 .eqrow [&0, &1])))) (0 ≔ #0)

def isBinder (t : Nat) : Cnd := .shr 62 (L .nd &t) ⊞ #5 ≐ kindE &0

def eqDomP : Stmt :=
  2 ≔ L .va &0 ;; 3 ≔ L .vb &0 ;; need (isBinder 2) ;; .call 4 .enter [&0, &1] ;; .call 0 .eval [fnE (L .nd &2), &4, &3, &4]

def codP : Stmt :=
  3 ≔ L .va &0 ;; 4 ≔ L .vb &0 ;; need (isBinder 3) ;;
  .call 5 .enter [&0, &2] ;; .call 6 .scope [scopeOf &5, &1] ;;
  .store .cx &5 (cell &6 &1) ;; .call 0 .eval [argE (L .nd &3), &5 ⊞ #1, &4, &5 ⊞ #1]

def newVar (y D k : Nat) : Stmt :=
  when (&k ≺ bndE &D) (k ≔ bndE &D) ;; need (&k ≺ #(2 ^ 16 - 1)) ;;
  .call y .intern [#(5 * 2 ^ 28) ⊞ (&k ⊞ #1), &D, &k, #0, #0]

def isproofP : Stmt :=
  2 ≔ kindE &0 ;; .ite (&2 ≐ #12) (0 ≔ #1) (
  .ite (&2 ≐ #11) (0 ≔ #0) (
  .ite (&2 ≐ #6)
    (.call 3 .dom [&0, &1] ;; 4 ≔ bndE &0 ;; newVar 5 3 4 ;; .call 6 .cod [&0, &5, &1] ;;
      .call 0 .isproof [&6, &1]) (
  .call 3 .typeof [&0, &1] ;; .ite (&3 ≐ #0 ⋎ kindE &3 ≐ #11) (0 ≔ #0) (
  .call 4 .typeof [&3, &1] ;; .ite (&4 ≐ #0) (0 ≔ #0) (
  .call 5 .whnf [&4, &1] ;;
  .ite (.not (&5 ≐ #0) ⋏ kindE &5 ≐ #1 ⋏ L .va &5 ≐ #0) (0 ≔ #1) (0 ≔ #0))))))

def eqfunP : Stmt :=
  .ite (kindE &0 ≐ #6) (.call 0 .dom [&0, &1]) (
  .ite (kindE &0 ≐ #11) (0 ≔ #0) (
  .call 2 .typeof [&0, &1] ;; .ite (&2 ≐ #0) (0 ≔ #0) (
  .call 3 .whnf [&2, &1] ;; .ite (.not (&3 ≐ #0) ⋏ kindE &3 ≐ #7) (.call 0 .dom [&3, &1]) (0 ≔ #0))))

def eqproofP : Stmt :=
  noPair ;; .ite (inUse &0 ⋏ inUse &1) (
    .call 2 .isproof [&0, #border] ;; .ite (&2 ≐ #0) (0 ≔ #0) (
    .call 2 .isproof [&1, #border] ;; .ite (&2 ≐ #0) (0 ≔ #0) (.call 0 .eqrow [&0, &1]))) (0 ≔ #0)

def goal2 (x y z w : Nat) : Stmt :=
  .store .st (C 3) &x ;; .store .st (C 3 ⊞ #1) &y ;; .store .st (C 3 ⊞ #2) &z ;; .store .st (C 3 ⊞ #3) &w ;;
  .call 0 .eqgoal [&0, &1, C 3, #2]

def upTo (x : Nat) (e : Exp) : Stmt := when (&x ≺ e) (x ≔ e)

def isPiV (k x : Nat) : Cnd := &k ≐ #7 ⋎ &k ≐ #11 ⋏ kindE &x ≐ #6

def typed (k z : Nat) : Stmt := when (&k ≐ #11) (.call z .typeof [&z, #border])

/-- Locals: 2 3 kinds, 4 11 binders, 5 6 domains, 9 10 bodies. -/
def eqbindP : Stmt :=
  noPair ;; .ite (inUse &0 ⋏ inUse &1) (
    2 ≔ kindE &0 ;; 3 ≔ kindE &1 ;; 4 ≔ &0 ;; 11 ≔ &1 ;;
    when (&2 ≐ #11) (4 ≔ L .va &0) ;; when (&3 ≐ #11) (11 ≔ L .va &1) ;;
    .ite (&2 ≐ #6 ⋏ &3 ≐ #6 ⋎ isPiV 2 4 ⋏ isPiV 3 11) (
      .call 5 .dom [&4, #border] ;; .call 6 .dom [&11, #border] ;;
      7 ≔ bndE &4 ;; upTo 7 (bndE &11) ;; newVar 8 5 7 ;;
      .call 9 .cod [&4, &8, #border] ;; .call 10 .cod [&11, &8, #border] ;; typed 2 9 ;; typed 3 10 ;;
      .ite (&9 ≐ #0 ⋎ &10 ≐ #0) (0 ≔ #0) (goal2 5 6 9 10)) (0 ≔ #0)) (0 ≔ #0)

def eqextP : Stmt :=
  noPair ;; .ite (inUse &0 ⋏ inUse &1) (
    .call 2 .eqfun [&0, #border] ;; .ite (&2 ≐ #0) (0 ≔ #0) (
    .call 3 .eqfun [&1, #border] ;; .ite (&3 ≐ #0) (0 ≔ #0) (
    7 ≔ bndE &0 ;; upTo 7 (bndE &1) ;; newVar 4 2 7 ;; 5 ≔ C 3 ;; need (&5 ⊞ #1 ≺ #(2 ^ 31)) ;;
    .store .st &5 &4 ;; .store .gl #3 (&5 ⊞ #1) ;;
    .call 6 .apply [&0, &5, #1, #border] ;; .call 7 .apply [&1, &5, #1, #border] ;; .store .gl #3 &5 ;;
    goal2 2 3 6 7))) (0 ≔ #0)

/-- Locals: 5 fields, 6 name, 7 pairs, 9 the two values. -/
def eqstructP : Stmt :=
  noPair ;; .ite (inUse &0 ⋏ inUse &1 ⋏ .not (kindE &0 ≐ #11) ⋏ .not (kindE &1 ≐ #11)) (
    .call 2 .typeof [&0, #border] ;; .ite (&2 ≐ #0) (0 ≔ #0) (
    .call 3 .typeof [&1, #border] ;; .ite (&3 ≐ #0) (0 ≔ #0) (
    .call 4 .whnf [&2, #border] ;; .ite (&4 ≐ #0) (0 ≔ #0) (
    .call 5 .structof [&4] ;; .ite (&5 ≐ #0) (0 ≔ #0) (
    5 ≔ &5 ⊟ #1 ;; 6 ≔ L .va &4 ;; 7 ≔ C 3 ;; 9 ≔ &7 ⊞ .shl 1 &5 ⊞ #2 ;;
    need (&5 ≺ #(2 ^ 29) ⋏ &9 ⊞ #2 ≺ #(2 ^ 31)) ;;
    .store .st &7 &2 ;; .store .st (&7 ⊞ #1) &3 ;; .store .st &9 &0 ;; .store .st (&9 ⊞ #1) &1 ;;
    .store .gl #3 (&9 ⊞ #2) ;; 8 ≔ #0 ;;
    .loop (&8 ≺ &5) (
      .call 10 .intern [#(10 * 2 ^ 28 + 2 ^ 16) ⊞ bndE &0, &6, &8, &9, #1] ;;
      .store .st (&7 ⊞ .shl 1 &8 ⊞ #2) &10 ;;
      .call 10 .intern [#(10 * 2 ^ 28 + 2 ^ 16) ⊞ bndE &1, &6, &8, &9 ⊞ #1, #1] ;;
      .store .st (&7 ⊞ .shl 1 &8 ⊞ #3) &10 ;; 8 ≔ &8 ⊞ #1) ;;
    .store .gl #3 &7 ;; .call 0 .eqgoal [&0, &1, &7, &5 ⊞ #1]))))) (0 ≔ #0)

def eqoneP : Stmt :=
  noPair ;; .ite (inUse &0 ⋏ inUse &1 ⋏ .not (kindE &0 ≐ #11) ⋏ .not (kindE &1 ≐ #11)) (
    .call 2 .typeof [&0, #border] ;; .ite (&2 ≐ #0) (0 ≔ #0) (
    .ite (kindE &2 ≐ #11) (0 ≔ #0) (
    .call 3 .typeof [&1, #border] ;; .ite (&3 ≐ #0) (0 ≔ #0) (
    4 ≔ #0 ;; newVar 5 2 4 ;; 6 ≔ bndE &5 ;; newVar 7 2 6 ;; goal2 2 3 5 7)))) (0 ≔ #0)

def eqProg (X : Fn → Stmt) : Fn → Stmt
  | .eqstart => eqstartP | .eqsame => eqsameP | .eqgrow => eqgrowP | .eqrow => eqrowP | .eqgoal => eqgoalP
  | .eqpush => eqpushP | .eqclose => eqcloseP | .eqgo => eqgoP | .eqcong => eqcongP | .dom => eqDomP | .cod => codP
  | .isproof => isproofP | .eqfun => eqfunP | .eqproof => eqproofP | .eqbind => eqbindP | .eqext => eqextP
  | .eqstruct => eqstructP | .eqone => eqoneP | f => X f

def eqOps : List Fn := [.eqpush, .eqgo, .eqclose, .eqcong, .eqproof, .eqbind, .eqext, .eqstruct, .eqone]

end Soulgem.R
