module

public import Soulgem.Checker.Evaluate.Evaluator

/-! A term is checked in the context of cells `1` to `F`; a missing equality of two types is recorded as a pair. A type
is a value or a term in a frame. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

def me : Exp := C 9

def varTy (F n : Exp) : Exp := .low 32 (L .tc (F ⊟ #1 ⊟ idxE n))
def isVar (n : Exp) : Cnd := .shr 58 n ≐ #48

def isPi (n : Exp) : Cnd := .shr 62 n ≐ #2
def isKind (v : Exp) (k : Nat) : Cnd := .shr 28 (L .vh v) ≐ #k

def whnfS (v : Nat) (top : Exp) : Stmt := .call v .whnf [&v, top] ;; need (.not (&v ≐ #0))

def typeofS (x : Nat) (e top : Exp) : Stmt := .call x .typeof [e, top] ;; need (.not (&x ≐ #0))

/-- Locals: 0 cell, 1 value, 2 type, 3 value count, 4 context count. A variable has two cells: type, value. -/
def pushP : Stmt :=
  need (&0 ⊞ #1 ≺ #border) ;; .call 4 .scope [.shr 32 (L .tc (&0 ⊟ #1)), &1] ;; .call 4 .scope [&4, &2] ;;
  .call 3 .scope [scopeOf &0, &1] ;; .store .cx &0 (cell &3 &1) ;; .store .tc &0 (cell &4 &2)

def pushvarP : Stmt :=
  .call 3 .eval [&0, &1, me, &2] ;; 4 ≔ .low 16 (L .vh &3) ;; when (&4 ≺ &1) (4 ≔ &1) ;;
  need (&4 ≺ #(2 ^ 16)) ;; .call 3 .intern [#(5 * 2 ^ 28) ⊞ &4, &3, &1 ⊟ #1, #0, #0] ;;
  .call 4 .push [&1, &3, L .va &3] ;; 0 ≔ &3

def sortP : Stmt :=
  .call 3 .infer [&0, &1, &2] ;; when (.not (isKind &3 1)) (whnfS 3 (&2)) ;;
  must (isKind &3 1) (formE &3) ;; 0 ≔ &3

def letvP : Stmt :=
  .call 5 .sort [&0, &2, &3] ;; .call 4 .eval [&0, &2, me, &3] ;; .call 5 .check [&1, &2, &4, &3] ;;
  .call 6 .eval [&1, &2, me, &3] ;; .call 5 .push [&2, &6, &4]

def enterAt (v s g j k : Nat) : Stmt :=
  must (isKind &v k) (formE &v) ;; s ≔ L .va &v ;; j ≔ L .vb &v ;; .call g .enter [&v, &g] ;;
  need (.shr 62 (L .nd &s) ≐ #(k - 5))

def openPi (v s g j : Nat) : Stmt := whnfS v (&g) ;; enterAt v s g j 7

def openFn (v s g j q : Nat) : Stmt :=
  whnfS v (&g) ;;
  .ite (isKind &v 11) (q ≔ #1 ;; v ≔ L .va &v ;; enterAt v s g j 6) (q ≔ #2 ;; enterAt v s g j 7)

def typeAt (v s g j q : Nat) : Stmt :=
  .call v .eval [&s, &g, &j, &g] ;; when (&q ≐ #1) (typeofS v (&v) (&g))

def oweP : Stmt :=
  .ite (&0 ≐ &1) .skip (
  3 ≔ hashRow (cell &0 &1) ;; 2 ≔ L .oh &3 ;;
  .ite (&2 ≺ C 8 ⋏ L .oa &2 ≐ &0 ⋏ L .ob &2 ≐ &1) .skip
    (2 ≔ C 8 ;; need (&2 ≺ #(2 ^ 31)) ;; .store .oa &2 &0 ;; .store .ob &2 &1 ;; .store .oh &3 &2 ;;
      .store .gl #8 (&2 ⊞ #1)))

def lamokP : Stmt :=
  3 ≔ L .nd &0 ;;
  .ite (.shr 62 &3 ≐ #1)
    (.call 4 .sort [fnE &3, &1, &2] ;; .call 4 .pushvar [fnE &3, &1, &2] ;;
      .call 0 .lamok [argE &3, &1 ⊞ #1, &2])
    (.call 0 .infer [&0, &1, &2])

def baseP : Stmt :=
  .call 1 .instkey [&0] ;; .call 2 .scope [&1, #0] ;; .store .gl #9 &0 ;; .store .cx #0 (cell &1 #0) ;;
  .store .tc #0 (cell &2 #0)

def keyS : Stmt :=
  4 ≔ .low 31 (L .mk &0) ;;
  .ite (&4 ≐ #0) (.ite (L .mk &0 ≐ #0) (5 ≔ C 4) (.call 5 .instkey [me])) (.ite (wideE &4) (5 ≔ .shr 32 (L .tc (&1 ⊟ #1)))
    (5 ≔ .shr 32 (L .tc (&1 ⊟ #1 ⊟ .ctz &4))))

/-- The node of term 0 at cell 1, checked against type 2 unless this is 0: the depth, the type, then type and value of
each variable read. -/
def exactP : Stmt :=
  4 ≔ L .mk &0 ;; 7 ≔ C 3 ;; .call 3 .intern [#(14 * 2 ^ 28), &1, #0, #0, #0] ;; .store .st &7 &3 ;; 6 ≔ #1 ;;
  when (.not (&2 ≐ #0)) (.store .st (&7 ⊞ #1) &2 ;; 6 ≔ #2) ;;
  .ite (wideE &4) (.call 8 .wset [&0] ;; 9 ≔ lenE &4 ;; eachWord 8 9 10 11 5 (put (&11 ⊞ .ctz &5)))
    (5 ≔ .low 30 &4 ;; eachBit 5 (put (.ctz &5))) ;;
  need (&6 ≺ #4096) ;; .call 0 .intern [#(14 * 2 ^ 28) ⊞ .shl 16 &6, &0, me, &7, &6]
where
  put (i : Exp) : Stmt :=
    12 ≔ &1 ⊟ #1 ⊟ i ;; .store .st (&7 ⊞ &6) (.low 32 (L .tc &12)) ;; .store .st (&7 ⊞ &6 ⊞ #1) (.low 32 (L .cx &12)) ;;
    6 ≔ &6 ⊞ #2

def closedE (t : Exp) : Cnd := .low 31 (L .mk t) ≐ #0

def lamTy (x y : Nat) : Stmt :=
  .call y .lamok [&0, &1, &2] ;; .call y .eval [&0, &1, me, &2] ;; typeofS x (&y) (&2)

/-- Locals: 0 term, 1 cell, 2 top; 3 node, 4 variables, 5 key, 6 row. -/
def inferP : Stmt :=
  3 ≔ L .nd &0 ;;
  .ite (isVar &3) (0 ≔ varTy &1 &3) (
  keyS ;;
  6 ≔ hashRow (cell &0 &5) ;;
  .ite (L .gk &6 ≐ &0 ⋏ L .gt &6 ≐ &5) (0 ≔ L .gv &6) (.call 0 .typed [&0, &1, &2, &5, &6]))

def partE (c c' : Col) (x n i : Nat) : Stmt :=
  .ite (&0 ≺ #(2 ^ 30)) (x ≔ L c (.mul (idxE &n) #3 ⊞ #i)) (x ≔ L c' (.mul (idxE &n) #3 ⊞ #i))

def keepRow (r t k v : Nat) : Stmt := given &k ;; .store .gk &r &t ;; .store .gt &r &k ;; .store .gv &r &v

/-- For checks: `2 ^ 1` misses for a value. `2 ^ 2` cost `Init` 0.4% more instructions, `2 ^ 0` the same. -/
def checkRatio : Nat := 1

/-- When work repeats, `k` is the node of the open term 0 for the type `D`, and `r` what it keeps; else both are 0.
`b` as in `busy`. -/
def seekS (b : Nat) (D : Exp) (k r : Nat) : Stmt :=
  k ≔ #0 ;; r ≔ #0 ;;
  when (.not (closedE &0)) (countS ;; when (nodal b &0) (.call k .exact [&0, &1, D] ;; r ≔ L .m4 &k))

def typedP : Stmt :=
  seekS 2 #0 13 9 ;; when (&9 ≐ #0) (rule ;; when (.not (&13 ≐ #0)) (.store .m4 &13 &9)) ;; keepRow 4 0 3 9 ;; 0 ≔ &9
where
  rule : Stmt :=
    5 ≔ L .nd &0 ;;
    .ite (.shr 62 &5 ≐ #0 ⋎ .shr 58 &5 ≐ #50) (.call 9 .inferapp [&0, &1, &2]) (
    .ite (.shr 62 &5 ≐ #1) (lamTy 9 6) (
    .ite (isPi &5)
      (.call 6 .sort [fnE &5, &1, &2] ;; .call 7 .pushvar [fnE &5, &1, &2] ;;
        .call 8 .sort [argE &5, &1 ⊞ #1, &2] ;; .call 9 .imax [&6, &8]) (
    .ite (.shr 58 &5 ≐ #51)
      (partE .lt .wt 6 5 0 ;; partE .lt .wt 7 5 1 ;; partE .lt .wt 8 5 2 ;; .call 9 .letv [&6, &7, &1, &2] ;;
        .call 9 .infer [&8, &1 ⊞ #1, &2]) (
    .ite (.shr 58 &5 ≐ #52)
      (partE .jt .jw 8 5 2 ;; .call 7 .infer [&8, &1, &2] ;; .call 6 .see [&0] ;; .call 6 .eval [&8, &1, me, &2] ;;
        partE .jt .jw 10 5 0 ;; partE .jt .jw 11 5 1 ;; .call 9 .projty [&10, &11, &6, &7, &2])
      (.call 6 .see [&0] ;; .call 6 .eval [&0, &1, me, &2] ;; typeofS 9 (&6) (&2))))))

def against (t w F s g J : Exp) (x y : Nat) : Stmt :=
  .call x .eval [s, g, J, g] ;; .ite (isVar w) (.call y .owe [varTy F w, &x]) (.call y .check [t, F, &x, g])

def checkinP : Stmt :=
  5 ≔ L .nd &0 ;;
  .ite (.shr 62 &5 ≐ #1)
    (when (.not (isPi (L .nd &2))) (.call 8 .eval [&2, &3, &4, &3] ;; openPi 8 2 3 4) ;; 6 ≔ L .nd &2 ;;
      .call 7 .sort [fnE &5, &1, &3] ;; .call 7 .pushvar [fnE &5, &1, &3] ;;
      .call 8 .eval [fnE &6, &3, &4, &3] ;; .call 9 .owe [L .va &7, &8] ;; need (&3 ≺ #(2 ^ 30)) ;;
      .call 9 .scope [scopeOf &3, &7] ;; .store .cx &3 (cell &9 &7) ;;
      .call 7 .checkin [argE &5, &1 ⊞ #1, argE &6, &3 ⊞ #1, &4])
    (against &0 &5 &1 &2 &3 &4 8 7)

/-- An open lambda or `let` leaves a row, marked by the 32nd bit of the term: its type is not inferred. Locals: 0 term,
1 cell, 2 type, 3 top. -/
def checkP : Stmt :=
  4 ≔ L .nd &0 ;;
  .ite (closedE &0 ⋏ .shr 62 &4 ≐ #1 ⋏ &1 ≺ #2) go (
  .ite (.not (closedE &0) ⋏ (.shr 62 &4 ≐ #1 ⋎ .shr 58 &4 ≐ #51)) (keyS ;; row)
    (.call 5 .infer [&0, &1, &3] ;; .call 5 .owe [&5, &2]))
where
  go : Stmt := 4 ≔ L .nd &0 ;;
    .ite (.shr 62 &4 ≐ #1) (openPi 2 9 3 8 ;; .call 9 .checkin [&0, &1, &9, &3, &8])
      (partE .lt .wt 6 4 0 ;; partE .lt .wt 7 4 1 ;; partE .lt .wt 8 4 2 ;; .call 9 .letv [&6, &7, &1, &3] ;;
        .call 9 .check [&8, &1 ⊞ #1, &2, &3])
  row : Stmt := 13 ≔ &0 ⊞ #(2 ^ 31) ;; 10 ≔ hashRow (cell &13 #0) ;; 12 ≔ &2 ;;
    when (.not (L .gk &10 ≐ &13 ⋏ L .gt &10 ≐ &5 ⋏ L .gv &10 ≐ &2)) (
      seekS checkRatio &2 14 11 ;; when (&11 ≐ #0) (go ;; when (.not (&14 ≐ #0)) (.store .m4 &14 #1)) ;; keepRow 10 13 5 12)

def cntE (v : Exp) : Exp := .low 12 (.shr 16 (L .vh v))

def groundP : Stmt :=
  2 ≔ .shr 28 (L .vh &0) ;; 3 ≔ cntE &0 ;; 4 ≔ L .vc &0 ;; 5 ≔ #0 ;; 7 ≔ #0 ;;
  .ite (&2 ≐ #1) (0 ≔ #1) (
  when ((&2 ≐ #8 ⋎ &2 ≐ #7) ⋏ &3 ≺ #5 ⋏ (&3 ≐ #0 ⋎ .not (&1 ≐ #0))) (7 ≔ #1) ;;
  .loop (&5 ≺ &3 ⋏ .not (&7 ≐ #0)) (ifArg &3 &4 &5 6 ;; .call 7 .ground [&6, &1 ⊟ #1] ;; 5 ≔ &5 ⊞ #1) ;; 0 ≔ &7)

def typeHere : Stmt := .ite (&16 ≐ #0 ⋎ .shr 62 (L .nd &7) ≐ #1) (typeAt 12 7 8 9 10) (12 ≔ &16)

/-- Locals: 0 term, 1 cell, 2 top, 3 argument base, 4 arguments left, 5 head, 6 node, 7 to 10 type of the head (term,
frame, levels, mode), 11 proof arguments. -/
def inferappP : Stmt :=
  3 ≔ C 3 ;; 4 ≔ #0 ;; 5 ≔ &0 ;; 6 ≔ L .nd &0 ;; 8 ≔ &2 ;; 10 ≔ #2 ;; 11 ≔ #0 ;; 16 ≔ #0 ;;
  .loop (&6 ≺ #(2 ^ 62)) (need (&3 ⊞ &4 ≺ #(2 ^ 31)) ;; .store .st (&3 ⊞ &4) (argE &6) ;; 4 ≔ &4 ⊞ #1 ;;
    5 ≔ fnE &6 ;; 6 ≔ L .nd &5) ;;
  need (&3 ⊞ &4 ≺ #(2 ^ 31)) ;; .store .gl #3 (&3 ⊞ &4) ;;
  .ite (.shr 58 &6 ≐ #50)
    (.call 9 .see [&5] ;; .call 9 .levels [listE &6, me] ;; .call 9 .conty [idxE &6, &9] ;;
      7 ≔ L .ct (L .ci (idxE &6)) ;; .call 15 .instkey [&9] ;; need (&8 ≺ #(2 ^ 30)) ;; .store .cx &8 (cell &15 #0) ;;
      8 ≔ &8 ⊞ #1 ;; mkcappP.proofs 11 (idxE &6) 12 ;; 11 ≔ .low 48 &11)
  (.ite (.shr 62 &6 ≐ #1)
    (.call 16 .lamok [&5, &1, &2] ;; .call 12 .eval [&5, &1, me, &2] ;; enterAt 12 7 8 9 6 ;;
      10 ≔ #1 ;; .ite (&7 ≐ &5) (.call 15 .ground [&16, #3] ;; when (&15 ≐ #0) (16 ≔ #0)) (16 ≔ #0))
    (.call 12 .infer [&5, &1, &2] ;; openFn 12 7 8 9 10)) ;;
  .loop (.not (&4 ≐ #0))
    (4 ≔ &4 ⊟ #1 ;; 13 ≔ L .st (&3 ⊞ &4) ;;
      when (.not (.shr 62 (L .nd &7) ≐ &10))
        (typeHere ;; 16 ≔ #0 ;; openFn 12 7 8 9 10) ;;
      6 ≔ L .nd &7 ;; against &13 (L .nd &13) &1 (fnE &6) &8 &9 12 12 ;; 7 ≔ argE &6 ;;
      .ite (reads0 (L .mk &7)) (.ite (.low 1 &11 ≐ #0) (fetch 14 12 &13 &1 me &8) (14 ≔ #1))
        (14 ≔ #0) ;;
      need (&8 ≺ #(2 ^ 30)) ;; .call 15 .scope [scopeOf &8, &14] ;; .store .cx &8 (cell &15 &14) ;;
      8 ≔ &8 ⊞ #1 ;; 11 ≔ .shr 1 &11) ;;
  typeHere ;;
  .store .gl #3 &3 ;; 0 ≔ &12

def sortVal (x : Nat) (l : Exp) : Stmt := .call x .intern [#(2 ^ 28), l, #0, #0, #0]

def imaxP : Stmt :=
  need (isKind &0 1 ⋏ isKind &1 1) ;; .call 2 .lnode [#3, L .va &0, L .va &1] ;; sortVal 0 (&2)

def sortOf (x : Nat) (e top : Exp) : Stmt :=
  typeofS x e top ;; when (.not (isKind &x 1)) (whnfS x top) ;; must (isKind &x 1) (formE &x)

def openHere : Stmt :=
  when (.not (.shr 62 (L .nd &7) ≐ &10)) (typeAt 12 7 8 9 10 ;; openFn 12 7 8 9 10)

def bindArg : Stmt :=
  need (&8 ≺ #(2 ^ 30)) ;; .call 15 .scope [scopeOf &8, &14] ;; .store .cx &8 (cell &15 &14) ;; 7 ≔ argE (L .nd &7) ;;
  8 ≔ &8 ⊞ #1

def headConst (a l top : Exp) : Stmt :=
  .call 9 .conty [a, l] ;; 7 ≔ L .ct (L .ci a) ;; .call 15 .instkey [&9] ;; need (top ≺ #(2 ^ 30)) ;;
  .store .cx top (cell &15 #0) ;; 8 ≔ top ⊞ #1 ;; 10 ≔ #2

def pastArgs (v : Nat) : Stmt :=
  5 ≔ cntE &v ;; 6 ≔ L .vc &v ;; 3 ≔ #0 ;; .loop (&3 ≺ &5) (openHere ;; ifArg &5 &6 &3 14 ;; bindArg ;; 3 ≔ &3 ⊞ #1)

def fresh (y D k : Nat) : Stmt :=
  when (&k ≺ .low 16 (L .vh &D)) (k ≔ .low 16 (L .vh &D)) ;; need (&k ≺ #(2 ^ 16 - 1)) ;;
  .call y .intern [#(5 * 2 ^ 28) ⊞ (&k ⊞ #1), &D, &k, #0, #0]

def typeofNew : Stmt :=
  2 ≔ .shr 28 (L .vh &0) ;;
  .ite (&2 ≐ #8) (need (L .va &0 ≺ #(2 ^ 31)) ;; headConst (L .va &0) (L .vb &0) (&1) ;; pastArgs 0 ;;
    typeAt 12 7 8 9 10 ;; 0 ≔ &12) (
  .ite (&2 ≐ #9) (typeofS 12 (L .va &0) (&1) ;; 8 ≔ &1 ;; openFn 12 7 8 9 10 ;; pastArgs 0 ;; typeAt 12 7 8 9 10 ;;
    0 ≔ &12) (
  .ite (&2 ≐ #5) (0 ≔ L .va &0) (
  .ite (&2 ≐ #6) (.call 0 .intern [#(11 * 2 ^ 28) ⊞ .low 16 (L .vh &0), &0, #0, #0, #0]) (
  .ite (&2 ≐ #7) (.call 3 .dom [&0, &1] ;; sortOf 4 (&3) (&1) ;; 5 ≔ .low 16 (L .vh &0) ;; fresh 6 3 5 ;;
    .call 7 .cod [&0, &6, &1] ;; sortOf 11 (&7) (&1) ;; .call 0 .imax [&4, &11]) (
  .ite (&2 ≐ #10) (typeofS 3 (L .vc &0) (&1) ;; .call 0 .projty [L .va &0, L .vb &0, L .vc &0, &3, &1]) (
  .ite (&2 ≐ #1) (.call 2 .lnode [#0, L .va &0, #0] ;; sortVal 0 (&2)) (
  .ite (&2 ≐ #2 ⋎ &2 ≐ #3 ⋎ &2 ≐ #4) (3 ≔ L .gl (&2 ⊞ #14) ;;
    .ite (&3 ≐ #0) (0 ≔ #0) (.call 0 .mkcapp [&3, #0, C 3, #0])) (0 ≔ #0))))))))

def typeofP : Stmt :=
  3 ≔ L .m4 &0 ;; .ite (.not (&3 ≐ #0)) (0 ≔ &3) (16 ≔ &0 ;; typeofNew ;; when (#1 ≺ &16 ⋏ .not (&0 ≐ #0)) (.store .m4 &16 &0))

def fieldOk : Stmt :=
  need (&10 ≐ #2) ;; when (.not (.low 1 (L .rr (&13 ⊞ #3)) ≐ #1))
    (.call 12 .eval [fnE (L .nd &7), &8, &9, &8] ;; sortOf 12 (&12) (&8) ;; .ite (L .va &12 ≐ #0) .skip (fault ;; .refuse))
where
  fault : Stmt := when (.not (&3 ≺ &1) ⋎ .low 1 (L .mk (argE (L .nd &7))) ≐ #1)
    (typeofS 12 (&11) (&8) ;; need (isKind &12 1 ⋏ L .va &12 ≐ #0) ;; .store .gl #reason #1)

def projtyP : Stmt :=
  11 ≔ &3 ;; whnfS 11 (&4) ;; 13 ≔ .mul (L .ci &0) #4 ;;
  must (isKind &11 8 ⋏ L .va &11 ≐ &0) (formE &11) ;;
  .ite (L .rr &13 ≐ #0 ⋏ .not (L .rr (&13 ⊞ #1) ≐ #0) ⋏ cntE &11 ≐ L .rr (&13 ⊞ #2)) .skip
    (must (L .dw (L .gc (.mul (L .ci &0) #16 ⊟ #12)) ≐ #1) #1 ;; .refuse) ;;
  headConst (L .rr (&13 ⊞ #1) ⊟ #1) (L .vb &11) (&4) ;; pastArgs 11 ;; 3 ≔ #0 ;;
  .loop (&3 ≺ &1) (openHere ;; fieldOk ;; 5 ≔ C 3 ;; .store .st &5 &2 ;;
    .call 14 .intern [#(10 * 2 ^ 28 + 2 ^ 16) ⊞ .low 16 (L .vh &2), &0, &3, &5, #1] ;; bindArg ;; 3 ≔ &3 ⊞ #1) ;;
  openHere ;; fieldOk ;; .call 0 .eval [fnE (L .nd &7), &8, &9, &8]

def inferX (X : Fn → Stmt) : Fn → Stmt
  | .infer => inferP | .typed => typedP | .inferapp => inferappP | .check => checkP | .checkin => checkinP
  | .lamok => lamokP | .sort => sortP | .letv => letvP | .push => pushP | .pushvar => pushvarP | .owe => oweP | .exact => exactP
  | .ground => groundP
  | .base => baseP | .typeof => typeofP | .imax => imaxP | .projty => projtyP
  | f => X f

def inferProg (X : Fn → Stmt) : Fn → Stmt := prog (inferX X)

end Soulgem.R
