module

public import Soulgem.Checker.Evaluate.Evaluator

/-! A stored level is a tree over smaller ids; equal levels get one id. -/

@[expose] public section

namespace Soulgem.R.Levels


/-- Every write into a table of levels is marked, so that only marked places need emptying. -/
def noteAt (i : Exp) : Stmt := .store .lz (.shr 7 i) #1

def stow (c : Col) (k x : Nat) (e : Exp) : Stmt := need (&x ≺ #(2 ^ k)) ;; noteAt &x ;; .store c &x e

/-- Kind of a node word: 0 successor, 1 parameter, 2 `max`, 3 `imax`; its fields. Id 0 is level 0. -/
def kindE (w : Exp) : Exp := .shr 62 w
def orE (a b : Exp) : Exp := .or a b

def maxWork : Nat := 2 ^ 16
def maxTests : Nat := 2 ^ 22
def maxLevels : Nat := 2 ^ 15

/-- Parameter numbers are below this less one: a set of up to six is a word whose digits are the numbers plus 1. -/
def maxParam : Nat := 2 ^ 10

def withE (a p : Exp) : Exp := .or a (.shlv #1 p)

/-- Locals: 0 level, 2 parameter + 1 at value `2 ^ 32` or 0, 3 parameters at 1, 1 these modulo 64. -/
def lvalP : Stmt :=
  .ite (.and &1 (L .la &0) ≐ #0) (0 ≔ L .lh &0) (
  4 ≔ L .ln &0 ;;
  .ite (kindE &4 ≐ #0) (.call 0 .lval [fnE &4, &1, &2, &3] ;; 0 ≔ &0 ⊞ #1) (
  .ite (kindE &4 ≐ #1) (.ite (fnE &4 ⊞ #1 ≐ &2) (0 ≔ #(2 ^ 32)) (
    .loop (.not (&3 ≐ #0) ⋏ .not (.low 10 &3 ≐ fnE &4 ⊞ #1)) (3 ≔ .shr 10 &3) ;; .ite (&3 ≐ #0) (0 ≔ #0) (0 ≔ #1))) (
  .call 5 .lval [argE &4, &1, &2, &3] ;;
  .ite (kindE &4 ≐ #3 ⋏ &5 ≐ #0) (0 ≔ #0)
    (.call 0 .lval [fnE &4, &1, &2, &3] ;; when (&0 ≺ &5) (0 ≔ &5)))))

def lbelowP : Stmt :=
  7 ≔ L .lc &4 ⊞ #1 ;; need (&7 ≺ &5) ;; 5 ≔ .sub &5 &7 ;;
  .ite (&0 ≐ #0) (.call 7 .lval [&4, &2, #0, &3] ;; .ite (&7 ≺ &1) (0 ≔ #0) (0 ≔ &5)) (
  6 ≔ L .ln &0 ;;
  .ite (kindE &6 ≐ #0) (.call 0 .lbelow [fnE &6, &1 ⊞ #1, &2, &3, &4, &5]) (
  .ite (kindE &6 ≐ #1) (
    .call 7 .lval [&0, &2, #0, &3] ;; 8 ≔ &1 ;; when (&7 ≐ #0) (.call 8 .lval [&4, &2, #0, &3]) ;;
    .ite (&8 ≺ &1) (0 ≔ #0) (
    .call 8 .lval [&4, withE &2 (fnE &6), fnE &6 ⊞ #1, &3] ;; .ite (&8 ≺ #(2 ^ 32) ⊞ &1) (0 ≔ #0) (0 ≔ &5))) (
  .call 5 .lbelow [argE &6, &1, &2, &3, &4, &5] ;;
  .ite (&5 ≐ #0) (0 ≔ #0) (
  7 ≔ #1 ;; when (kindE &6 ≐ #3) (.call 7 .lval [argE &6, &2, #0, &3]) ;;
  .ite (&7 ≐ #0) (.call 0 .lunless [fnE &6, &1, &2, &3, &4, &5, argE &6]) (.call 0 .lbelow [fnE &6, &1, &2, &3, &4, &5])))))

def lunlessP : Stmt :=
  7 ≔ L .ln &6 ;;
  .ite (&6 ≐ #0 ⋎ kindE &7 ≐ #0) (0 ≔ &5) (
  .ite (kindE &7 ≐ #1) (need (&3 ≺ #(2 ^ 54)) ;;
    .call 0 .lbelow [&0, &1, withE &2 (fnE &7), .shl 10 &3 ⊞ fnE &7 ⊞ #1, &4, &5]) (
  when (kindE &7 ≐ #2) (.call 5 .lunless [&0, &1, &2, &3, &4, &5, fnE &7]) ;;
  .ite (&5 ≐ #0) (0 ≔ #0) (.call 0 .lunless [&0, &1, &2, &3, &4, &5, argE &7])))

def lleP : Stmt :=
  .ite (&0 ≐ &1) (0 ≔ #1) (.call 2 .lbelow [&0, #0, #0, #0, &1, #maxTests] ;; .ite (&2 ≐ #0) (0 ≔ #0) (0 ≔ #1))

def leqvP : Stmt := .call 2 .lle [&0, &1] ;; .ite (&2 ≐ #1) (.call 0 .lle [&1, &0]) (0 ≔ #0)

def may (a b : Exp) : Cnd :=
  .and (L .la a) (L .la b) ≐ L .la a ⋏ .and (L .lq a) (L .lq b) ≐ L .lq a ⋏ .not (L .lh b ≺ L .lh a)


def wordE : Exp := .shl 62 &0 ⊞ .shl 31 &1 ⊞ &2
def slotE (h all p : Exp) : Exp := .shr 48 (.mul (.xor (.mul (.xor (.mul h #k1) all) #k1) p) #k1)

def probe : Stmt :=
  .loop (&11 ≐ #0) (12 ≔ L .lo &10 ;;
    .ite (&12 ≐ #0) (stow .lo 16 10 &9 ;; .store .gl #32 (&9 ⊞ #1) ;; 11 ≔ &9) (
    when (L .lh &12 ≐ &8 ⋏ L .la &12 ≐ &4 ⋏ L .lq &12 ≐ &14) (.ite (L .ln &12 ≐ &3) (11 ≔ &12) (
      .call 13 .leqv [&12, &9] ;; when (&13 ≐ #1) (11 ≔ &12))) ;;
    10 ≔ .low 16 (&10 ⊞ #1)))

def keep : Stmt :=
  9 ≔ C 32 ;; need (&9 ≺ #maxLevels ⋏ &7 ≺ #maxWork) ;;
  .store .ln &9 &3 ;; .store .la &9 &4 ;; .store .lc &9 &7 ;;
  .store .lh &9 &8 ;; .store .lp &9 &13 ;; .store .lq &9 &14 ;;
  10 ≔ slotE &8 &4 &14 ;; 11 ≔ #0 ;;
  probe ;; 0 ≔ &11

/-- Locals: 0 kind, 1 2 fields; 3 word, 4 parameters modulo 64, 7 size, 8 value at 0, 9 new id, 10 slot, 11 result. -/
def lmakeP : Stmt :=
  .ite (&0 ≐ #3 ⋏ &2 ≐ #0) (0 ≔ #0) (
  11 ≔ #0 ;; when (#1 ≺ &0 ⋏ may &1 &2) (.call 11 .lle [&1, &2]) ;; .ite (&11 ≐ #1) (0 ≔ &2) (
  when (&0 ≐ #2 ⋏ may &2 &1) (.call 11 .lle [&2, &1]) ;; .ite (&11 ≐ #1) (0 ≔ &1) (
  3 ≔ wordE ;;
  .ite (&0 ≐ #1) (4 ≔ .shlv #1 &1 ;; 7 ≔ #1 ;; 8 ≔ #0 ;; 13 ≔ #0 ;; 14 ≔ #0) (
  .ite (&0 ≐ #0) (4 ≔ L .la &1 ;; 7 ≔ L .lc &1 ⊞ #1 ;; 8 ≔ L .lh &1 ⊞ #1 ;;
    13 ≔ &4 ;; 14 ≔ L .lp &1) (
  4 ≔ orE (L .la &1) (L .la &2) ;;
  7 ≔ L .lc &1 ⊞ L .lc &2 ⊞ #1 ;; 13 ≔ orE (L .lp &1) (L .lp &2) ;; 14 ≔ orE (L .lq &1) (L .lq &2) ;;
  8 ≔ L .lh &2 ;; when (.not (&0 ≐ #3 ⋏ &8 ≐ #0) ⋏ &8 ≺ L .lh &1) (8 ≔ L .lh &1))) ;;
  keep)))

def lnodeP : Stmt :=
  3 ≔ wordE ;; 4 ≔ .shr 50 (.mul &3 #k1) ;;
  .ite (.not (&3 ≐ #0) ⋏ L .lm &4 ≐ &3) (0 ≔ L .ov &4)
    (.call 0 .lmake [&0, &1, &2] ;; stow .lm 14 4 &3 ;; .store .ov &4 &0)

def linstP : Stmt :=
  when (.not (&0 ≐ #0)) (
  2 ≔ L .rl &0 ;;
  .ite (kindE &2 ≐ #1) (
    4 ≔ L .ip &1 ;; 5 ≔ #1 ;; 6 ≔ L .dw &4 ;; must (#0 ≺ &6) #1 ;;
    .loop (.not (L .dw (&4 ⊞ &5) ≐ fnE &2)) (must (&5 ≺ &6) #1 ;; 5 ≔ &5 ⊞ #1) ;;
    0 ≔ L .li (L .il &1 ⊞ &5)) (
  .call 3 .linst [fnE &2, &1] ;;
  .ite (kindE &2 ≐ #0) (.call 0 .lnode [#0, &3, #0])
    (.call 0 .linst [argE &2, &1] ;; .call 0 .lnode [kindE &2, &3, &0])))

def maxRoom : Nat := 2 ^ 19

def fill (body : Stmt) : Stmt :=
  6 ≔ #0 ;; 7 ≔ &4 ;;
  .loop (&6 ≺ &4) (6 ≔ &6 ⊞ #1 ;; body ;;
    .store .li (&5 ⊞ &6) &8 ;; 7 ≔ .mul (.xor &7 &8) #k1 ;; 7 ≔ .xor &7 (.shr 29 &7)) ;;
  .store .li &5 &4

def seek : Stmt :=
  .loop (&10 ≐ #0) (11 ≔ L .lx &9 ;;
    .ite (&11 ≐ #0) (stow .lx 19 9 &5 ;; .store .gl #33 (&5 ⊞ &4 ⊞ #1) ;; 10 ≔ &5) (
    6 ≔ #0 ;; .loop (.not (&4 ≺ &6) ⋏ L .li (&11 ⊞ &6) ≐ L .li (&5 ⊞ &6)) (6 ≔ &6 ⊞ #1) ;;
    .ite (&4 ≺ &6) (10 ≔ &11) (9 ≔ .low 19 (&9 ⊞ #1))))

def put (body : Stmt) : Stmt :=
  5 ≔ C 33 ;; need (&5 ⊞ &4 ≺ #maxRoom) ;; fill body ;; 9 ≔ .shr 45 (.mul &7 #k1) ;; 10 ≔ #0 ;; seek

def levelsP : Stmt :=
  .ite (L .dw &0 ≐ #0) (0 ≔ #0) (
  2 ≔ .shl 32 &0 ⊞ &1 ;; 3 ≔ .shr 52 (.mul &2 #k1) ;;
  .ite (.not (&2 ≐ #0) ⋏ L .lk &3 ≐ &2) (0 ≔ L .lr &3) (.call 0 .levmiss [&0, &1, &2, &3]))

def levmissP : Stmt :=
  need (&1 ≺ C 34) ;; 4 ≔ L .dw &0 ;;
  put (8 ≔ L .dw (&0 ⊞ &6) ;; need (&8 ≺ C 35) ;; .call 8 .linst [&8, &1]) ;;
  stow .lk 12 3 &2 ;; .store .lr &3 &10 ;; 0 ≔ &10

def lrowP : Stmt := 4 ≔ &0 ;; put (8 ≔ L .rp (&6 ⊟ #1) ;; need (&8 ≺ C 32)) ;; 0 ≔ &10

def maxInst : Nat := 2 ^ 17

def instP : Stmt :=
  must (L .dw &0 ≐ L .li &1) #1 ;;
  .ite (L .li &1 ≐ #0) (0 ≔ #1) (
  2 ≔ .shr 46 (.mul (.shl 32 &1 ⊞ &0) #k1) ;; 3 ≔ #0 ;;
  .loop (&3 ≐ #0) (4 ≔ L .lj &2 ;;
    .ite (&4 ≐ #0) (3 ≔ C 34 ;; need (&3 ≺ #maxInst) ;; stow .lj 18 2 &3 ;; .store .ip &3 &0 ;; .store .il &3 &1 ;;
      .store .gl #34 (&3 ⊞ #1))
    (.ite (L .ip &4 ≐ &0 ⋏ L .il &4 ≐ &1) (3 ≔ &4) (2 ≔ .low 18 (&2 ⊞ #1)))) ;;
  0 ≔ &3)

def selfP : Stmt :=
  4 ≔ L .dw &0 ;; need (&4 ≺ #maxParam) ;; 1 ≔ #0 ;;
  .loop (&1 ≺ &4) (1 ≔ &1 ⊞ #1 ;; 2 ≔ &1 ;;
    .loop (&2 ≺ &4) (2 ≔ &2 ⊞ #1 ;; must (.not (L .dw (&0 ⊞ &1) ≐ L .dw (&0 ⊞ &2))) #1)) ;;
  .ite (&4 ≐ #0) (0 ≔ #1) (
  put (.call 8 .lnode [#1, .sub &6 #1, #0]) ;; .call 0 .inst [&0, &10])

def instkeyP : Stmt :=
  1 ≔ L .ik &0 ;;
  .ite (C 4 ≺ &1) (0 ≔ &1) (
  need (&0 ≺ C 34) ;; add)
where
  add : Stmt := 1 ≔ C 2 ⊞ #1 ;; need (&1 ≺ #(2 ^ 32)) ;; .store .gl #2 &1 ;; .store .ik &0 &1 ;; 0 ≔ &1

def prog : Fn → Stmt
  | .lval => lvalP | .lbelow => lbelowP | .lunless => lunlessP | .leqv => leqvP | .lle => lleP | .lmake => lmakeP | .lnode => lnodeP | .linst => linstP
  | .levels => levelsP | .levmiss => levmissP | .instkey => instkeyP | .inst => instP | .self => selfP | .lrow => lrowP
  | _ => .skip

end Soulgem.R.Levels
