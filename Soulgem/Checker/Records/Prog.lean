module

public import Soulgem.Checker.Infer.Prog

@[expose] public section

namespace Soulgem.R

def epochRowE (r : Exp) : Exp := .shl 32 (C 4) ⊞ r

def note (a : Exp) (r : Nat) : Stmt :=
  r ≔ L .ci a ;; need (.not (&r ≐ #0) ⋏ epochRowE &r ≺ C 96) ;; when (.not (L .co &r ≐ #0)) (.store .gl #97 (C 4))

def noteLit (k : Exp) (r : Nat) : Stmt :=
  r ≔ L .gl (#100 ⊞ k) ;; need (.not (.low 31 &r ≐ #0) ⋏ .not (C 96 ≺ epochRowE (.low 31 &r))) ;;
    when (.not (.shr 31 &r ≐ #0)) (.store .gl #97 (C 4))

def seeP : Stmt :=
  1 ≔ L .nd &0 ;; 2 ≔ .shr 58 &1 ;;
  .ite (&2 ≐ #50) (.call 3 .levels [listE &1, me] ;; note (idxE &1) 4) (
  .ite (&2 ≐ #49) (.call 3 .linst [idxE &1, me]) (
  .ite (&2 ≐ #52) (partE .jt .jw 3 1 0 ;; note &3 4)
    (need (&2 ≺ #56 ⋏ .not (&2 ≺ #53)) ;; noteLit (&2 ⊟ #53) 4)))

def contyP : Stmt :=
  2 ≔ L .ci &0 ;; need (.not (&2 ≐ #0)) ;; need (closedE (L .ct &2)) ;; .call 0 .inst [L .cl &2, &1]

def pathP : Stmt :=
  9 ≔ #1 ;; 11 ≔ #0 ;;
  .loop (&11 ≐ #0)
    (10 ≔ L .nd &8 ;; 12 ≔ L .rp &9 ;; 9 ≔ &9 ⊞ #1 ;;
      .ite (&10 ≺ #(3 * 2 ^ 62)) (.ite (&12 ≐ #0) (8 ≔ fnE &10) (8 ≔ argE &10)) (
      .ite (.shr 58 &10 ≐ #50) (11 ≔ L .ci (idxE &10) ;; need (.not (&11 ≐ #0))) (
      .ite (.shr 58 &10 ≐ #51) (need (&12 ≺ #3) ;;
        .ite (&8 ≺ #(2 ^ 30)) (8 ≔ L .lt (.mul (idxE &10) #3 ⊞ &12)) (8 ≔ L .wt (.mul (idxE &10) #3 ⊞ &12))) (
      need (.shr 58 &10 ≐ #52) ;;
        .ite (&12 ≐ #0)
          (.ite (&8 ≺ #(2 ^ 30)) (13 ≔ L .jt (.mul (idxE &10) #3)) (13 ≔ L .jw (.mul (idxE &10) #3)) ;;
            11 ≔ L .ci &13 ;; need (.not (&11 ≐ #0)))
          (.ite (&8 ≺ #(2 ^ 30)) (8 ≔ L .jt (.mul (idxE &10) #3 ⊞ #2)) (8 ≔ L .jw (.mul (idxE &10) #3 ⊞ #2))))))) ;;
  need (.not (L .co &11 ≐ #0))

/-- Locals: 1 kind, 2 type, 3 levels, 4 sort, 5 type as a value, 6 value, 8 start of the path. -/
def constP : Stmt :=
  2 ≔ L .ct &0 ;; 6 ≔ L .cp &0 ;; need (closedE &2) ;;
  .call 3 .self [L .cl &0] ;; .call 4 .base [&3] ;; .call 4 .sort [&2, #1, #border] ;;
  .ite (&1 ≐ #3 ⋎ &1 ≐ #7) (6 ≔ &2) (
    when (&1 ≐ #1) (must (L .va &4 ≐ #0) (formE &4)) ;;
    need (.not (&6 ≐ #0)) ;; 6 ≔ &6 ⊟ #1 ;; need (closedE &6) ;; .call 5 .eval [&2, #1, me, #border] ;;
    .call 7 .check [&6, #1, &5, #border]) ;;
  .ite (L .co &0 ≐ #0) (need (.not (&1 ≐ #7) ⋏ .not (C 97 ≐ C 4)))
    (.ite (&1 ≐ #7) .skip (.ite (L .rp #0 ≐ #0) (8 ≔ &2) (8 ≔ &6) ;; pathP))

def quotP : Stmt :=
  note (L .cp &0) 2 ;; need (.not (L .ci (L .cp &0) ≐ #0)) ;;
  .ite (L .co &0 ≐ #0) (need (.not (C 97 ≐ C 4))) (need (.not (L .co (L .ci (L .cp &0)) ≐ #0)))

def recordP : Stmt :=
  noPair ;; 1 ≔ L .ck &0 ;; need (&0 ≺ #(2 ^ 32) ⋏ .not (epochRowE &0 ≺ C 96) ⋏ .not (C 145 ≺ &0)) ;;
  need (.not (&1 ≐ #0) ⋏ &1 ≺ #8 ⋏ .not (&1 ≐ #2)) ;;
  need (L .ci (L .gc (.shl 4 &0 ⊟ #16)) ≐ &0) ;; .store .gl #96 (epochRowE &0) ;;
  .ite (&1 ≐ #6) quotP constP ;; .store .gl #98 &0 ;; .store .gl #99 (C 4)

/-- The value of the type of row `&0`, once it is seen to be a type; no row is marked for it. -/
def typingP : Stmt :=
  noPair ;; 2 ≔ L .ct &0 ;; need (&0 ≺ #(2 ^ 32) ⋏ .not (epochRowE &0 ≺ C 96) ⋏ &2 ≺ #(2 ^ 30) ⋏ &2 ≺ C 36 ⋏ .not (L .nd &2 ≐ #0) ⋏ .low 31 (L .mk &2) ≐ #0) ;;
  .store .gl #96 (epochRowE &0) ;; .call 3 .self [L .cl &0] ;; .call 4 .base [&3] ;; .call 4 .sort [&2, #1, #border] ;; .call 0 .eval [&2, #1, me, #border]

def markP : Stmt :=
  need (C 98 ≐ &0 ⋏ C 99 ≐ C 4 ⋏ &0 ≺ #(2 ^ 32)) ;; 1 ≔ #0 ;;
  .loop (&1 ≺ C 8) (.call 2 .eqsame [L .oa &1, L .ob &1] ;; need (.not (&2 ≐ #0)) ;; 1 ≔ &1 ⊞ #1) ;;
  .store .gl #8 #0 ;; .store .cm &0 #1

def recProg (X : Fn → Stmt) : Fn → Stmt
  | .see => seeP | .conty => contyP | .record => recordP | .mark => markP | .typing => typingP
  | f => X f

end Soulgem.R
