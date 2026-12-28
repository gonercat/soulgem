module

public import Soulgem.Theory.Native.CredProg
public import Soulgem.Checker.Records.Prog

@[expose] public section

namespace Soulgem.R

def anyRow : Exp := epochRowE #(2 ^ 32 - 1)

/-- After a no the equalities that were left open are dropped, and with them all values. -/
def afreshP : Stmt :=
  9 ≔ C 3 ;; .call 6 .reset [] ;; .store .gl #3 &9 ;; need (.not (anyRow ≺ C 96)) ;; .store .gl #96 anyRow

/-- Locals: 0 type, 1 term, 2 empty level list, 3 value of the type, 4 pair, 5 answer. -/
def nshutP : Stmt :=
  need (closedE &0) ;; need (closedE &1) ;; need (L .dw &2 ≐ #0) ;; .call 3 .self [&2] ;; .call 4 .base [&3] ;;
  .call 4 .sort [&0, #1, #border] ;; .call 3 .eval [&0, #1, me, #border] ;; .call 4 .check [&1, #1, &3, #border] ;;
  5 ≔ #1 ;; 4 ≔ #0 ;;
  .loop (&4 ≺ C 8) (sameP 6 (L .oa &4) (L .ob &4) 7 8 ;; when (&6 ≐ #0) (5 ≔ #0) ;; 4 ≔ &4 ⊞ #1) ;; when (&5 ≐ #0) afreshP ;; 0 ≔ &5

end Soulgem.R
