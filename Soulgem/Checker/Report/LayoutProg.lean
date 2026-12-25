module

public import Soulgem.Checker.Report.Short
public import Soulgem.Checker.Report.Layout
meta import Soulgem.Checker.Report.Shorten
public meta import Soulgem.Checker.Report.Layout

@[expose] public section

namespace Soulgem.Layout

open R (Exp Cnd Stmt need)

set_option maxRecDepth 1000000 in
def ruleShort : R.Short 10 rule := short% 10 250 rule

def checkAll : Stmt :=
  0 ≔ n 0 ;; .loop (.lt j nodes) (ruleShort.code ;; 0 ≔ .add j (n 1)) ;;
  need (.lt nodes (n (2 ^ 32)) ⋏ .lt root nodes ⋏ kind root ≐ n 11)

def countAll : Stmt :=
  0 ≔ n 0 ;; 5 ≔ n 0 ;;
  .loop (.lt j entries) (.ite (named j) (5 ≔ .add &5 (n 1)) .skip ;; 0 ≔ .add j (n 1)) ;;
  need (fC (item 0 root) ≐ &5)

def push : List Nat → Stmt
  | [] => .skip
  | p :: ps => need (.lt (item p &4) &4) ;; poke 58 &3 (item p &4) ;; 3 ≔ .add &3 (n 1) ;; push ps

def printStep : Stmt :=
  need (.lt &3 (n (2 ^ 31)) ⋏ .lt &2 (n (2 ^ 31))) ;; 3 ≔ .sub &3 (n 1) ;; 4 ≔ peek 58 &3 ;;
  .ite (.lt &4 (n 128))
    (.ite (&4 ≐ n 0) .skip (poke 59 &2 &4 ;; 2 ≔ .add &2 (n 1)))
    (push ([9, 8, 7, 6, 5, 4, 3, 2, 1, 0]))

def print : Stmt :=
  2 ≔ n 0 ;; poke 58 (n 0) root ;; 3 ≔ n 1 ;; .loop (.not (&3 ≐ n 0)) printStep

def program : Stmt := checkAll ;; countAll ;; print

end Soulgem.Layout
