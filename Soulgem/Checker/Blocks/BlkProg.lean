module

public import Soulgem.Checker.Infer.Prog
public import Soulgem.Checker.Blocks.CmpProg

@[expose] public section

namespace Soulgem.R.Blk

def below (t n : Exp) : Stmt :=
  need (t ≺ #(2 ^ 31) ⋏ keptE t ⋏ .not (L .nd t ≐ #0)) ;; 7 ≔ L .mk t ;;
  .ite (wideE &7) (need (.not (n ≺ rangeE &7))) (need (.not (n ≺ #30) ⋎ .shrv (.low 30 &7) n ≐ #0))

def sorted (t l : Exp) : Stmt :=
  below t (&1) ;; need (l ≺ #(2 ^ 31) ⋏ keptE l ⋏ .shr 58 (L .nd l) ≐ #49) ;; .call 5 .sort [t, &1 ⊞ #1, #border] ;;
  need (isKind &5 1) ;; .call 6 .linst [idxE (L .nd l), me] ;; .call 6 .leqv [L .va &5, &6] ;; need (&6 ≐ #1)

def bounded : Stmt :=
  need (&4 ≺ #(2 ^ 31) ⋏ keptE (&4) ⋏ .shr 58 (L .nd &4) ≐ #49) ;; .call 5 .linst [idxE (L .nd &3), me] ;;
  .call 6 .linst [idxE (L .nd &4), me] ;; .call 7 .lle [&5, &6] ;;
  when (.not (&7 ≐ #1)) (.call 7 .lle [&6, #0] ;; need (&7 ≐ #1))

def inList (t : Exp) : Stmt := need (L .rn t ≺ L .bs #1 ⋏ L .bs (L .bs #2 ⊞ .shl 2 (L .rn t)) ≐ t)

abbrev noBound : Nat := 2 ^ 31

def stepP : Stmt :=
  .ite (&0 ≐ #3) (below (&2) (&1) ;; .call 5 .infer [&2, &1 ⊞ #1, #border] ;; 0 ≔ &1) (
  sorted (&2) (&3) ;;
  .ite (&0 ≐ #1) (when (.not (&4 ≐ #noBound)) bounded ;; .call 5 .pushvar [&2, &1 ⊞ #1, #border] ;; 0 ≔ &1 ⊞ #1) (
  when (.not (&0 ≐ #2)) (sorted (&4) (&3) ;; .call 5 .eval [&2, &1 ⊞ #1, me, #border] ;;
    .call 6 .eval [&4, &1 ⊞ #1, me, #border] ;; .call 7 .owe [&5, &6]) ;;
  0 ≔ &1))

/-- Locals: 0 kind, 1 count, 2 term, 3 sort, 4 term. Kinds: 0 pop, 1 bind, 2 sort, 3 is-type, else equal type. -/
def bstepP : Stmt :=
  .ite (&0 ≐ #0) (need (&2 ≺ &1 ⊞ #1) ;; 0 ≔ &2) (inList (&2) ;; when (.not (&0 ≺ #4)) (inList (&4)) ;; stepP)

end Soulgem.R.Blk
