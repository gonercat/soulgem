module

public import Soulgem.Checker.Evaluate.Evaluator

@[expose] public section

namespace Soulgem.R

def piC (t : Exp) : Cnd := .shr 62 (L .nd t) ≐ #2

def headP : Stmt :=
  10 ≔ #0 ;; 13 ≔ #0 ;; 12 ≔ L .nd &6 ;;
  .ite (.shr 58 &12 ≐ #50) (10 ≔ L .ci (idxE &12) ;; 9 ≔ L .ct &10 ;;
    when (L .dw (L .cl &10) ≐ #1 ⋏ L .dw (listE &12) ≐ #1 ⋏ L .dw (listE &12 ⊞ #1) ≐ #0)
      (13 ≔ L .dw (L .cl &10 ⊞ #1) ⊞ #(2 ^ 31))) (
  when (.shr 58 &12 ≐ #48 ⋏ .not (idxE &12 ≺ &8) ⋏ idxE &12 ≺ &8 ⊞ &5) (
    10 ≔ #1 ;; 11 ≔ &8 ⊞ &5 ⊟ (idxE &12 ⊞ #1) ;; 9 ≔ &2 ;;
    .loop (.not (&11 ≐ #0)) (9 ≔ argE (L .nd &9) ;; 11 ≔ &11 ⊟ #1) ;;
    9 ≔ fnE (L .nd &9)))

def domP : Stmt :=
  7 ≔ #0 ;; 8 ≔ #0 ;;
  .loop (piC &6 ⋏ &8 ≺ #1024) (6 ≔ argE (L .nd &6) ;; 8 ≔ &8 ⊞ #1) ;;
  .loop (L .nd &6 ≺ #(2 ^ 62) ⋏ &7 ≺ #1024) (6 ≔ fnE (L .nd &6) ;; 7 ≔ &7 ⊞ #1) ;;
  headP ;;
  .loop (.not (&7 ≐ #0) ⋏ piC &9) (9 ≔ argE (L .nd &9) ;; 7 ≔ &7 ⊟ #1) ;;
  12 ≔ L .nd &9 ;;
  when (.not (&7 ≐ #0 ⋏ .shr 58 &12 ≐ #49 ⋏ (idxE &12 ≐ #0 ⋎ .shr 31 &13 ≐ #1 ⋏ .shr 31 (L .rl (idxE &12)) ≐ &13))) (10 ≔ #0)

/-- Format 3.1.0 (counter 147) gets no marks: its recursors may look at a proof. -/
def marksP : Stmt :=
  1 ≔ L .ci &0 ;;
  when (L .pr &1 ≐ #0) (
    2 ≔ L .ct &1 ;; 4 ≔ &2 ;;
    when (.not (&1 ≐ #0) ⋏ .not (C 147 ≐ #310))
      (.loop (piC &4 ⋏ &5 ≺ #48) (6 ≔ fnE (L .nd &4) ;; domP ;;
        when (.not (&10 ≐ #0)) (3 ≔ &3 ⊞ .shlv #1 &5) ;; 4 ≔ argE (L .nd &4) ;; 5 ≔ &5 ⊞ #1)) ;;
    .store .pr &1 (&3 ⊞ #(2 ^ 59)))

end Soulgem.R
