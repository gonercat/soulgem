module

public import Soulgem.Checker.Blocks.RecClass
public import Soulgem.Checker.Blocks.RecRule
public import Soulgem.Checker.Blocks.RecMinor
public import Soulgem.Checker.Blocks.BlkRest

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

/-! Cell 19 names the binder table, the group terms, the recursor levels and the sort of the motives. -/

def tabE : Exp := L .bs (at' (&0) 19)
def groupsE : Exp := at' (at' (&0) 19) 1
def lvlsE : Exp := at' (at' (&0) 19) 2
def sortE : Exp := at' (at' (&0) 19) 3
def recE (j : Exp) : Exp := L .bs (at' (&0) 10 ⊞ .shl 4 j ⊞ #2)
def minorE : Exp := L .bs (at' (&0) 16 ⊞ &17)

def groupCellsP : Stmt := pickP 6 (&5 ≐ #0) (&0) (at' (&0) 7 ⊞ .shl 4 (&5 ⊟ #1))

def classEnvP : Stmt :=
  8 ≔ at' (&0) 17 ;; 9 ≔ at' (&6) 4 ⊞ .shl 4 (&7) ;;
  .ite (&5 ≐ #0) (12 ≔ L .bs (at' (&0) 14 ⊞ &1) ;; 13 ≔ L .bs groupsE ;; 14 ≔ &1 ;; 15 ≔ at' (&6) 3)
    (12 ≔ L .bs (groupsE ⊞ &5) ;; 13 ≔ L .bs (&6) ;; 14 ≔ at' (&6) 1 ;; 15 ≔ at' (&6) 3 ⊞ at' (&0) 3 ;; instHeadP 18 (&6) (&12) (at' (&0) 13)) ;;
  16 ≔ gcE (at' (&9) 11) 9 ;; 17 ≔ L .bs (&8 ⊞ &5) ⊞ &7

def classesP (s : Stmt) : Stmt := forP 5 (at' (&0) 6 ⊞ #1) (groupCellsP ;; forP 7 (at' (&6) 3) (classEnvP ;; s))

def motiveSortP (U o : Exp) : Stmt :=
  need (nodeE U 49) ;; .ite (L .dw o ≐ L .dw (gcE (rowE (&0)) 5)) (need (idxE (L .nd U) ≐ #0))
    (need (.not (idxE (L .nd U) ≐ #0) ⋏ .shr 62 (L .rl (idxE (L .nd U))) ≐ #1 ⋏ fnE (L .rl (idxE (L .nd U))) ≐ L .dw (o ⊞ #1)))

def recStartP : Stmt :=
  ownHeadP 18 (&0) (L .bs groupsE) ;; when (lvlsE ≺ #(2 ^ 27)) (levelsP 18 lvlsE (&4)) ;;
  hint 18 ;; need (frameIs (&18) (L .bs (at' (&0) 14 ⊞ &1)) #0 #0 #0 #0 (&4)) ;; tele2P 19 2 (gcE (rowE (&0)) 6) (gcE (recE #0) 6) (&18) (&1) ;;
  alongP 22 2 (gcE (recE #0) 6) tabE (&3) ;; motiveSortP sortE (&4)

def minorsP : Stmt :=
  forP 18 (at' (&9) 3) (19 ≔ at' (&9) 4 ⊞ .shl 4 (&18) ;; 20 ≔ minorE ⊞ &18 ;; termP (L .bs (tabE ⊞ &1 ⊞ &2 ⊞ &20)) ;; minorP (L .bs (tabE ⊞ &1 ⊞ &2 ⊞ &20)))

def classTableP : Stmt :=
  termP (L .bs (tabE ⊞ &1 ⊞ &17)) ;; classAtP 18 (&17) (motiveP 22 (&18) (L .bs (tabE ⊞ &1 ⊞ &17)) (&19) (&16) (&20) (&21) sortE) ;; minorsP

def classRecP : Stmt :=
  (alongP 18 2 (gcE (recE (&17)) 6) tabE (&3) ;; classAtP 20 (&3 ⊟ &1) (typeEndP 24 (&20) (&19) (&21) (&16) (&22) (&23) (&3 ⊞ &16 ⊟ (&1 ⊞ &17)))) ;;
  rulesP (recE (&17)) (at' (&9) 4) minorE tabE (at' (&0) 10) lvlsE

def termsP : Stmt :=
  1 ≔ at' (&0) 1 ;; 2 ≔ at' (&0) 9 ;; 3 ≔ &1 ⊞ &2 ⊞ L .bs (at' (&0) 16 ⊞ &2) ;; 4 ≔ gcE (recE #0) 5 ;; recStartP ;; classesP classTableP ;; classesP classRecP

end Soulgem.R.Blk
