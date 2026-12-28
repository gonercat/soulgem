module

public import Soulgem.Checker.Blocks.BlkForm

@[expose] public section

namespace Soulgem.R.Blk

abbrev at' (e : Exp) (i : Nat) : Exp := L .bs (e ⊞ #i)

abbrev nth (e s : Exp) : Exp := e ⊞ .shl 4 s

def upto (i : Nat) (k : Exp) (s : Stmt) : Stmt := i ≔ #0 ;; .loop (&i ≺ k) (s ;; i ≔ &i ⊞ #1)

def sameP (i : Nat) (k a b : Exp) : Stmt := upto i k (need (L .bs (a ⊞ &i) ≐ L .bs (b ⊞ &i)))

def classP (x : Nat) (q g s k : Exp) : Stmt :=
  .ite (g ≐ #0) (need (s ≺ at' q 3 ⋏ k ≐ at' (nth (at' q 4) s) 1)) (
    x ≔ nth (at' q 7) (g ⊟ #1) ;; need (g ⊟ #1 ≺ at' q 6 ⋏ s ≺ at' (&x) 3 ⋏ k ≐ at' (nth (at' (&x) 4) s) 1))

def liftP (p g t d s : Exp) : Stmt :=
  need (p ≺ C 160 ⋏ s ≺ #(2 ^ 15 - 1) ⋏ d ≺ #(2 ^ 15) ⋏ L .xg p ≐ cell g t ⋏ .low 32 (L .xe p) ≐ .shl 17 d ⊞ .shl 2 (s ⊞ #1) ⊞ #3)

def argsP (t j n i : Nat) (k d kd r rows : Exp) : Stmt :=
  upto j k (n ≔ L .nd (&t) ;; need (&n ≺ #(2 ^ 62)) ;; onlyP i (argE (&n)) d kd r (L .bs (rows ⊞ &j)) 2 ;; t ≔ fnE (&n))

def endP : Stmt :=
  .ite (&13 ≐ #0) (onlyP 10 (at' (&0) 2) (&7) (&3) (&4) (at' (&0) 10) 1) (
    9 ≔ at' (&0) 2 ;; argsP 9 14 8 10 (at' (&0) 7) (&7) (&3) (&4) (at' (&0) 10) ;; 8 ≔ at' (&0) 5 ;;
    .ite (&13 ≐ #1)
      (10 ≔ L .nd (&9) ;; need (&8 ≺ &3 ⋏ .shr 58 (&10) ≐ #48 ⋏ idxE (&10) ≐ &7 ⊟ #1 ⊟ &8) ;; 10 ≔ L .bs (&4 ⊞ &8) ;;
        need (.not (&10 ≺ #(2 ^ 16))) ;; 14 ≔ .low 16 (&10) ;; 10 ≔ .shr 16 (&10) ;; 8 ≔ &10 ⊟ #1)
      (need (&13 ≐ #2) ;; 14 ≔ at' (&0) 6 ;; 8 ≔ &8 ⊞ #1 ;;
        liftP (at' (&0) 9) (L .bs (at' (at' (&0) 8) 6 ⊞ &14)) (&9) #0 (&7 ⊟ &12)) ;;
    classP 10 (&11) (&8) (&14) (at' (&0) 7))

/-- Locals: 0 form, 1 type, 2 variable count, 4 codes, 5 block, 6 group binders. Returns local 2. -/
def bformP : Stmt :=
  11 ≔ &5 ;; 12 ≔ &6 ;; 3 ≔ &2 ;; pisP ;; meetP 7 (&6) (at' (&0) 2) (at' (&0) 3) ;; 13 ≔ at' (&0) 4 ;;
  endP ;;
  .call 0 .bstep [#0, &7, &2, #0, #0]

def placesP : Stmt :=
  upto 11 (L .bs (&9)) (12 ≔ L .bs (at' (&9) 2 ⊞ &11) ;; 13 ≔ at' (&12) 4 ;;
    .ite (L .bs (&12) ≐ #0 ⋏ &13 ≐ #0) (need (L .bs (&10 ⊞ &4 ⊞ &11) ≐ #0)) (need (L .bs (&10 ⊞ &4 ⊞ &11) ≐ #1)) ;;
    when (.not (&13 ≺ #2)) (.call 13 .bplace [at' (&12) 8, at' (&12) 5, &4, &10, &5]))

def formsP : Stmt :=
  upto 11 (L .bs (&9)) (12 ≔ L .bs (&9) ⊟ #1 ⊟ &11 ;; .call 13 .bstep [#0, &13, &4 ⊞ &12, #0, #0] ;;
    .call 13 .bform [L .bs (at' (&9) 2 ⊞ &12), L .bs (at' (&9) 1 ⊞ .shl 1 (&12)), &13, #0, &10, &5, &4])

/-- Locals: 0 number of types, 2 codes, 3 sort of the types or 0, 4 number of variables, 5 block, 8 type. -/
def ctorP : Stmt :=
  10 ≔ at' (&9) 4 ;; sameP 11 (&4) (&10) (&2) ;;
  placesP ;;
  13 ≔ &4 ;; teleP 11 12 13 (at' (&9) 1) (L .bs (&9)) (&3) ;;
  .call 13 .bstep [#2, &13, at' (&9) 3, at' (&9) 8, #0] ;; need (&3 ≐ #noBound ⋎ at' (&9) 8 ≐ &3) ;;
  12 ≔ at' (&9) 3 ;; argsP 12 11 14 15 (at' (&8) 1) (&13) (&13) (&10) (at' (&9) 11) ;; 14 ≔ L .nd (&12) ;;
  need (.shr 58 (&14) ≐ #48 ⋏ idxE (&14) ≐ L .bs (&9) ⊞ (&0 ⊟ #1 ⊟ &6)) ;;
  formsP

/-- Locals: 0 number of types, 1 types, 2 codes, 3 sort of the types or 0, 4 number of variables, 5 block. Returns local 4. -/
def bgroupP : Stmt :=
  upto 6 (&0) (8 ≔ nth (&1) (&6) ;; upto 7 (at' (&8) 3) (9 ≔ nth (at' (&8) 4) (&7) ;; ctorP)) ;; 0 ≔ &4

def termP (t : Exp) : Stmt := need (t ≺ #(2 ^ 31) ⋏ keptE t ⋏ .not (L .nd t ≐ #0))

def closeP : Stmt :=
  upto 8 (&6) (need (L .bs (&3 ⊞ &8) ≺ #(2 ^ 17))) ;;
  9 ≔ at' (&0) 8 ;; 10 ≔ .shl 3 (&9) ;;
  need (&9 ≺ C 161 ⋏ L .we (&10 ⊞ #1) ≐ &7 ⋏ L .we (&10 ⊞ #2) ≐ #0 ⋏ L .we (&10 ⊞ #3) ≐ me ⋏ L .we (&10 ⊞ #4) ≐ me ⋏ L .we (&10 ⊞ #7) ≐ #0) ;;
  11 ≔ L .we (&10) ;;
  upto 8 (&7) (12 ≔ L .nd (&11) ;; 13 ≔ L .bs (&3 ⊞ (&2 ⊟ #1 ⊟ &8)) ;; need (&12 ≺ #(2 ^ 62) ⋏ .not (&13 ≺ #(2 ^ 17)) ⋏
    argE (&12) ≐ L .bs (at' (nth (at' (&4) 7) (.shr 16 (&13) ⊟ #2)) 6 ⊞ .low 16 (&13))) ;; 11 ≔ fnE (&12)) ;;
  upto 8 (at' (&0) 1) (12 ≔ L .bs (at' (&0) 7 ⊞ &8) ;; need (&12 ≺ C 160 ⋏
    L .xg (&12) ≐ cell (L .bs (at' (&0) 2 ⊞ &8)) (L .bs (at' (&5) 2 ⊞ &8)) ⋏ L .xe (&12) ≐ .shl 32 (&9) ⊞ #1))

def typesP (n p r : Exp) : Stmt :=
  upto 8 n (9 ≔ nth p (&8) ;; .call 13 .bstep [#1, &13, at' (&9) 6, at' (&9) 8, #noBound] ;; liftP (at' (&9) 7) (at' (&9) 0) (at' (&9) 6) #0 (&8) ;;
    onlyP 10 (at' (&9) 0) (&2) (&2) r (at' (&9) 10) 2)

/-- `&t` is applied to the first `k` terms of the table at `a`; `&t` becomes the head. `i` and `w` are clobbered. -/
def unappP (t i w : Nat) (k a : Exp) : Stmt :=
  upto i k (w ≔ L .nd (&t) ;; need (&w ≺ #(2 ^ 62) ⋏ argE (&w) ≐ L .bs (a ⊞ (k ⊟ #1 ⊟ &i))) ;; t ≔ fnE (&w))

def headsP : Stmt :=
  upto 10 (at' (&0) 3) (12 ≔ nth (at' (&5) 4) (&10) ;; 13 ≔ L .bs (at' (&0) 6 ⊞ &10) ;; termP (&13) ;;
    unappP 13 14 15 (at' (&0) 1) (at' (&0) 2) ;; need (&13 ≐ at' (&12) 13))

/-- Locals: 0 container applied to its arguments, 1 its index, 2 number of variables, 3 codes, 4 block. Returns local 2. -/
def bplaceP : Stmt :=
  5 ≔ nth (at' (&4) 7) (&1) ;; 6 ≔ at' (&4) 1 ⊞ at' (&4) 3 ;;
  need (&1 ≺ at' (&4) 6 ⋏ L .bs (&0) ≐ L .bs (&5) ⋏ at' (&0) 1 ≐ at' (&5) 1 ⋏ at' (&0) 3 ≐ at' (&5) 3 ⋏ .not (at' (&0) 3 ≐ #0) ⋏
    .not (&6 ≐ #0) ⋏ .not (&2 ≺ &6)) ;; 7 ≔ &2 ⊟ &6 ;;
  closeP ;; headsP ;; .call 0 .bstep [#3, &2, L .bs (at' (&0) 6), #0, #0]

end Soulgem.R.Blk
