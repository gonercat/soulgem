module

public import Soulgem.Checker.Evaluate.Evaluator

/-! Fills the rows of reduction from the declarations of the file. A row that fails its tests stays 0 and says nothing.
-/

@[expose] public section

namespace Soulgem.R

def gcE (j : Exp) (k : Nat) : Exp := L .gc (.shl 4 j ⊞ #k)
def gdE (i : Exp) (k : Nat) : Exp := L .gd (.shl 3 i ⊞ #k)
def grE (r : Exp) (k : Nat) : Exp := L .gr (.shl 2 r ⊞ #k)
def rrI (j : Exp) (k : Nat) : Exp := .shl 2 (j ⊞ #1) ⊞ #k
def ruI (x : Exp) (k : Nat) : Exp := .shl 2 x ⊞ #k
def bitE (b : Nat) (e : Exp) : Exp := .low 1 (.shr b e)
def shutE (t : Exp) : Cnd := .low 31 (L .mk t) ≐ #0
def topE (t : Exp) : Exp := .shr 62 (L .nd t)
def tagE (t : Exp) : Exp := .shr 58 (L .nd t)

def downS (t n : Nat) : Stmt :=
  .loop (.not (&n ≐ #0) ⋏ topE &t ≐ #2) (t ≔ .low 31 (L .nd &t) ;; n ≔ &n ⊟ #1)

namespace Rows

/-! Locals: 0 declaration, 1 constant, 2 end of the declaration, 3 next rule, 4 the constant `Quot.mk` + 1. -/

def findS : Stmt :=
  7 ≔ gcE &1 0 ;; 8 ≔ gdE &0 1 ;; 9 ≔ #0 ;; 10 ≔ #0 ;;
  .loop (&8 ≺ &2) (when (gcE &8 1 ≐ #3 ⋏ gcE &8 3 ≐ &7) (9 ≔ &9 ⊞ #1 ;; 10 ≔ &8) ;; 8 ≔ &8 ⊞ #1)

def posS : Stmt :=
  .loop (.not (&15 ≐ #0) ⋏ #1 ≺ .shr 62 (L .rl &15)) (
    16 ≔ argE (L .rl &15) ;; when (&16 ≐ #0 ⋏ .shr 62 (L .rl &15) ≐ #2) (16 ≔ fnE (L .rl &15)) ;;
    .ite (&16 ≺ &15) (15 ≔ &16) (15 ≔ #0))

def dataE : Cnd := gcE (&2 ⊟ #1) 1 ≐ #4 ⋏ L .dw (gcE (&2 ⊟ #1) 5) ≐ L .dw (gcE &1 5) ⊞ #1

def typeS : Stmt :=
  findS ;; 11 ≔ gcE &1 10 ;; 12 ≔ gcE (gdE &0 1) 8 ;;
  when (&9 ≐ #1 ⋏ (.not (bitE 2 &11 ≐ #1) ⋎ bitE 5 &11 ≐ #1)) (
    13 ≔ #0 ;; 17 ≔ #0 ;;
    .ite (bitE 2 &11 ≐ #1) (13 ≔ #1 ;; 17 ≔ bitE 6 &11)
      (14 ≔ gcE &1 6 ;; 15 ≔ &12 ;; downS 14 15 ;;
        when (&15 ≐ #0 ⋏ tagE &14 ≐ #49) (
          15 ≔ idxE (L .nd &14) ;; posS ;;
          when (.not (&15 ≐ #0)) (13 ≔ #1)) ;;
        when (bitE 1 &11 ≐ #0 ⋏ gcE &1 9 ≐ #0 ⋏ (&13 ≐ #1 ⋎ dataE)) (17 ≔ #1)) ;;
    when (&17 ≐ #1 ⋏ gcE &10 12 ≺ #(2 ^ 30)) (13 ≔ .shl 1 (gcE &10 12) ⊞ #2 ⊞ &13) ;;
    .store .rr (rrI &1 1) (gcE &10 0 ⊞ #1) ;; .store .rr (rrI &1 2) &12 ;; .store .rr (rrI &1 3) &13)

def ctorS : Stmt :=
  .store .rr (rrI &1 2) (gcE &1 9) ;;
  when (gcE &1 8 ⊞ gcE &1 12 ≺ #(2 ^ 30)) (.store .rr (rrI &1 3) (.shl 1 (gcE &1 8 ⊞ gcE &1 12) ⊞ #1))

def quotS : Stmt :=
  6 ≔ gdE &0 5 ;;
  .ite (&6 ≐ #1) (.store .rr (rrI &1 3) #7 ;; 4 ≔ &1 ⊞ #1)
    (when (.not (&6 ≐ #0) ⋏ .not (&4 ≐ #0) ⋏ &3 ≺ #(2 ^ 28)) (
      .store .ru (ruI &3 0) (gcE &1 0) ;; .store .ru (ruI &3 1) (gcE (&4 ⊟ #1) 0) ;; .store .ru (ruI &3 2) #1 ;;
      .store .ru (ruI &3 3) #0 ;;
      .store .rr (rrI &1 1) (#7 ⊟ &6) ;; .store .rr (rrI &1 2) &3 ;; .store .rr (rrI &1 3) #0 ;; .store .rr (rrI &1 0) (#8 ⊟ &6) ;;
      3 ≔ &3 ⊞ #1))

def rulesS : Stmt :=
  13 ≔ #0 ;; 14 ≔ #1 ;;
  .loop (&13 ≺ &9) (
    15 ≔ &8 ⊞ &13 ;; 16 ≔ grE &15 0 ;; 17 ≔ L .ci &16 ;;
    .ite (.not (&17 ≐ #0) ⋏ gcE (&17 ⊟ #1) 9 ≐ &13 ⋏ grE &15 2 ≺ #(2 ^ 31) ⋏ shutE (grE &15 2)) .skip (14 ≔ #0) ;;
    .store .ru (ruI (&3 ⊞ &13) 0) (gcE &1 0) ;; .store .ru (ruI (&3 ⊞ &13) 1) &16 ;;
    .store .ru (ruI (&3 ⊞ &13) 2) (grE &15 1) ;; .store .ru (ruI (&3 ⊞ &13) 3) (grE &15 2 ⊞ #1) ;;
    13 ≔ &13 ⊞ #1)

def tagS : Stmt :=
  18 ≔ #0 ;;
  when (&9 ≐ #1) (
    16 ≔ grE &8 0 ;; 17 ≔ L .ci &16 ⊟ #1 ;; 19 ≔ gcE &17 3 ;; 20 ≔ L .ci &19 ;;
    when (.not (&20 ≐ #0) ⋏ gcE &17 1 ≐ #3) (
      20 ≔ &20 ⊟ #1 ;; 21 ≔ gcE &20 10 ;; 22 ≔ grE &8 1 ;;
      .ite (L .rr (rrI &20 0) ≐ #0 ⋏ L .rr (rrI &20 1) ≐ &16 ⊞ #1 ⋏ .shr 1 (L .rr (rrI &20 3)) ≐ &22 ⊞ #1)
        (23 ≔ &12 ;; .loop (topE &23 ≐ #0) (23 ≔ fnE (L .nd &23)) ;;
          when (tagE &23 ≐ #50 ⋏ idxE (L .nd &23) ≐ &19 ⋏ &19 ≺ #(2 ^ 30)) (18 ≔ .shl 2 &19 ⊞ #1))
        (when (gcE &20 1 ≐ #2 ⋏ &22 ≐ #0 ⋏ &12 ≺ #(2 ^ 30) ⋏ shutE (gcE &17 6) ⋏ .not (&20 ≺ gdE &0 1) ⋏ &20 ≺ &2 ⋏
            .not (&17 ≺ gdE &0 1) ⋏ &17 ≺ &2) (
          24 ≔ gcE &20 6 ;; 25 ≔ gcE (gdE &0 1) 8 ⊞ gcE &20 9 ;; downS 24 25 ;;
          10 ≔ gcE &17 6 ;; 11 ≔ gcE (gdE &0 1) 8 ;; downS 10 11 ;;
          when (&11 ≐ #0 ⋏ (bitE 2 &21 ≐ #1 ⋏ bitE 4 &21 ≐ #1 ⋎
              &25 ≐ #0 ⋏ tagE &24 ≐ #49 ⋏ idxE (L .nd &24) ≐ #0)) (
            .store .ru (ruI &3 5) &10 ;; .store .ru (ruI &3 6) &19 ;; .store .ru (ruI &3 7) (gcE (gdE &0 1) 8) ;;
            18 ≔ .shl 2 &12 ⊞ #2)))))

def recS : Stmt :=
  6 ≔ gcE &1 8 ⊞ gcE &1 11 ⊞ gcE &1 12 ;; 7 ≔ &6 ⊞ gcE &1 9 ;; 8 ≔ gcE &1 4 ;; 9 ≔ gcE &1 7 ;; 10 ≔ gcE &1 6 ;; 11 ≔ &7 ;;
  when (&7 ≺ #(2 ^ 30) ⋏ &3 ⊞ &9 ≺ #(2 ^ 28) ⋏ shutE &10) (
    downS 10 11 ;;
    when (&11 ≐ #0 ⋏ topE &10 ≐ #2) (
      12 ≔ fnE (L .nd &10) ;; rulesS ;;
      when (&14 ≐ #1) (tagS ;;
        .store .rr (rrI &1 1) &6 ;; .store .rr (rrI &1 2) &3 ;; .store .rr (rrI &1 3) &18 ;; .store .rr (rrI &1 0) (&7 ⊞ #1)) ;;
      3 ≔ &3 ⊞ &9 ⊞ #1))

def defS : Stmt :=
  when (L .ck (&1 ⊞ #1) ≐ #4 ⋏ .not (L .cp (&1 ⊞ #1) ≐ #0)) (
    6 ≔ L .cp (&1 ⊞ #1) ⊟ #1 ;; .loop (topE &6 ≐ #1) (6 ≔ argE (L .nd &6)) ;;
    .ite (tagE &6 ≐ #52 ⋏ L .nd (L .jt (idxE (L .nd &6) ⊞ .shl 1 (idxE (L .nd &6)) ⊞ #2)) ≐ #(48 * 2 ^ 58))
      (.store .rr (rrI &1 3) #2) (when (gcE &1 2 ≐ #1) (.store .rr (rrI &1 3) #1)))

def oneS : Stmt :=
  when (L .ck (&1 ⊞ #1) ≐ #4 ⋏ .not (L .cp (&1 ⊞ #1) ≐ #0)) (need (shutE (L .cp (&1 ⊞ #1) ⊟ #1))) ;;
  when (bitE 0 (gcE &1 10) ≐ #0) (5 ≔ gcE &1 1 ;;
    .ite (&5 ≐ #2) typeS (.ite (&5 ≐ #3) ctorS (.ite (&5 ≐ #4) recS (.ite (&5 ≐ #5) quotS defS))))

def bytesE (e : Exp) : Nat → List Nat → Cnd
  | _, [] => #0 ≐ #0
  | i, b :: bs => L .nb (e ⊞ #i) ≐ #b ⋏ bytesE e (i + 1) bs

def nameE (a up : Exp) (bs : List Nat) : Cnd :=
  let c := fun k => L .nm (.shl 2 a ⊞ #k)
  c 0 ≐ #1 ⋏ c 1 ≐ up ⋏ c 3 ≐ #bs.length ⋏ bytesE (c 2) 0 bs

def underE : Nat → Exp → Exp
  | 0, t => t
  | n + 1, t => underE n (argE (L .nd t))

def pisE : Nat → Exp → Cnd
  | 0, _ => #0 ≐ #0
  | n + 1, t => topE t ≐ #2 ⋏ pisE n (argE (L .nd t))

def litCtorE (a j : Exp) (bs : List Nat) (n : Nat) : Cnd :=
  let t := underE n (gcE j 6)
  j ≺ C 145 ⋏ gcE j 6 ≺ #(2 ^ 31) ⋏ bitE 0 (gcE j 10) ≐ #0 ⋏ nameE (gcE j 0) a bs ⋏ L .dw (gcE j 5) ≐ #0 ⋏ pisE n (gcE j 6) ⋏
    tagE t ≐ #50 ⋏ idxE (L .nd t) ≐ a ⋏ L .dw (listE (L .nd t)) ≐ #0

def natB : List Nat := [78, 97, 116]
def strB : List Nat := [83, 116, 114, 105, 110, 103]
def bytesB : List Nat := [66, 121, 116, 101, 65, 114, 114, 97, 121]
def zeroB : List Nat := [122, 101, 114, 111]
def succB : List Nat := [115, 117, 99, 99]
def ofB : List Nat := [111, 102, 66, 121, 116, 101, 65, 114, 114, 97, 121]
def mkB : List Nat := [109, 107]

def litS (k : Nat) (bs : List Nat) (cs : Cnd) : Stmt :=
  0 ≔ C (16 + k) ;; when (.not (&0 ≐ #0)) (1 ≔ L .ci &0 ;; need (.not (C 144 ≺ &0) ⋏ L .dw #0 ≐ #0 ⋏ nameE &0 #0 bs ⋏ cs))

def litsS : Stmt :=
  litS 0 natB (litCtorE &0 &1 zeroB 0 ⋏ litCtorE &0 (&1 ⊞ #1) succB 1) ;; litS 1 strB (litCtorE &0 &1 ofB 2) ;;
  litS 2 bytesB (litCtorE &0 &1 mkB 1)

end Rows

open Rows in
def recrowsP : Stmt :=
  litsS ;; 0 ≔ #0 ;; 1 ≔ #0 ;; 3 ≔ #4 ;; 4 ≔ #0 ;;
  .loop (&0 ≺ C 146) (
    2 ≔ gdE (&0 ⊞ #1) 1 ;; .loop (&1 ≺ &2) (oneS ;; 1 ≔ &1 ⊞ #1) ;; 0 ≔ &0 ⊞ #1)

end Soulgem.R
