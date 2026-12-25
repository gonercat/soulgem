module

public import Soulgem.Checker.Numbers.Shift
public import Soulgem.Checker.Numbers.Search

/-! Long numbers are kept as recipes; their digits stand in 1,024 places and are computed again when they are gone. -/

@[expose] public section

namespace Soulgem.R

/-- The only limits on numbers: digits of a result (2^27 bits), and digit products of one multiplication. -/
abbrev maxDigits : Nat := 2 ^ 22
abbrev maxWork : Nat := 2 ^ 37

def hold (v : Nat) : Stmt := when (bigC v) (.call 20 .dig [&v] ;; .call 20 .place [#0, &v, #0, #0, #0, #0])
def letGo (v : Nat) : Stmt := when (bigC v) (.call 20 .place [#1, &v, #0, #0, #0, #0])
def both : Stmt := hold 0 ;; hold 1 ;; letGo 0 ;; letGo 1

def digP : Stmt := when (bigC 0) (1 ≔ L .va &0 ;; 2 ≔ L .vb &0 ⊟ #(2 ^ 31) ;; 3 ≔ L .vm &0 ;;
  when (.not (standC 0 3 2)) (.call 0 .recipe [L .av (&1 ⊞ #1), L .av (&1 ⊞ #2), L .av (&1 ⊞ #3), L .av &1, &0]))

def trim : Stmt := .loop (#4 ≺ &10 ⋏ zero4 fun k => L .av (&9 ⊞ &10 ⊟ #(k + 1))) (10 ≔ &10 ⊟ #4) ;; .loop (#1 ≺ &10 ⋏ L .av (&9 ⊞ &10 ⊟ #1) ≐ #0) (10 ≔ &10 ⊟ #1)

def ownP : Stmt :=
  need (&9 ⊞ &10 ≺ #TOP) ;; need (&10 ≺ #(2 ^ 31)) ;; .store .gl #1 (&9 ⊞ &10) ;; .call 0 .intern [#litH, &9, &10, #0, #0]

def isNumC (v : Nat) : Cnd := #0 ≺ &v ⋏ &v ≺ C 0 ⋏ .shr 28 (L .vh &v) ≐ #2

def newP (s : Stmt) : Stmt := .ite (&10 ≐ #1) (.call 0 .intern [#litH, L .av &9, #0, #0, #0])
  (find ;; .ite (&22 ≐ #0) (s ;; .call 22 .place [#4, &0, #0, #0, #0, #0]) (0 ≔ &22))
where
  find : Stmt := .call 22 .place [#3, &9, &10, #0, #0, #0] ;;
    .ite (isNumC 22 ⋏ .low 31 (L .vb &22) ≐ &10)
      (12 ≔ L .va &22 ;; .ite (bigC 22) (12 ≔ L .vm &22 ;; .ite (standC 22 12 10) same (22 ≔ #0)) same) (22 ≔ #0)
  same : Stmt := 11 ≔ #0 ;;
    .loop (&11 ⊞ #3 ≺ &10 ⋏ zero4 fun k => .xor (L .av (&12 ⊞ &11 ⊞ #k)) (L .av (&9 ⊞ &11 ⊞ #k))) (11 ≔ &11 ⊞ #4) ;;
    .loop (&11 ≺ &10 ⋏ L .av (&12 ⊞ &11) ≐ L .av (&9 ⊞ &11)) (11 ≔ &11 ⊞ #1) ;; when (&11 ≺ &10) (22 ≔ #0)

def recipeP : Stmt :=
  18 ≔ &3 ;; 19 ≔ &4 ;; ready ;; compute ;; trim ;; .ite (&19 ≐ #0) (newP fresh) again
where
  ready : Stmt :=
    hold 0 ;; hold 1 ;; hold 2 ;;
    when (&18 ≐ #5) (.call 20 .fewer [&0, &1] ;; when (.not (&20 ≐ #0)) (20 ≔ &0 ;; 0 ≔ &1 ;; 1 ≔ &20)) ;;
    .call 21 .place [#2, &18, &0, &1, &2, &19] ;; letGo 0 ;; letGo 1 ;; letGo 2 ;; 20 ≔ .shr 11 &21 ;; 21 ≔ .low 11 &21 ;;
    when (&21 ≺ #1024) (.store .av (#(TOP + 2 ^ 27) ⊞ &21) #0)
  compute : Stmt :=
    16 ≔ C 1 ;; need (&16 ⊞ #3 ≺ #TOP) ;; getNum 0 3 4 &16 ;; getNum 1 5 6 (&16 ⊞ #1) ;; getNum 2 7 8 (&16 ⊞ #2) ;; size ;;
    .ite (&21 ≺ #1024) (9 ≔ #TOP ⊞ .shl 17 &21 ;; need (&10 ≺ #(2 ^ 17 + 1))) (9 ≔ &16 ⊞ #3) ;;
    need (&10 ≺ #maxDigits ⋏ .mul &4 &6 ≺ #maxWork) ;;
    need ((&21 ≺ #1024 ⋎ &9 ⊞ &10 ≺ #TOP) ⋏ apart 3 4 ⋏ apart 5 6 ⋏ apart 7 8) ;;
    .ite (&18 ≐ #5) macP.product (.ite (&18 ≐ #10) shiftP colsP)
  apart (a k : Nat) : Cnd := &a ⊞ &k ≺ &9 ⊞ #1 ⋎ &9 ⊞ &10 ≺ &a ⊞ #1
  max (a : Nat) : Stmt := when (&10 ≺ &a) (10 ≔ &a)
  size : Stmt := .ite (&18 ≐ #5) (10 ≔ &4 ⊞ &6 ;; max 8 ;; 10 ≔ &10 ⊞ #1) (
    .ite (&18 ≐ #10) (12 ≔ .shr 5 (L .av &5) ;; need (&6 ≐ #1) ;; 10 ≔ #1 ;; when (&12 ≺ &4) (10 ≔ &4 ⊞ #1 ⊟ &12)) (
    10 ≔ &4 ;; max 6 ;; 10 ≔ &10 ⊞ #1))
  owns : Stmt := .store .av (#(TOP + 2 ^ 27) ⊞ &21) &0 ;; .store .vm &0 &9
  fresh : Stmt := .ite (&21 ≺ #1024) placed ownP
  placed : Stmt := need (&16 ⊞ #5 ≺ #TOP) ;; .store .av &16 &18 ;; .store .av (&16 ⊞ #1) &0 ;; .store .av (&16 ⊞ #2) &1 ;;
      .store .av (&16 ⊞ #3) &2 ;; .store .av (&16 ⊞ #4) &20 ;; .store .gl #1 (&16 ⊞ #5) ;;
      .call 0 .intern [#litH, &16, #(2 ^ 31) ⊞ &10, #0, #0] ;; owns
  again : Stmt := need (L .vb &19 ≐ #(2 ^ 31) ⊞ &10) ;; 0 ≔ &19 ;;
    .ite (&21 ≺ #1024) owns (.store .gl #1 (&9 ⊞ &10) ;; .store .vm &0 &9)

def macP : Stmt :=
  15 ≔ L .va &0 ;; 15 ≔ .mul &15 (L .va &1) ⊞ L .va &2 ;;
  .ite (L .vb &0 ≐ #0 ⋏ L .vb &1 ≐ #0 ⋏ L .vb &2 ≐ #0 ⋏ &15 ≺ #(2 ^ 32))
    (.call 0 .intern [#litH, &15, #0, #0, #0]) (.call 0 .recipe [&0, &1, &2, #5, #0])

abbrev D : Nat := 3 * 2 ^ 30
abbrev H : Nat := D + 2 ^ 16
def usedE (s : Exp) : Exp := #(D + 1024) ⊞ s
def heldE (s : Exp) : Exp := #(D + 2048) ⊞ s

/-- An oracle: its answers are checked, and nothing is proved of them. -/
def placeP : Stmt := .ite (&0 ≐ #3) hash (.ite (&0 ≐ #4) (.store .dg (#H ⊞ L .dg #(D + 5)) &1) (
  when (.not (L .dg #D ≐ C 4)) (10 ≔ #1 ;; .loop (&10 ≺ #3072) (.store .dg (#D ⊞ &10) #0 ;; 10 ≔ &10 ⊞ #1) ;; .store .dg #D (C 4)) ;;
  .ite (&0 ≺ #2) count (
    0 ≔ #1024 ;; 10 ≔ #0 ;; len 6 2 ;; len 7 3 ;; len 8 4 ;; size ;;
    when (#63 ≺ &9 ⋏ &9 ≺ #(2 ^ 17 + 1)) (work ;; bill ;;
      when (L .dg #(D + 4) ≐ #0 ⋏ &12 ≺ .shl 10 &9 ⋏ (.not (&5 ≐ #0) ⋎ &10 ≺ #maxDepth)) pick) ;;
    0 ≔ &0 ⊞ .shl 11 (&10 ⊞ #1))))
where
  hash : Stmt := 6 ≔ .xor (.mul &2 #2654435769) (L .av (&1 ⊞ &2 ⊟ #1)) ;; 7 ≔ #0 ;; 8 ≔ .shr 8 &2 ⊞ #1 ;; .loop (&7 ≺ &2) (6 ≔ .xor (.mul &6 #2654435769) (L .av (&1 ⊞ &7)) ;; 7 ≔ &7 ⊞ &8) ;;
    6 ≔ .low 16 (.shr 32 (.mul &6 #2654435769)) ;; .store .dg #(D + 5) &6 ;; 0 ≔ L .dg (#H ⊞ &6)
  maxDepth : Nat := 2 ^ 6
  count : Stmt := 7 ≔ L .vm &1 ;; when (.not (&7 ≺ #TOP)) (7 ≔ .low 10 (.shr 17 &7) ;; 8 ≔ heldE &7 ;;
    .ite (&0 ≐ #0) (.store .dg &8 (L .dg &8 ⊞ #1) ;; .store .dg (usedE &7) #1) (.store .dg &8 (L .dg &8 ⊟ #1)))
  len (r v : Nat) : Stmt := r ≔ .low 31 (L .vb &v) ;; when (&r ≐ #0) (r ≔ #1) ;;
    when (bigC v) (11 ≔ L .av (L .va &v ⊞ #4) ;; when (&10 ≺ &11) (10 ≔ &11))
  size : Stmt := .ite (&1 ≐ #5) (9 ≔ &6 ⊞ &7) (9 ≔ &6 ;; when (&1 ≐ #10) (9 ≔ &6 ⊟ .shr 5 (L .va &3) ;; 7 ≔ #0) ;; when (&9 ≺ &7) (9 ≔ &7)) ;;
    9 ≔ &9 ⊞ #1
  work : Stmt := 12 ≔ &9 ;; when (&1 ≐ #5) (12 ≔ &12 ⊞ .mul &7 (L .dg #rowsAt))
  bill : Stmt := .ite (&5 ≐ #0) (.store .dg #(D + 2) (L .dg #(D + 2) ⊞ .shr 6 &12)) (.store .dg #(D + 3) (L .dg #(D + 3) ⊞ .shr 6 &12) ;;
    when (L .dg #(D + 2) ⊞ #(2 ^ 20) ≺ L .dg #(D + 3)) (.store .dg #(D + 4) #1))
  pick : Stmt := 13 ≔ #1024 ;; .loop (#64 ≺ &13 ⋏ #(2 ^ 21) ≺ .mul &13 &9) (13 ≔ .shr 1 &13) ;;
    14 ≔ L .dg #(D + 1) ;; 15 ≔ .shl 1 &13 ;;
    .loop (.not (&15 ≐ #0)) (when (.not (&14 ≺ &13)) (14 ≔ #0) ;; 15 ≔ &15 ⊟ #1 ;;
      when (L .dg (heldE &14) ≐ #0) (.ite (L .dg (usedE &14) ≐ #0) (0 ≔ &14 ;; 15 ≔ #0 ;; .store .dg (usedE &14) #1) (.store .dg (usedE &14) #0)) ;;
      14 ≔ &14 ⊞ #1) ;;
    .store .dg #(D + 1) &14

theorem place_only : placeP.onlyCol .dg := by decide

end Soulgem.R
