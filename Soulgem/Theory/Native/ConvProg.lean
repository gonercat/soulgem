module

public import Soulgem.Checker.Recursors.Reducer
public import Soulgem.Checker.Equality.Prog

@[expose] public section

namespace Soulgem.R

def goCore : Nat := 0
def goUnfold : Nat := 3
def goPred : Nat := 8

def isDef (v : Exp) : Cnd := kindE v ≐ #8 ⋏ L .ck (L .ci (L .va v)) ≐ #4

def heightP (x : Nat) (v : Exp) : Stmt := .ite (isDef v) (x ≔ L .gc (.mul (L .ci (L .va v)) #16 ⊟ #14) ⊞ #1) (x ≔ #0)

def goP (x : Nat) (a b : Exp) : Stmt := .call 12 .nconv [a, b, &2] ;; 2 ≔ .shr 1 &12 ;; x ≔ .low 1 &12

/-- Locals: 0 1 values, 2 calls left, 6 goal, 8 pair, 10 11 arguments. -/
def nconvP : Stmt :=
  .call 3 .eqsame [&0, &1] ;;
  when (&3 ≐ #0 ⋏ .not (&2 ≐ #0)) (
    2 ≔ &2 ⊟ #1 ;; 4 ≔ kindE &0 ;; 5 ≔ kindE &1 ;; .call 3 .eqproof [&0, &1] ;;
    when (&3 ≐ #0) (.ite binders (.call 6 .eqbind [&0, &1] ;; pairs) (heads ;; when (&3 ≐ #0) unroll))) ;;
  0 ≔ .shl 1 &2 ⊞ &3
where
  binders : Cnd := &4 ≐ #6 ⋏ &5 ≐ #6 ⋎ (&4 ≐ #7 ⋎ &4 ≐ #11) ⋏ (&5 ≐ #7 ⋎ &5 ≐ #11)
  pairs : Stmt :=
    when (.not (&6 ≐ #0)) (3 ≔ #1 ;; 7 ≔ L .ga (&6 ⊟ #1) ⊞ #1 ;;
      .loop (&7 ≺ L .ga &6 ⋏ .not (&3 ≐ #0)) (8 ≔ L .gp &7 ;; goP 3 (.shr 32 &8) (.low 32 &8) ;; 7 ≔ &7 ⊞ #1) ;;
      .call 3 .eqclose [&6])
  heads : Stmt :=
    when (.shr 16 (L .vh &0) ≐ .shr 16 (L .vh &1)) (
      .ite (&4 ≐ #9) (goP 3 (L .va &0) (L .va &1)) (when (L .va &0 ≐ L .va &1 ⋏ L .vb &0 ≐ L .vb &1) (
        .ite (&4 ≐ #10) (goP 3 (L .vc &0) (L .vc &1)) (when (&4 ≐ #8) (3 ≔ #1)))) ;;
      9 ≔ rcntE &0 ;; 7 ≔ L .vc &0 ;; 8 ≔ L .vc &1 ;; 6 ≔ #0 ;;
      .loop (&6 ≺ &9 ⋏ .not (&3 ≐ #0)) (ifArg &9 &7 &6 10 ;; ifArg &9 &8 &6 11 ;; goP 3 &10 &11 ;; 6 ≔ &6 ⊞ #1) ;;
      when (.not (&3 ≐ #0)) (.call 3 .eqcong [&0, &1]))
  way (x : Nat) (v w : Exp) : Stmt := .ite (kindE v ≐ #2 ⋏ kindE w ≐ #8 ⋏ L .va w ≐ C 7) (x ≔ #goPred) (x ≔ #goCore)
  unroll : Stmt :=
    .call 6 .eqpush [&0, &1] ;;
    when (.not (&6 ≐ #0)) (
      heightP 4 &0 ;; heightP 5 &1 ;; 9 ≔ #0 ;;
      when (.not (&4 ≐ #0) ⋏ .not (&4 ≺ &5)) (.call 9 .eqgo [&6, #0, #goUnfold]) ;;
      when (.not (&5 ≐ #0) ⋏ .not (&5 ≺ &4)) (.call 10 .eqgo [&6, #1, #goUnfold] ;; 9 ≔ &9 ⊞ &10) ;;
      when (&9 ≐ #0) (way 7 &0 &1 ;; way 8 &1 &0 ;; .call 9 .eqgo [&6, #0, &7] ;; .call 9 .eqgo [&6, #1, &8]) ;;
      .ite (L .gp (L .ga (&6 ⊟ #1) ⊞ #1) ≐ cell &0 &1) (.call 7 .eqclose [&6]) pairs)

def nconvFuel : Nat := 2 ^ 12

def sameP (x : Nat) (a b : Exp) (y z : Nat) : Stmt :=
  y ≔ a ;; z ≔ b ;; .call x .nconv [&y, &z, #nconvFuel] ;; .call x .eqsame [&y, &z]

end Soulgem.R
