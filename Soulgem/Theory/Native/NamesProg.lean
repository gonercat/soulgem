module

public import Soulgem.Theory.Native.CredProg
public import Soulgem.Checker.Records.Prog

@[expose] public section

namespace Soulgem.R

def absent : Nat := 2 ^ 32 - 2

def findName (e : Exp) : Stmt := 5 ≔ e ;; 6 ≔ #0 ;; .loop (&6 ≺ &2 ⋏ .not (L .st (&1 ⊞ &6) ≐ &5)) (6 ≔ &6 ⊞ #1)

def declE (r : Exp) : Exp := L .gc (.mul r #16 ⊟ #3)

def findKin (e : Exp) (c x y : Nat) : Stmt :=
  let r := L .ci (L .st (&1 ⊞ &y))
  x ≔ e ;; y ≔ &c ;; when (.not (L .ci &x ≐ #0) ⋏ .not (C 144 ≺ &x)) (x ≔ declE (L .ci &x) ;; y ≔ #0 ;; .loop (&y ≺ &c ⋏ .not (.not (r ≐ #0) ⋏ declE r ≐ &x)) (y ≔ &y ⊞ #1))

/-- Mode 1 adds the names of the term; mode 0 gives 1 if the list holds the declarations of all. -/
def nallP : Stmt :=
  4 ≔ L .nd &0 ;;
  .ite (&4 ≺ #(3 * 2 ^ 62)) both (.ite (.shr 58 &4 ≐ #50) one
    (.ite (&3 ≐ #1) (.ite (.shr 58 &4 ≐ #51) lets (.ite (.shr 58 &4 ≐ #52) (partE .jt .jw 5 4 2 ;; .call 0 .nall [&5, &1, &2, &3]) (0 ≔ &2)))
      (.ite (.shr 58 &4 ≺ #50) (0 ≔ #1) (.ite (.shr 58 &4 ≐ #53) number (.ite (.shr 58 &4 ≐ #52) field (.ite (.shr 58 &4 ≐ #51) letq (0 ≔ #0)))))))
where
  both : Stmt :=
    .call 5 .nall [fnE &4, &1, &2, &3] ;; .ite (&3 ≐ #1) (.call 0 .nall [argE &4, &1, &5, &3])
      (.ite (&5 ≐ #0) (0 ≔ #0) (.call 0 .nall [argE &4, &1, &2, &3]))
  one : Stmt :=
    .ite (&3 ≐ #1) (findName (idxE &4) ;; when (.not (&6 ≺ &2)) (need (&1 ⊞ &2 ≺ C 3) ;; .store .st (&1 ⊞ &2) &5 ;; 2 ≔ &2 ⊞ #1) ;; 0 ≔ &2)
      (findKin (idxE &4) 2 5 6 ;; .ite (&6 ≺ &2) (0 ≔ #1) (0 ≔ #0))
  lets : Stmt :=
    partE .lt .wt 5 4 0 ;; .call 2 .nall [&5, &1, &2, &3] ;; partE .lt .wt 5 4 1 ;; .call 2 .nall [&5, &1, &2, &3] ;;
    partE .lt .wt 5 4 2 ;; .call 0 .nall [&5, &1, &2, &3]
  letq : Stmt :=
    partE .lt .wt 5 4 0 ;; .call 6 .nall [&5, &1, &2, &3] ;; .ite (&6 ≐ #0) (0 ≔ #0) (
    partE .lt .wt 5 4 1 ;; .call 6 .nall [&5, &1, &2, &3] ;; .ite (&6 ≐ #0) (0 ≔ #0) (
    partE .lt .wt 5 4 2 ;; .call 0 .nall [&5, &1, &2, &3]))
  number : Stmt :=
    findKin (C 6) 2 5 6 ;; .ite (&6 ≺ &2) (findKin (C 7) 2 5 6 ;; .ite (&6 ≺ &2) (0 ≔ #1) (0 ≔ #0)) (0 ≔ #0)
  field : Stmt :=
    partE .jt .jw 5 4 0 ;; findKin &5 2 5 6 ;;
    .ite (&6 ≺ &2) (partE .jt .jw 5 4 2 ;; .call 0 .nall [&5, &1, &2, &3]) (0 ≔ #0)

def openP (a q : Exp) (c r : Nat) : Stmt :=
  r ≔ L .ci a ;; need (.not (&r ≐ #0)) ;;
  when (L .ck &r ≐ #4 ⋏ .not (L .cp &r ≐ #0)) (.call c .nall [L .cp &r ⊟ #1, q, &c, #1]) ;;
  .call c .nall [L .ct &r, q, &c, #1]

end Soulgem.R
