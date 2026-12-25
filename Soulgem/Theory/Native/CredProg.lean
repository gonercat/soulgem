module

public import Soulgem.Theory.Native.ConvProg

@[expose] public section

namespace Soulgem.R

def spreadP : Stmt := 12 ≔ C 3 ;; need (&12 ⊞ &10 ≺ #(2 ^ 31)) ;; .store .gl #3 (&12 ⊞ &10) ;; fill &12 10 14 15 (ifArg &10 &9 &14 15)

/-- Locals: 0 value, 1 2 conditions, 3 top, 4 result, 7 8 arguments, 11 major premise, 12 base. -/
def credP : Stmt :=
  4 ≔ #0 ;; when (rkindE &0 ≐ #8 ⋏ rcntE &0 ≐ #2 ⋏ L .vb &0 ≐ #0) tests ;;
  .ite (&4 ≐ #0) (
    13 ≔ #0 ;; .ite (rkindE &0 ≐ #8 ⋏ rcntE &0 ≐ #1 ⋏ L .ck (L .ci (L .va &0)) ≐ #4) (13 ≔ #1) (.call 4 .core [&0, #3, &3]) ;;
    .ite (&4 ≐ #0) (.ite (rkindE &0 ≐ #9) head (.ite (rkindE &0 ≐ #10) part major)) (.call 0 .cred [&4, &1, &2, &3])) (0 ≔ &4)
where
  tests : Stmt :=
    9 ≔ L .vc &0 ;; 7 ≔ L .av &9 ;; 8 ≔ L .av (&9 ⊞ #1) ;; 5 ≔ #0 ;;
    .loop (&5 ≺ &2) (6 ≔ &1 ⊞ .shl 2 &5 ;; when (&4 ≐ #0 ⋏ L .st &6 ≐ L .va &0) one ;; 5 ≔ &5 ⊞ #1)
  one : Stmt :=
    sameP 10 &7 (L .st (&6 ⊞ #1)) 13 14 ;; sameP 11 &8 (L .st (&6 ⊞ #2)) 13 14 ;;
    when (.not (&10 ≐ #0) ⋏ .not (&11 ≐ #0)) (4 ≔ L .st (&6 ⊞ #3))
  major : Stmt :=
    5 ≔ L .rr (rowE (L .va &0)) ;; when (.not (&13 ≐ #0)) (5 ≔ #1) ;;
    when (rkindE &0 ≐ #8 ⋏ .not (&5 ≐ #0) ⋏ .not (rcntE &0 ≺ &5))
      (10 ≔ rcntE &0 ;; 9 ≔ L .vc &0 ;; 11 ≔ &5 ⊟ #1 ;; ifArg &10 &9 &11 7 ;; .call 8 .cred [&7, &1, &2, &3] ;;
        when (.not (&13 ≐ #0) ⋎ .not (&8 ≐ &7)) rebuild)
  rebuild : Stmt :=
    spreadP ;; .store .st (&12 ⊞ &11) &8 ;; .call 4 .mkcapp [L .va &0, L .vb &0, &12, &10] ;; .store .gl #3 &12 ;;
    .call 5 .core [&4, #3, &3] ;; .ite (&5 ≐ #0) (0 ≔ &4) (.call 0 .cred [&5, &1, &2, &3])
  head : Stmt :=
    7 ≔ L .va &0 ;; .call 8 .cred [&7, &1, &2, &3] ;;
    when (.not (&8 ≐ &7)) (10 ≔ rcntE &0 ;; 9 ≔ L .vc &0 ;; spreadP ;; .call 5 .apply [&8, &12, &10, &3] ;; .store .gl #3 &12 ;;
      .call 0 .cred [&5, &1, &2, &3])
  part : Stmt :=
    7 ≔ L .vc &0 ;; .call 8 .cred [&7, &1, &2, &3] ;;
    when (.not (&8 ≐ &7)) (.call 5 .field [L .va &0, L .vb &0, &8, &3, #1] ;; when (.not (&5 ≐ #0)) (.call 0 .cred [&5, &1, &2, &3]))

end Soulgem.R
