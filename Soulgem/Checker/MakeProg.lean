module

public import Soulgem.Checker.StoreParts

@[expose] public section

namespace Soulgem.R

def bndOf (v : Exp) : Exp := .low 16 (L .vh v)

def madeE (r s : Exp) : Cnd := r ≐ #0 ⋎ L .lx s ≐ r

def within : Stmt :=
  need (&1 ≺ #(2 ^ 31) ⋏ .not (L .nd &1 ≐ #0)) ;; .ite (&1 ≺ #(2 ^ 30)) (need (&1 ≺ C 36)) (need (&1 ≺ C 37)) ;;
  7 ≔ L .mk &1 ;;
  .ite (wideE &7) (need (.not (&4 ≺ rangeE &7))) (.ite (&4 ≺ #30) (need (.low 30 &7 ≺ .shlv #1 &4)) .skip)

def remakeP : Stmt :=
  4 ≔ .low 12 (.shr 16 &0) ;; 5 ≔ .shr 28 &0 ;; 6 ≔ C 3 ;;
  need (&0 ≺ #(2 ^ 32) ⋏ &1 ≺ #(2 ^ 32) ⋏ &2 ≺ #(2 ^ 32)) ;; .ite (&5 ≐ #0) level (
  need (&6 ⊞ &4 ≺ #(2 ^ 31)) ;; 7 ≔ #0 ;;
  .loop (&7 ≺ &4) (8 ≔ L .rp &7 ;; need (inUse &8) ;; .store .st (&6 ⊞ &7) &8 ;; 7 ≔ &7 ⊞ #1) ;;
  .store .gl #3 (&6 ⊞ &4) ;; value ;; .store .gl #3 &6)
where
  level : Stmt :=
    .ite (&0 ≺ #4) (
      .ite (&0 ≐ #1) (need (&1 ⊞ #1 ≺ #Levels.maxParam)) (need (&1 ≺ C 32)) ;;
      .ite (&0 ≺ #2) (need (&2 ≐ #0)) (need (&2 ≺ C 32)) ;; .call 0 .lnode ([&0, &1, &2])) (
    .ite (&0 ≐ #4) (need (madeE &2 &3) ;; .call 0 .inst ([&1, &2])) (.call 0 .lrow ([&1])))
  value : Stmt :=
    .ite (&5 ≐ #6) (within ;; need (&2 ≺ C 34) ;; .call 0 .plug ([&1, &2, &6, &4, #border])) (
    .ite (&5 ≐ #8) (need (.not (C 144 ≺ &1) ⋏ madeE &2 &3) ;; .call 0 .mkcapp ([&1, &2, &6, &4])) (
    .ite (&5 ≐ #2) (.call 0 .intern ([#litH, &1, #0, #0, #0])) (
    leaf ;; .call 0 .intern ([&0, &1, &2, &6, &4]))))
  leaf : Stmt :=
    .ite (&5 ≐ #1) (need (&1 ≺ C 32)) (
    .ite (&5 ≐ #10) (need (&4 ≐ #1 ⋏ .not (C 144 ≺ &1) ⋏ .not (.low 16 &0 ≺ bndOf (L .st &6)))) (
    need ((&5 ≐ #5 ⋏ &2 ≺ .low 16 &0 ⋎ &5 ≐ #9 ⋎ &5 ≐ #11) ⋏ inUse &1 ⋏ .not (.low 16 &0 ≺ bndOf &1))))

end Soulgem.R
