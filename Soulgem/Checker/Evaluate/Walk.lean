module

public import Soulgem.Checker.Recursors.Reducer

/-! Walk records are three cells above the stack: term or value, environment, next; 0 marks a value, 1 is empty. -/

@[expose] public section

namespace Soulgem.R

def room : Nat := 2 ^ 14
def slack : Nat := 2 ^ 13

def stE (r : Exp) (i : Nat) : Exp := L .st (r ⊞ #i)

def recd (t e s x : Nat) : Stmt :=
  need (&6 ⊞ #3 ≺ &5 ⊞ #room) ;; .store .st &6 &t ;; .store .st (&6 ⊞ #1) &e ;; .store .st (&6 ⊞ #2) &s ;;
    x ≔ &6 ;; 6 ≔ &6 ⊞ #3

def find (s i : Exp) : Stmt :=
  12 ≔ s ;; 13 ≔ i ;; .loop (.not (&13 ≐ #0) ⋏ #1 ≺ &12) (12 ≔ stE &12 2 ;; 13 ≔ &13 ⊟ #1)

def resolve (t e : Nat) : Stmt :=
  .loop (.not (&e ≐ #0) ⋏ .shr 58 (L .nd &t) ≐ #48) (find &e (idxE (L .nd &t)) ;; need (#1 ≺ &12) ;;
    t ≔ stE &12 0 ;; e ≔ stE &12 1)

def take (s t e : Nat) : Stmt := t ≔ stE &s 0 ;; e ≔ stE &s 1 ;; s ≔ stE &s 2

def walkP : Stmt :=
  14 ≔ &0 ;; 15 ≔ L .ci &0 ;; 5 ≔ C 3 ;;
  .ite (abbr ⋏ &5 ⊞ #room ≺ #(2 ^ 31) ⋏ .not (L .st (triedE &0) ≐ &0)) (
    .store .gl #3 (&5 ⊞ #room) ;; 6 ≔ &5 ⊞ #2 ;; 9 ≔ #1 ;; 11 ≔ #0 ;; 8 ≔ #0 ;; 10 ≔ &3 ;;
    .loop (.not (&10 ≐ #0)) (10 ≔ &10 ⊟ #1 ;; 7 ≔ L .st (&2 ⊞ &10) ;; recd 7 8 9 9) ;;
    7 ≔ L .cp &15 ⊟ #1 ;; 8 ≔ #1 ;;
    .loop (&11 ≐ #0) (.ite (&5 ⊞ #room ≺ &6 ⊞ #slack) (11 ≔ #2) (10 ≔ L .nd &7 ;; step)) ;;
    when (&11 ≐ #2 ⋏ .not (&10 ≐ #0)) (.store .st (triedE &0) &0) ;;
    last ;; .store .gl #3 &5 ;; 0 ≔ &8) (0 ≔ #0)
where
  abbr : Cnd := L .ck &15 ≐ #4 ⋏ .not (L .cp &15 ≐ #0) ⋏ L .rr (.shl 2 &15 ⊞ #3) ≐ #1
  step : Stmt :=
    .ite (&10 ≺ #(2 ^ 62)) app (.ite (.shr 62 &10 ≐ #1) lam (.ite (.shr 58 &10 ≐ #48) var
      (.ite (.shr 58 &10 ≐ #50) const (11 ≔ #2))))
  app : Stmt := 14 ≔ argE &10 ;; recd 14 8 9 9 ;; 7 ≔ fnE &10
  lam : Stmt := .ite (&9 ≐ #1) (11 ≔ #2) (take 9 14 15 ;; recd 14 15 8 8 ;; 7 ≔ argE &10)
  var : Stmt := resolve 7 8 ;; when (&8 ≐ #0) (11 ≔ #1)
  const : Stmt := 14 ≔ idxE &10 ;; 15 ≔ L .ci &14 ;; .ite abbr (7 ≔ L .cp &15 ⊟ #1 ;; 8 ≔ #1) recursor
  recursor : Stmt :=
    16 ≔ L .rr (rowE &14) ;;
    .ite (&16 ≐ #0) (11 ≔ #2) (find &9 (&16 ⊟ #1) ;;
      .ite (#1 ≺ &12) (28 ≔ stE &12 0 ;; 29 ≔ stE &12 1 ;; 17 ≔ stE &12 2 ;; resolve 28 29 ;; .ite (&29 ≐ #0) (
        .call 18 .whnf [&28, &4] ;; when (rkindE &18 ≐ #2) (.call 18 .natcon [&18]) ;;
        19 ≔ L .rr (rowE &14 ⊞ #2) ⊞ L .rr (rowE (L .va &18) ⊞ #2) ;;
        20 ≔ L .ru (.shl 2 &19 ⊞ #2) ;; 21 ≔ L .ru (.shl 2 &19 ⊞ #3) ;;
        .ite (rkindE &18 ≐ #8 ⋏ L .ru (.shl 2 &19) ≐ &14 ⋏ L .ru (.shl 2 &19 ⊞ #1) ≐ L .va &18 ⋏
            .not (rcntE &18 ≺ &20) ⋏ .not (&21 ≐ #0) ⋏ rcntE &18 ≐ .shr 1 (L .rr (rowE (L .va &18) ⊞ #3))) rule (10 ≔ #0 ;; 11 ≔ #2))
        (11 ≔ #2)) (11 ≔ #2))
  rule : Stmt :=
    22 ≔ rcntE &18 ;; 23 ≔ L .vc &18 ;; 27 ≔ #0 ;; 7 ≔ &21 ⊟ #1 ;; 8 ≔ #1 ;; 24 ≔ L .rr (rowE &14 ⊞ #1) ;;
    .loop (.not (&24 ≐ #0)) (.ite (isLam &7 ⋏ #1 ≺ &9) (24 ≔ &24 ⊟ #1 ;; take 9 25 26 ;; under 25 26) stop) ;;
    24 ≔ &20 ;;
    .loop (.not (&24 ≐ #0)) (.ite (isLam &7) (25 ≔ &22 ⊟ &24 ;; 24 ≔ &24 ⊟ #1 ;; ifArg &22 &23 &25 26 ;; under 26 27) stop) ;;
    9 ≔ &17
  under (t e : Nat) : Stmt := recd t e 8 8 ;; 7 ≔ argE (L .nd &7)
  stop : Stmt := 11 ≔ #2 ;; 20 ≔ #0 ;; 24 ≔ #0
  last : Stmt :=
    10 ≔ &6 ;; 22 ≔ #0 ;;
    .loop (#1 ≺ &9 ⋏ &11 ≐ #1) (take 9 14 15 ;; resolve 14 15 ;;
      .ite (&15 ≐ #0) keep (.ite (L .mk &14 ≐ #0) (.call 14 .fire [&0, &1, &14, &2, #0, &4] ;; keep) (11 ≔ #2))) ;;
    .ite (&11 ≐ #1) (.call 8 .apply [&7, &10, &22, &4]) (8 ≔ #0)
  keep : Stmt := need (&10 ⊞ &22 ≺ &5 ⊞ #room) ;; .store .st (&10 ⊞ &22) &14 ;; 22 ≔ &22 ⊞ #1

def redProg (X : Fn → Stmt) : Fn → Stmt
  | .fire => fireP | .unfold => unfoldP | .walk => walkP | .iota => iotaP | .field => fieldP | .core => coreP
  | .structof => structofP | .plug => plugP | .krule => kruleP | .whnf => whnfP | .cheap => cheapP | .numof => numofP | .near => nearP
  | .reduct => reductP
  | f => X f

end Soulgem.R
