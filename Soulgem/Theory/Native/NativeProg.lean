module

public import Soulgem.Theory.Native.NamesProg
public import Soulgem.Theory.Native.ShutProg

@[expose] public section

namespace Soulgem.R

def nativeRoom : Nat := 2 ^ 12

def namesP : Stmt :=
  4 ≔ #0 ;; 12 ≔ #0 ;;
  .loop (&12 ≺ &10) (.call 4 .nall [L .st (&9 ⊞ &12), &1, &4, #1] ;; 12 ≔ &12 ⊞ #1) ;;
  .loop (.not (L .st &11 ≐ #0)) (12 ≔ L .st &11 ⊟ #1 ;; findKin &12 4 13 14 ;; need (&14 ≺ &4) ;; openP &12 &1 4 13 ;; 11 ≔ &11 ⊞ #1)

def lookP : Stmt := 15 ≔ #0 ;; 12 ≔ #0 ;; .loop (&12 ≺ &10) (when (L .st (&9 ⊞ &12) ≐ #absent) (15 ≔ #1) ;; 12 ≔ &12 ⊞ #1)

/-- Local 6: the duties that failed, a bit for each place among the names. -/
def fails (x : Nat) : Stmt := 6 ≔ .or &6 &x

def itemQ : Stmt :=
  .call 7 .nall [L .st (&8 ⊞ #1), &1, &4, #0] ;; .ite (&7 ≐ #0) (fails 17) (9 ≔ L .st &8 ;;
  when (.not (&9 ≐ #0)) (.call 7 .nall [&9 ⊟ #1, &1, &4, #0] ;; .ite (&7 ≐ #0) (fails 17) (
    .call 7 .nshut [&9 ⊟ #1, L .st (&8 ⊞ #1), &3] ;; when (&7 ≐ #0) (fails 17))))

def itemP : Stmt :=
  10 ≔ L .st (&8 ⊞ #3) ;;
  when (.not (&10 ≐ #0)) (9 ≔ L .st (&8 ⊞ #2) ;; 17 ≔ .shlv #1 (&9 ⊟ &18) ;; 11 ≔ L .st (&8 ⊞ #4) ;; lookP ;; when (&15 ≐ #0) namesP) ;;
  when (&15 ≐ #0) (.ite (L .st (&8 ⊞ #1) ≐ #absent ⋎ L .st &8 ≐ #(absent + 1)) (fails 17) itemQ)

def itemsP (n : Nat) : Stmt :=
  6 ≔ #0 ;; 4 ≔ #0 ;; 5 ≔ #0 ;; .loop (&5 ≺ #n) (8 ≔ &0 ⊞ .mul &5 #5 ;; itemP ;; 5 ≔ &5 ⊞ #1)

def sideP (x : Nat) (a c : Exp) : Stmt :=
  .call x .eval [L .st a, #1, &4, #border] ;; .call x .apply [&x, &1, c, #border]

def condP : Stmt :=
  13 ≔ L .st (&8 ⊞ #4) ⊞ .shl 2 &12 ;; 14 ≔ &1 ⊞ #8 ⊞ .shl 2 &12 ;; need (&14 ⊞ #3 ≺ C 3) ;;
  need (.not (L .st &13 ≐ #absent ⋎ L .st (&13 ⊞ #1) ≐ #absent ⋎ L .st (&13 ⊞ #2) ≐ #absent ⋎ L .st (&13 ⊞ #3) ≐ #absent)) ;;
  7 ≔ L .nd (L .st &13) ;; need (.shr 58 &7 ≐ #50) ;; .call 15 .levels [listE &7, &4] ;; need (&15 ≐ #0) ;;
  .store .st &14 (idxE &7) ;; sideP 7 (&13 ⊞ #1) #3 ;; .store .st (&14 ⊞ #1) &7 ;;
  sideP 7 (&13 ⊞ #2) #3 ;; .store .st (&14 ⊞ #2) &7 ;; sideP 7 (&13 ⊞ #3) #0 ;; .store .st (&14 ⊞ #3) &7

def rowQ : Stmt :=
  11 ≔ L .st (&8 ⊞ #3) ;; 12 ≔ #0 ;; .loop (&12 ≺ &11) (condP ;; 12 ≔ &12 ⊞ #1) ;;
  sideP 9 &8 (L .st (&8 ⊞ #2)) ;; .call 9 .cred [&9, &1 ⊞ #8, &11, #border] ;;
  sideP 10 (&8 ⊞ #1) (L .st (&8 ⊞ #2)) ;; sameP 7 &9 &10 13 14 ;; when (&7 ≐ #0) (fails 18)

/-- The duties that row `&5` rests on, and its own; `gs` has the ends of the runs of rows of one duty. -/
def pickP : List (Nat × Nat × Nat) → Stmt
  | [] => .refuse
  | (e, rests, own) :: gs => .ite (&5 ≺ #e) (17 ≔ #rests ;; 18 ≔ #(2 ^ own)) (pickP gs)

def rowP (gs : List (Nat × Nat × Nat)) : Stmt :=
  pickP gs ;; .ite (.and &6 &17 ≐ #0) (.ite (L .st &8 ≐ #absent ⋎ L .st (&8 ⊞ #1) ≐ #absent) .skip rowQ) (fails 18)

def rowsP (n : Nat) (gs : List (Nat × Nat × Nat)) : Stmt :=
  need (L .dw &3 ≐ #0) ;; .call 4 .self [&3] ;; .call 7 .base [&4] ;; 5 ≔ #0 ;;
  .loop (&5 ≺ #3) (.call 7 .intern [#(13 * 2 ^ 28), #0, &5, #0, #0] ;; .store .st (&1 ⊞ &5) &7 ;; 5 ≔ &5 ⊞ #1) ;;
  .store .st (&1 ⊞ #3) #1 ;; .store .st (&1 ⊞ #4) #1 ;; .store .st (&1 ⊞ #5) #1 ;; 5 ≔ #0 ;;
  .loop (&5 ≺ #n) (8 ≔ &2 ⊞ .mul &5 #5 ;; rowP gs ;; 5 ≔ &5 ⊞ #1)

/-- Locals: 0 items, 1 first free cell, 2 rows, 3 empty level list, 16 old stack size. -/
def nativeP (ni nr : Nat) (gs : List (Nat × Nat × Nat)) : Stmt :=
  16 ≔ C 3 ;; need (&1 ⊞ #nativeRoom ≺ #(2 ^ 31)) ;; .store .gl #3 (&1 ⊞ #nativeRoom) ;; need (.not (epochRowE #(2 ^ 32 - 1) ≺ C 96)) ;;
  .store .gl #96 (epochRowE #(2 ^ 32 - 1)) ;; 18 ≔ &2 ⊞ #(nr * 5) ;; itemsP ni ;; rowsP nr gs ;; .store .gl #3 &16 ;; 0 ≔ &6

end Soulgem.R
