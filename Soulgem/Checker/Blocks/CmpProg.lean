module

public import Soulgem.Checker.Evaluate.Evaluator

@[expose] public section

namespace Soulgem.R.Blk

def keyE (e d s x : Exp) : Exp := .shl 32 e ⊞ .shl 17 d ⊞ .shl 2 s ⊞ x

def Kept (m : Mem) (t : Nat) : Prop := (t < 2 ^ 30 → t < rd m .gl 36) ∧ (2 ^ 30 ≤ t → t < rd m .gl 37)

def keptE (t : Exp) : Cnd := t ≺ C 36 ⋏ t ≺ #(2 ^ 30) ⋎ .not (t ≺ #(2 ^ 30)) ⋏ t ≺ C 37

theorem keptE_ok {m : Mem} {l : Loc} {t : Exp} (h : (keptE t).holds m l) : Kept m (t.eval m l) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1, fun h => absurd h2 (Nat.not_lt.mpr h)⟩
  · exact ⟨fun h => absurd h h1, fun _ => h2⟩

def premE (p g t d s x : Exp) : Cnd := p ≺ C 160 ⋏ L .xg p ≐ cell g t ⋏ L .xe p ≐ keyE &2 d s x

def lowE : Cnd :=
  (wideE (L .mk &0) ⋏ .not (&3 ≺ rangeE (L .mk &0)) ⋎
    .not (wideE (L .mk &0)) ⋏ (.not (&3 ≺ #30) ⋎ .shrv (.low 30 (L .mk &0)) &3 ≐ #0)) ⋏
  (L .mk &0 ≺ #(2 ^ 31) ⋎ .not (&4 ≐ #0) ⋎ L .we (&12 ⊞ #3) ≐ L .we (&12 ⊞ #4))

def cellOf (a b : Col) (t w : Exp) (i x : Nat) : Stmt :=
  .ite (t ≺ #(2 ^ 30)) (x ≔ L a (.mul (idxE w) #3 ⊞ #i)) (x ≔ L b (.mul (idxE w) #3 ⊞ #i))

def cmpVar : Stmt :=
  13 ≔ idxE &10 ;;
  .ite (&13 ≺ &3) (need (.shr 58 &11 ≐ #48 ⋏ idxE &11 ≐ &13)) (
  .ite (.not (&4 ≐ #0)) (need (.shr 58 &11 ≐ #48 ⋏ idxE &11 ≐ &13 ⊞ &4 ⊟ #1)) (
  13 ≔ &13 ⊟ &3 ;;
  .ite (&13 ≺ .shr 16 (L .we (&12 ⊞ #7))) (need (.shr 58 &11 ≐ #48 ⋏ idxE &11 ≐ &13 ⊞ .low 16 (L .we (&12 ⊞ #7)) ⊞ &3)) (
  13 ≔ &13 ⊟ .shr 16 (L .we (&12 ⊞ #7)) ;;
  .ite (.not (&13 ≺ L .we (&12 ⊞ #1)))
    (need (.shr 58 &11 ≐ #48 ⋏ idxE &11 ≐ &13 ⊟ L .we (&12 ⊞ #1) ⊞ L .we (&12 ⊞ #2) ⊞ &3))
    (14 ≔ L .we &12 ;; 15 ≔ L .nd &14 ;; need (&15 ≺ #(2 ^ 62)) ;;
      .loop (.not (&13 ≐ #0)) (14 ≔ fnE &15 ;; 15 ≔ L .nd &14 ;; need (&15 ≺ #(2 ^ 62)) ;; 13 ≔ &13 ⊟ #1) ;;
      need (&3 ⊞ L .we (&12 ⊞ #2) ≺ #(2 ^ 15 - 1) ⋏ premE &6 (argE &15) &1 #0 (&3 ⊞ L .we (&12 ⊞ #2) ⊞ #1) &5)))))

def cmpLevels (f : Fn) (a b : Exp) : Stmt :=
  .ite (.not (&4 ≐ #0)) (13 ≔ L .we (&12 ⊞ #4)) (13 ≔ L .we (&12 ⊞ #3)) ;; 14 ≔ L .we (&12 ⊞ #4) ;;
  .ite (&13 ≐ &14 ⋏ a ≐ b) .skip
    (need (&5 ≺ #2) ;; .call 13 f [a, &13] ;; .call 14 f [b, &14] ;; need (&13 ≐ &14))

def cmpNode : Stmt :=
  .ite (&10 ≺ #(2 ^ 62))
    (need (&11 ≺ #(2 ^ 62) ⋏ premE &6 (fnE &10) (fnE &11) &3 &4 &5 ⋏ premE &7 (argE &10) (argE &11) &3 &4 &5)) (
  .ite (&10 ≺ #(3 * 2 ^ 62))
    (need (.shr 62 &10 ≐ .shr 62 &11 ⋏ premE &6 (fnE &10) (fnE &11) &3 &4 &5 ⋏
      premE &7 (argE &10) (argE &11) (&3 ⊞ #1) &4 &5)) (
  .ite (.shr 58 &10 ≐ #48) cmpVar (
  need (.shr 58 &10 ≐ .shr 58 &11) ;;
  .ite (.shr 58 &10 ≐ #49) (cmpLevels .linst (idxE &10) (idxE &11)) (
  .ite (.shr 58 &10 ≐ #50) (need (idxE &10 ≐ idxE &11) ;; cmpLevels .levels (listE &10) (listE &11)) (
  .ite (.shr 58 &10 ≐ #51)
    (cellOf .lt .wt &0 &10 0 13 ;; cellOf .lt .wt &1 &11 0 14 ;; need (premE &6 &13 &14 &3 &4 &5) ;;
      cellOf .lt .wt &0 &10 1 13 ;; cellOf .lt .wt &1 &11 1 14 ;; need (premE &7 &13 &14 &3 &4 (.or &5 #1)) ;;
      cellOf .lt .wt &0 &10 2 13 ;; cellOf .lt .wt &1 &11 2 14 ;; need (premE &8 &13 &14 (&3 ⊞ #1) &4 &5)) (
  need (.shr 58 &10 ≐ #52) ;;
    cellOf .jt .jw &0 &10 0 13 ;; cellOf .jt .jw &1 &11 0 14 ;; need (&13 ≐ &14) ;;
    cellOf .jt .jw &0 &10 1 13 ;; cellOf .jt .jw &1 &11 1 14 ;; need (&13 ≐ &14) ;;
    cellOf .jt .jw &0 &10 2 13 ;; cellOf .jt .jw &1 &11 2 14 ;; need (premE &6 &13 &14 &3 &4 &5)))))))

def cmpNote : Stmt :=
  need (&10 ≺ #(2 ^ 62) ⋏ &5 ≐ #0 ⋏ &9 ≺ #3) ;; 14 ≔ argE &10 ;; 13 ≔ L .nd (fnE &10) ;;
  when (.not (&9 ≐ #1)) (need (&13 ≺ #(2 ^ 62)) ;; 14 ≔ argE &13 ;; 13 ≔ L .nd (fnE &13)) ;;
  need (.shr 58 &13 ≐ #50) ;; 13 ≔ L .ci (idxE &13) ;; need (L .ck &13 ≐ #4) ;; 13 ≔ L .cp &13 ;; need (.not (&13 ≐ #0)) ;;
  13 ≔ L .nd (&13 ⊟ #1) ;; need (.shr 62 &13 ≐ #1) ;; 13 ≔ L .nd (argE &13) ;;
  when (.not (&9 ≐ #1)) (need (.shr 62 &13 ≐ #1) ;; 13 ≔ L .nd (argE &13)) ;;
  need (.shr 58 &13 ≐ #48 ⋏ idxE &13 ≐ &9 ⊟ #1 ⋏ premE &6 &14 &1 &3 &4 &5)

/-- Locals: 0 skeleton term, 1 stored term, 2 frame, 3 depth, 4 shift + 1 or 0, 5 strength (0 up to annotations, 1 up to
levels, 3 equal), 6 7 8 rows, 9 arguments of a dropped annotation or 0, 10 11 nodes, 12 frame cells. -/
def cmpBody : Stmt :=
  10 ≔ L .nd &0 ;; 11 ≔ L .nd &1 ;; 12 ≔ .shl 3 &2 ;;
  need (&0 ≺ #(2 ^ 31) ⋏ &1 ≺ #(2 ^ 31) ⋏ keptE &0 ⋏ keptE &1 ⋏ .not (&10 ≐ #0) ⋏ .not (&11 ≐ #0) ⋏ &2 ≺ C 161 ⋏ &3 ≺ #(2 ^ 15 - 1) ⋏
    &4 ≺ #(2 ^ 15) ⋏ &5 ≺ #4 ⋏ C 160 ≺ #(2 ^ 32 - 1)) ;;
  .ite (.not (&9 ≐ #0)) cmpNote (.ite (&0 ≐ &1 ⋏ lowE) .skip cmpNode) ;;
  0 ≔ cell &0 &1 ;; .store .xg (C 160) &0 ;; .store .xe (C 160) (keyE &2 &3 &4 &5) ;; 0 ≔ C 160 ;;
  .store .gl #160 (&0 ⊞ #1)

def cmpP : Stmt :=
  9 ≔ &6 ;; 8 ≔ &5 ;; 7 ≔ &4 ;; 6 ≔ &3 ;; 5 ≔ .low 2 &2 ;; 4 ≔ .low 15 (.shr 2 &2) ;; 3 ≔ .low 15 (.shr 17 &2) ;; 2 ≔ .shr 32 &2 ;; cmpBody

/-- Locals: 0 term with arguments, 1 count, 2 first variable, 3 level parameters, 4 level constant, 5 `Frm.mv`. -/
def envP : Stmt :=
  9 ≔ &5 ;; need (&0 ≺ #(2 ^ 31) ⋏ keptE &0 ⋏ .not (L .nd &0 ≐ #0) ⋏ &9 ≺ #(2 ^ 32) ⋏ &1 ≺ #(2 ^ 32) ⋏ &2 ≺ #(2 ^ 32) ⋏ &3 ≺ #(2 ^ 32) ⋏ &4 ≺ #(2 ^ 31 + 1) ⋏ (keptE &4 ⋎ &4 ≐ #(2 ^ 31)) ⋏
    C 161 ≺ #(2 ^ 28)) ;;
  .call 5 .self [&3] ;; 6 ≔ &5 ;;
  when (.not (&4 ≐ #(2 ^ 31))) (7 ≔ L .nd &4 ;; need (.shr 58 &7 ≐ #50 ⋏ .not (L .ci (idxE &7) ≐ #0)) ;;
    .call 6 .levels [listE &7, &5] ;; .call 6 .inst [L .cl (L .ci (idxE &7)), &6]) ;;
  8 ≔ .shl 3 (C 161) ;; .store .we &8 &0 ;; .store .we (&8 ⊞ #1) &1 ;; .store .we (&8 ⊞ #2) &2 ;;
  .store .we (&8 ⊞ #3) &6 ;; .store .we (&8 ⊞ #4) &5 ;; .store .we (&8 ⊞ #5) &4 ;; .store .we (&8 ⊞ #6) &3 ;; .store .we (&8 ⊞ #7) &9 ;; 0 ≔ C 161 ;; .store .gl #161 (&0 ⊞ #1)

def clearP : Stmt := .store .gl #160 #0 ;; .store .gl #161 #0

def noteP : Stmt :=
  .ite (.eq (.var 0) (.lit 0)) (.store .rp (.var 1) (.var 2)) (.ite (.eq (.var 0) (.lit 1)) (.store .bs (.var 1) (.var 2))
    (.ite (.eq (.var 0) (.lit 2)) (.store .rn (.var 1) (.var 2)) .refuse))

end Soulgem.R.Blk
