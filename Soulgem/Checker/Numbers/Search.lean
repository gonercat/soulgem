module

public import Soulgem.Checker.Numbers.Mac
public import Soulgem.Checker.Evaluate.ResizeOk

/-! Searches whose results are checked by their callers. All that is proved of them is read off the
text: they write nothing but `dg`. -/

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' m₁ : Mem} {G G₁ : Ghost}

def Off (c : Col) (m m' : Mem) : Prop := ∀ c', c' ≠ c → ∀ i, rd m' c' i = rd m c' i

theorem room_step (hI : Inv m G B) (e : Off .dg m m') : ∀ F, Step m G B m' G F :=
  have g : ∀ i, rd m' .gl i = rd m .gl i := e _ (by decide)
  hI.of_seen (fun c hc => e c (by revert c; decide)) (fun i _ => g i)
    (hI.room (fun c hc => e c (by rintro rfl; exact hc (by decide))) (fun i _ _ => g i) (by rw [R.vsp, g]; exact hI.vsp)).1.tabs

theorem wp_off {f : Fn} {x : Nat} {es : List Exp} {l : Loc} {Q : Mem → Loc → Prop} (hs : (prog X f).onlyCol .dg)
    (S : ∀ F, Step m G B m₁ G₁ F) (hQ : ∀ m₂ v, (∀ F, Step m G B m₂ G₁ F) → Grow m₁ G₁ m₂ G₁ → Off .dg m₁ m₂ → Q m₂ (set l x v)) :
    wp (prog X) (fun _ => True) n (.call x f es) Q m₁ l :=
  wp_call fun _ _ => wp_only hs fun m₂ l₂ h =>
    have S₂ := room_step (S 0).inv h
    hQ m₂ (l₂ 0) (fun F => (S F).trans (S₂ F) (Nat.le_refl _)) (S₂ 0).grow h

theorem wp_room {f : Fn} {x : Nat} {es : List Exp} {l : Loc} {Q : Mem → Loc → Prop} (hs : (prog X f).onlyCol .dg)
    (S : ∀ F, Step m G B m₁ G₁ F) (hQ : ∀ m₂ v, (∀ F, Step m G B m₂ G₁ F) → Grow m₁ G₁ m₂ G₁ → Q m₂ (set l x v)) :
    wp (prog X) (fun _ => True) n (.call x f es) Q m₁ l :=
  wp_off hs S fun m₂ v S₂ K _ => hQ m₂ v S₂ K

def whereP (v a k : Nat) : Stmt := a ≔ L .va &v ;; k ≔ L .vb &v ;; when (bigC v) (a ≔ L .vm &v ;; k ≔ .low 31 &k)

def ones (r a k i : Nat) : Stmt := .ite (&k ≐ #0) (r ≔ #1) (r ≔ #0 ;; i ≔ #0 ;;
  .loop (&i ⊞ #3 ≺ &k) (when (.not (zero4 d)) (r ≔ &r ⊞ .shr 32 (d 0 ⊞ #(2 ^ 32 - 1)) ⊞ .shr 32 (d 1 ⊞ #(2 ^ 32 - 1)) ⊞
    .shr 32 (d 2 ⊞ #(2 ^ 32 - 1)) ⊞ .shr 32 (d 3 ⊞ #(2 ^ 32 - 1))) ;; i ≔ &i ⊞ #4) ;;
  .loop (&i ≺ &k) (when (.not (L .av (&a ⊞ &i) ≐ #0)) (r ≔ &r ⊞ #1) ;; i ≔ &i ⊞ #1))
where d (j : Nat) : Exp := L .av (&a ⊞ &i ⊞ #j)

def fewerP : Stmt :=
  whereP 0 5 6 ;; whereP 1 7 8 ;; 2 ≔ #0 ;; 3 ≔ #0 ;; short 2 5 6 8 ;; short 3 7 8 6 ;;
  .ite (&6 ≺ .shl 1 &2) (note 8 1) (.ite (&8 ≺ .shl 1 &3) (note 6 0) (
    when (&2 ≐ #0) (ones 2 5 6 4) ;; when (&3 ≐ #0) (ones 3 7 8 4) ;;
    .ite (.mul &3 (&6 ⊞ #1) ≺ .mul &2 (&8 ⊞ #1)) (note 3 1) (note 2 0)))
where
  short (r a k k' : Nat) : Stmt := when (#0 ≺ &k ⋏ .shl 4 &k ≺ &k' ⋏ &k ≺ #512) (ones r a k 4)
  note (r v : Nat) : Stmt := .store .dg #rowsAt &r ;; 0 ≔ #v

def qsearchP : Stmt :=
  whereP 0 2 3 ;; whereP 1 4 5 ;;
  .ite (&3 ≐ #0 ⋏ &5 ≐ #0) (10 ≔ &2 ;; 19 ≔ &4 ;; quo ;; .store .dg #0 &11 ;; 0 ≔ #1) (
  6 ≔ #0 ;; .loop (&6 ≺ &5 ⋏ L .av (&4 ⊞ &6) ≐ #0) (6 ≔ &6 ⊞ #1) ;;
  7 ≔ &3 ⊞ #2 ;; copy 7 2 3 #0 ;; 8 ≔ &7 ⊞ &3 ⊞ #1 ;; .store .dg (&7 ⊞ &3) #0 ;; copy 8 4 5 &6 ;;
  .ite (&3 ≺ &5) (.store .dg #0 #0 ;; 0 ≔ #1) (
  5 ≔ &5 ⊟ &6 ;; 7 ≔ &7 ⊞ &6 ;; 3 ≔ &3 ⊟ &6 ;;
  19 ≔ L .dg (&8 ⊞ &5 ⊟ #1) ;; when (.not (&5 ≐ #1)) (19 ≔ &19 ⊞ #1) ;;
  9 ≔ &3 ⊟ &5 ⊞ #1 ;; 0 ≔ &9 ;;
  .loop (.not (&9 ≐ #0)) (9 ≔ &9 ⊟ #1 ;; .store .dg &9 #0 ;; 18 ≔ #1 ;; .loop (.not (&18 ≐ #0)) round)))
where
  copy (d a k : Nat) (t : Exp) : Stmt := .ite (&k ≐ #0) (.store .dg &d &a ;; k ≔ #1) (15 ≔ t ;;
    .loop (&15 ≺ &k) (.store .dg (&d ⊞ (&15 ⊟ t)) (L .av (&a ⊞ &15)) ;; 15 ≔ &15 ⊞ #1))
  quo : Stmt := .ite (.and &19 (&19 ⊟ #1) ≐ #0) (when (.not (&19 ≐ #0)) (11 ≔ .shrv &10 (.ctz &19))) (11 ≔ #0 ;;
    when (.not (&10 ≺ &19)) (12 ≔ #0 ;; .loop (.not (.shr 1 &10 ≺ .shlv &19 &12)) (12 ≔ &12 ⊞ #1) ;; 12 ≔ &12 ⊞ #1 ;;
      .loop (.not (&12 ≐ #0)) (12 ≔ &12 ⊟ #1 ;;
      16 ≔ .shlv &19 &12 ;; when (.not (&10 ≺ &16)) (10 ≔ &10 ⊟ &16 ;; 11 ≔ &11 ⊞ .shlv #1 &12))))
  less : Stmt := 15 ≔ &5 ;;
    .loop (.not (&15 ≐ #0) ⋏ L .dg (&7 ⊞ &9 ⊞ &15 ⊟ #1) ≐ L .dg (&8 ⊞ &15 ⊟ #1)) (15 ≔ &15 ⊟ #1) ;;
    when (.not (&15 ≐ #0) ⋏ L .dg (&7 ⊞ &9 ⊞ &15 ⊟ #1) ≺ L .dg (&8 ⊞ &15 ⊟ #1)) (18 ≔ #0)
  take : Stmt := 13 ≔ #0 ;; 15 ≔ #0 ;;
    .loop (&15 ≺ &5) (12 ≔ .mul &11 (L .dg (&8 ⊞ &15)) ⊞ &13 ;; 16 ≔ L .dg (&7 ⊞ &9 ⊞ &15) ;;
      .store .dg (&7 ⊞ &9 ⊞ &15) (&16 ⊟ .low 32 &12) ;; 13 ≔ .shr 32 &12 ;;
      when (&16 ≺ .low 32 &12) (13 ≔ &13 ⊞ #1) ;; 15 ≔ &15 ⊞ #1) ;;
    .store .dg (&7 ⊞ &9 ⊞ &5) (L .dg (&7 ⊞ &9 ⊞ &5) ⊟ &13) ;; .store .dg &9 (L .dg &9 ⊞ &11)
  round : Stmt := 10 ≔ .shl 32 (L .dg (&7 ⊞ &9 ⊞ &5)) ⊞ L .dg (&7 ⊞ &9 ⊞ &5 ⊟ #1) ;; quo ;;
    when (&11 ≐ #0) (less ;; 11 ≔ #1) ;; when (.not (&18 ≐ #0)) take ;; when (&5 ≐ #1) (18 ≔ #0)

theorem fewer_only : fewerP.onlyCol .dg := by decide
theorem qsearch_only : qsearchP.onlyCol .dg := by decide

end Soulgem.R
