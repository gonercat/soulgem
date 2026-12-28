module

public import Soulgem.Checker.Blocks.SelfArgs
public import Soulgem.Checker.Blocks.RecFlags

/-! The test that a block with containers is the ordinary mutual block at cell 0 of its link record (Soulgem/Checker/Blocks/FlatLink.lean). Further cells of that record:
4 table of the terms of the constructors and 5 its length (Soulgem/Checker/Blocks/FlatScan.lean), 6 the entry of each constructor, 7 the containers known before each
constructor, 8 for each container a table of paths that tell it from the later ones, 9 for each container a record: a parameter and the path to an own type in it;
from 10 on the tables of Soulgem/Checker/Blocks/FlatTabs.lean. -/

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l l' : Loc} {k x y : Nat} {b : Nat → Nat} {fl : File} {T : Nat → Option Tree} {nm : Nat → Name}

/-! Locals: `&0` block, `&1` link record, `&2` second block, `&3` what its types stand for, `&4` classes before each
group. -/

def ownsLinkP : Stmt := forP 5 (at' (&0) 3) (6 ≔ nth (at' (&0) 4) (&5) ;; 7 ≔ nth (at' (&2) 4) (&5) ;;
  need (L .bs (&3 ⊞ &5) ≐ L .bs (at' (&0) 14 ⊞ at' (&0) 1 ⊞ &5)) ;; ownLinkP 6 (&0) (&4) (at' (&1) 2) (at' (&1) 15) (at' (&1) 16))

def contsLinkP : Stmt := forP 5 (at' (&0) 6) (6 ≔ nth (at' (&0) 7) (&5) ;; 7 ≔ nth (at' (&1) 3) (&5) ;; 8 ≔ L .bs (&4 ⊞ (&5 ⊞ #1)) ;;
  contTabsP 9 (&1) (&6) (&7) (at' (&0) 13) ;;
  forP 9 (at' (&6) 3) (10 ≔ nth (at' (&6) 4) (&9) ;; 11 ≔ nth (at' (&2) 4) (&8 ⊞ &9) ;; contLinkP 10 (&0) (&4) (at' (&1) 2) (&6) (&7) (L .bs (&3 ⊞ (&8 ⊞ &9))) (at' (&0) 13) (at' (&1) 15) (at' (&1) 16)))

def rootsP : Stmt :=
  forP 6 (at' (&2) 3) (7 ≔ nth (at' (&2) 4) (&6) ;; 8 ≔ L .bs (at' (&0) 16 ⊞ &6) ;; forP 9 (at' (&7) 3) (10 ≔ &8 ⊞ &9 ;; 11 ≔ L .bs (at' (&1) 6 ⊞ &10) ;;
    12 ≔ nth (at' (&1) 4) (&11) ;; 13 ≔ nth (at' (&7) 4) (&9) ;; 14 ≔ at' (&1) 7 ⊞ &10 ;; need (&11 ≺ at' (&1) 5 ⋏ (at' (&1) 16 ≐ #0 ⋏ L .bs (&12) ≐ at' (&13) 6 ⋎ .not (at' (&1) 16 ≐ #0) ⋏ L .bs (&12) ≐ at' (&13) 14) ⋏ at' (&12) 1 ≐ #0 ⋏
      at' (&12) 2 ≐ L .bs (&14) ⋏ at' (&12) 3 ≐ at' (&14) 1)))

def knownP : Stmt :=
  need (L .bs (at' (&1) 7) ≐ #0 ⋏ L .bs (at' (&1) 7 ⊞ L .bs (at' (&0) 16 ⊞ at' (&0) 9)) ≐ at' (&0) 6) ;;
    forP 6 (at' (&0) 6) (need (.not (L .bs (at' (&1) 7 ⊞ L .bs (at' (&0) 16 ⊞ L .bs (&4 ⊞ (&6 ⊞ #1)))) ≺ &6 ⊞ #1)))

def apartsP : Stmt := forP 5 (at' (&0) 6) (forP 6 (at' (&0) 6) (when (&5 ≺ &6) (7 ≔ L .bs (&3 ⊞ L .bs (&4 ⊞ (&5 ⊞ #1))) ;;
  8 ≔ L .bs (&3 ⊞ L .bs (&4 ⊞ (&6 ⊞ #1))) ;; 9 ≔ L .bs (L .bs (at' (&1) 8 ⊞ &5) ⊞ &6) ;; apartP 10 (&7) (&8) (&9) (at' (&1) 13) (at' (&1) 14) (fun p q => .not (p ≐ q)) fun _ _ => #0 ≐ #0)))

def namedP : Stmt := forP 5 (at' (&0) 6) (6 ≔ nth (at' (&0) 7) (&5) ;; 7 ≔ L .bs (at' (&1) 9 ⊞ &5) ;; need (L .bs (&7) ≺ at' (&6) 1) ;; 8 ≔ L .bs (at' (&6) 2 ⊞ L .bs (&7)) ;;
  need (usedC (&8)) ;; findsP 8 (at' (&7) 1) (at' (&0) 3))

def scansP : Stmt :=
  5 ≔ at' (&1) 4 ;; 6 ≔ at' (&2) 8 ;; 7 ≔ at' (&2) 1 ⊞ at' (&2) 3 ;; 8 ≔ at' (&2) 3 ;; 9 ≔ &4 ;; 10 ≔ at' (&0) 6 ;; scanP 5 (at' (&1) 5)

def flatP : Stmt :=
  1 ≔ at' (&0) 20 ;; 2 ≔ L .bs (&1) ;; 3 ≔ at' (&1) 1 ;; 4 ≔ at' (&0) 17 ;;
  need (at' (&2) 1 ≐ at' (&0) 1 ⋏ at' (&2) 2 ≐ at' (&0) 2 ⋏ at' (&2) 5 ≐ at' (&0) 5 ⋏ at' (&2) 3 ≐ at' (&0) 9 ⋏ at' (&2) 6 ≐ #0 ⋏ at' (&0) 14 ⊞ at' (&0) 1 ≺ #(2 ^ 32) ⋏
    at' (&2) 1 ⊞ at' (&2) 3 ≺ #(2 ^ 32)) ;;
  putsP 5 (at' (&1) 2) (at' (&0) 9) (&3) #0 ;; putsP 5 (at' (&0) 13) (at' (&0) 3) (at' (&0) 14) (at' (&0) 1) ;; when (.not (at' (&0) 6 ≐ #0)) (levelTabsP 5 (&1)) ;; unmarkP 5 (&0) (&1) ;; ownsLinkP ;; contsLinkP ;; apartsP ;; selfP ;; namedP ;;
  scansP ;; rootsP ;; knownP

structure Here (l : Loc) (b : Nat → Nat) (q X q' V O : Nat) : Prop where
  h0 : l 0 = q
  h1 : l 1 = X
  h2 : l 2 = q'
  h3 : l 3 = V
  h4 : l 4 = O

namespace Here

variable {q X q' V O : Nat} (h : Here l b q X q' V O)
include h

theorem on (L : Below 5 l l') : Here l' b q X q' V O :=
  ⟨(L 0 (by omega)).trans h.h0, (L 1 (by omega)).trans h.h1, (L 2 (by omega)).trans h.h2, (L 3 (by omega)).trans h.h3, (L 4 (by omega)).trans h.h4⟩

theorem v0 (hx : 5 ≤ x) : Val m x l (&0) q := .loc h.h0 (by omega)
theorem v1 (hx : 5 ≤ x) : Val m x l (&1) X := .loc h.h1 (by omega)
theorem v2 (hx : 5 ≤ x) : Val m x l (&2) q' := .loc h.h2 (by omega)
theorem v3 (hx : 5 ≤ x) : Val m x l (&3) V := .loc h.h3 (by omega)
theorem v4 (hx : 5 ≤ x) : Val m x l (&4) O := .loc h.h4 (by omega)

end Here

def RowsWf (b : Nat → Nat) (M : Mem) (q : Nat) : Prop :=
  ∀ g ≤ b (q + 6), ∀ s < groupCount b q g, ∀ i < ctorCount b (groupTypes b q g) s, CtorWf M (ctorRow b (groupTypes b q g) s i)

section
variable {q X q' V : Nat} (N : Naming) [CmpHost N B] [H : FileHost B M fl] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) (E : Here l b q X q' V (b (q + 17)))
  (q32 : q < 2 ^ 32) (X32 : X < 2 ^ 32) (q32' : q' < 2 ^ 32) (V32 : V < 2 ^ 32) (R : RowsWf b M q)
include N H hI hb E q32 X32 q32' V32 R

theorem ownsLinkP_ok {f : Frm} {r : Name} (F : FrmAt m G (b (X + 2)) f) (MT : MapOk G.term b (b (X + 15)) (Moves (some r) ([]) ([])) (b (X + 16))) (z32 : b (q + 14) + b (q + 1) < 2 ^ 32) : Shows P m 5 ownsLinkP l (∀ s < b (q + 3),
    b (V + s) = b (b (q + 14) + b (q + 1) + s) ∧ OwnLink G.term b M r (b (X + 16)) q (b (q + 4) + 16 * s) (b (q' + 4) + 16 * s) f.raw) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have q3 := b32 (q + 3); have q4 := b32 (q + 4); have q4' := b32 (q' + 4)
  refine .all (Nat.le_refl _) ((E.v0 (Nat.le_refl _)).at_ hb (by omega) 3) (by omega) fun s hs l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => ?_
  have E1 := E.on L1; have E2 := E1.on (L2.mono (by omega)); have E3 := E2.on (L3.mono (by omega))
  have e2 := e2.trans (((E1.v0 (by omega)).at_ hb (by omega) 4).nth (.loc e1 (by omega)) q4 (by omega) : Val m 6 l1 _ _).now
  have e3 := e3.trans (((E2.v2 (by omega)).at_ hb (by omega) 4).nth (.loc ((L2 5 (by omega)).trans e1) (by omega)) q4' (by omega) : Val m 7 l2 _ _).now
  have s3 : l3 5 = s := (L3 5 (by omega)).trans ((L2 5 (by omega)).trans e1)
  refine .need' fun g => ?_
  have g : _ = _ := g
  rw [((((E3.v3 (by omega) : Val m 8 l3 _ _).add (.loc s3 (by omega)) (by omega)).cell hb)).now,
    (((((E3.v0 (by omega) : Val m 8 l3 _ _).at_ hb (by omega) 14).add ((E3.v0 (by omega)).at_ hb (by omega) 1) (by omega)).add (.loc s3 (by omega)) (by omega)).cell hb).now] at g
  exact .lower ((ownLinkP_ok (x := 6) N hI hb (E3.v0 (by omega)) (E3.v4 (by omega)) ((E3.v1 (by omega)).at_ hb (by omega) 2) (b32 _) F
    ((E3.v1 (by omega)).at_ hb (by omega) 15) ((E3.v1 (by omega)).more hb (by omega) 16 (by decide)) (b32 _) (b32 _) MT ((L3 6 (by omega)).trans e2) e3 q32
    (by omega) (by omega) (R 0 (Nat.zero_le _) s hs)).weaken fun h => ⟨g, h⟩) (by omega)

structure ContsLink (T : Nat → Option Tree) (b : Nat → Nat) (M : Mem) (r : Name) (q X q' V g : Nat) (qs : List Name) (ls : List RawLevel) (W Z : Nat → Tree) : Prop where
  tabs : ContTabs T b r (b (q + 7) + 16 * g) (b (X + 3) + 16 * g) qs ls Z
  types : qs.Nodup → let J := b (q + 7) + 16 * g; let o := offAt b q (g + 1); let Y := b (X + 3) + 16 * g
    ∀ s < b (J + 3), ContLink T b M r (b (X + 16)) q (b (J + 1)) (b Y) (b (J + 4) + 16 * s) (b (q' + 4) + 16 * (o + s)) (b (V + (o + s))) qs ls W Z
      (typesPut T b (b Y) (b (J + 1)))

theorem contsLinkP_ok [LH : LevHost nm B] {fw fz : Frm} {r : Name} (Fw : FrmAt m G (b (X + 2)) fw) (Fz : FrmAt m G (b (q + 13)) fz)
    (MT : MapOk G.term b (b (X + 15)) (Moves (some r) ([]) ([])) (b (X + 16))) (S : b (q + 6) ≠ 0 → LevelTabs nm m b X)
    (C : ∀ g < b (q + 6), ∃ c qs ls, LevNames M b G.term (b (q + 7) + 16 * g) c qs ls) : Shows P m 5 contsLinkP l (∀ g < b (q + 6), ∀ c qs ls,
      LevNames M b G.term (b (q + 7) + 16 * g) c qs ls → ContsLink G.term b M r q X q' V g qs ls fw.raw fz.raw) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have q6 := b32 (q + 6); have q7 := b32 (q + 7); have X3 := b32 (X + 3); have O := b32 (q + 17); have q4' := b32 (q' + 4)
  refine .all (Nat.le_refl _) ((E.v0 (Nat.le_refl _)).at_ hb (by omega) 6) (by omega) fun g hg l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 =>
    .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
  obtain ⟨c, qs, ls, K⟩ := C g hg
  have E1 := E.on L1; have E2 := E1.on (L2.mono (by omega)); have E3 := E2.on (L3.mono (by omega)); have E4 := E3.on (L4.mono (by omega))
  have e2 := e2.trans (((E1.v0 (by omega)).at_ hb (by omega) 7).nth (.loc e1 (by omega)) q7 (by omega) : Val m 6 l1 _ _).now
  have g2 : l2 5 = g := (L2 5 (by omega)).trans e1
  have e3 := e3.trans (((E2.v1 (by omega)).at_ hb (by omega) 3).nth (.loc g2 (by omega)) X3 (by omega) : Val m 7 l2 _ _).now
  have g3 : l3 5 = g := (L3 5 (by omega)).trans g2
  have e4 : l4 8 = offAt b q (g + 1) := e4.trans ((((E3.v4 (by omega)).add ((Val.loc g3 (by omega)).add .lit (by omega)) (by omega)).cell hb : Val m 8 l3 _ _).now)
  have o32 : offAt b q (g + 1) < 2 ^ 32 := b32 _
  obtain ⟨J, hJ⟩ : ∃ J, J = b (q + 7) + 16 * g := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = b (X + 3) + 16 * g := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = offAt b q (g + 1) := ⟨_, rfl⟩
  rw [← hJ] at e2 K; rw [← hY] at e3; rw [← ho] at e4 o32
  have J41 : J < 2 ^ 41 := by omega
  have Y41 : Y < 2 ^ 41 := by omega
  have j4 : l4 6 = J := (L4 6 (by omega)).trans ((L3 6 (by omega)).trans e2)
  have y4 : l4 7 = Y := (L4 7 (by omega)).trans e3
  have vj : Val m 9 l4 (&6) J := .loc j4 (by omega)
  have vy : Val m 9 l4 (&7) Y := .loc y4 (by omega)
  have vo : Val m 9 l4 (&8) o := .loc e4 (by omega)
  refine Shows.weaken (F := ContsLink G.term b M r q X q' V g qs ls fw.raw fz.raw) ?_ fun h c' qs' ls' K' => by
    rw [← hJ] at K'; cases K.head.symm.trans K'.head; cases K.names.trans K'.names.symm; exact h
  refine .seq (contTabsP_ok (nm := nm) N hI hb (E4.v1 (by omega)) vj vy ((E4.v0 (by omega)).at_ hb (by omega) 13) (b32 _) Fz X32 J41 Y41 (S (by omega)) K MT)
    fun l5 L5 ⟨h5, f', F', hf'⟩ => ?_
  have J3 := b32 (J + 3); have J4 := b32 (J + 4)
  refine Shows.weaken (F := ∀ s < b (J + 3), MapOk G.term b (b (Y + 9)) (Moves none qs ls) (b (Y + 10)) → ContLink G.term b M r (b (X + 16)) q (b (J + 1)) (b Y) (b (J + 4) + 16 * s)
      (b (q' + 4) + 16 * (o + s)) (b (V + (o + s))) qs ls fw.raw fz.raw f'.raw) ?_ fun h => by
    subst hJ hY ho
    exact ⟨h5, fun nd s hs => hf' ▸ h s hs (h5.map nd)⟩
  have E5 := E4.on (L5.mono (by omega))
  refine .all (Nat.le_refl _) ((vj.at_ hb J41 3).on L5 (Nat.le_refl _)) (by omega) fun s hs l6 L6 e6 => .let_ (Nat.le_refl _) fun l7 L7 e7 => .let_ (Nat.le_refl _) fun l8 L8 e8 => ?_
  have L6' := L5.trans L6
  have e7 := e7.trans ((((vj.at_ hb J41 4).on L6' (Nat.le_refl _)).up (by omega)).nth (.loc e6 (by omega)) J4 (by omega) : Val m 10 l6 _ _).now
  have L7' := L6'.trans (L7.mono (by omega))
  have E7 := E4.on (L7'.mono (by omega))
  have s7 : l7 9 = s := (L7 9 (by omega)).trans e6
  have os : o + s < 2 ^ 33 := by omega
  have e8 : l8 11 = b (q' + 4) + 16 * (o + s) := by
    rw [e8]
    have h1 := ((E7.v2 (by omega) : Val m 11 l7 _ _).at_ hb (by omega) 4).now
    have h2 := (((vo.on L7' (Nat.le_refl _)).up (by omega)).add (.loc s7 (by omega)) (by omega) : Val m 11 l7 _ _).now
    simp only [Exp.eval] at h1 h2 ⊢; rw [h1, h2]; omega
  have L8' := L7'.trans (L8.mono (by omega))
  have E8 := E4.on (L8'.mono (by omega))
  have up : ∀ {e v}, Val m 9 l4 e v → Val m 12 l8 e v := fun h => (h.on L8' (Nat.le_refl _)).up (by omega)
  have vs : Val m 12 l8 (&9) s := .loc ((L8 9 (by omega)).trans s7) (by omega)
  exact .lower (contLinkP_ok (x := 10) N hI hb (E8.v0 (by omega)) (E8.v4 (by omega)) ((E8.v1 (by omega)).at_ hb (by omega) 2) (b32 _) Fw (up vj) (up vy)
    (((E8.v3 (by omega)).add ((up vo).add vs (by omega)) (by omega)).cell hb) ((E8.v0 (by omega)).at_ hb (by omega) 13) (b32 _) Fz F' ((L8 10 (by omega)).trans e7) e8 q32 J41 Y41 (by omega) (by omega)
    (hJ ▸ R (g + 1) hg s (by subst hJ; exact hs)) ((E8.v1 (by omega)).at_ hb (by omega) 15) ((E8.v1 (by omega)).more hb (by omega) 16 (by decide)) (b32 _) (b32 _) MT) (by omega)

omit [CmpHost N B] H q32 X32 q32' R hI [Tabs B] N E in
theorem offs_cell {x : Nat} {e : Exp} {g : Nat} (E' : Here l' b q X q' V (b (q + 17))) (hx : 5 ≤ x) (h : Val m x l' e g) (hg : g < 2 ^ 32) :
    Val m x l' (L .bs (&3 ⊞ L .bs (&4 ⊞ (e ⊞ #1)))) (b (V + offAt b q (g + 1))) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have O := b32 (q + 17); have := b32 (b (q + 17) + (g + 1))
  exact ((E'.v3 hx).add (((E'.v4 hx).add (h.add .lit (by omega)) (by omega)).cell hb) (by omega)).cell hb

omit q32' R H in
theorem apartsP_ok [LH : LevHost nm B] (S : b (q + 6) ≠ 0 → LevelTabs nm m b X) : Shows P m 5 apartsP l (∀ g < b (q + 6), ∀ h < b (q + 6), g < h →
    tmAt G.term (b (V + offAt b q (g + 1))) ≠ tmAt G.term (b (V + offAt b q (h + 1)))) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have q6 := b32 (q + 6); have X8 := b32 (X + 8)
  refine .all (Nat.le_refl _) ((E.v0 (Nat.le_refl _)).at_ hb (by omega) 6) (by omega) fun g hg l1 L1 e1 =>
    .all (Nat.le_refl _) (((E.on L1).v0 (by omega)).at_ hb (by omega) 6) (by omega) fun h hh l2 L2 e2 => ?_
  have g2 : l2 5 = g := (L2 5 (by omega)).trans e1
  have E2 := (E.on L1).on (L2.mono (by omega))
  refine (Shows.when (F := tmAt G.term (b (V + offAt b q (g + 1))) ≠ tmAt G.term (b (V + offAt b q (h + 1)))) fun _ => ?_).weaken
    fun k hlt => k (show l2 5 < l2 6 by rw [g2, e2]; exact hlt)
  refine .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 => .let_ (Nat.le_refl _) fun l5 L5 e5 => ?_
  have e3 := e3.trans (offs_cell hb V32 E2 (by omega) (.loc g2 (by omega) : Val m 7 l2 _ _) (by omega)).now
  have E3 := E2.on (L3.mono (by omega))
  have e4 := e4.trans (offs_cell hb V32 E3 (by omega) (.loc ((L3 6 (by omega)).trans e2) (by omega) : Val m 8 l3 _ _) (by omega)).now
  have E4 := E3.on (L4.mono (by omega))
  have E5 := E4.on (L5.mono (by omega))
  have L24 := (L3.trans (L4.mono (by omega)))
  have b8 := b32 (b (X + 8) + g)
  have e5 := e5.trans ((((((E4.v1 (by omega)).at_ hb (by omega) 8).add (.loc ((L24 5 (by omega)).trans g2) (by omega)) (by omega)).cell hb).add
    (.loc ((L24 6 (by omega)).trans e2) (by omega)) (by omega)).cell hb : Val m 9 l4 _ _).now
  have e3 := (L5 7 (by omega)).trans ((L4 7 (by omega)).trans e3)
  have e4 := (L5 8 (by omega)).trans e4
  have S := S (by omega)
  refine ((apartP_ok (nm := nm) (x := 10) N hI hb (Val.loc e5 (by omega)).is (Val.loc e3 (by omega)).is (Val.loc e4 (by omega)).is ((E5.v1 (by omega)).at_ hb (by omega) 13).is
    ((E5.v1 (by omega)).at_ hb (by omega) 14).is (Nat.lt_trans (b32 _) (by decide)) (b32 _) (b32 _) S.ids (R := (· ≠ ·)) (S := fun _ _ => True) (fun l' _ e e' p p' he he' hp hp' hd h => ?_)
    fun _ _ _ _ _ _ _ _ _ _ => trivial).weaken fun ⟨u, v, hu, hv, h⟩ => ?_)
  · have hd : ¬ e.eval m l' = e'.eval m l' := hd
    exact hd (he.trans ((S.tab.inj LH.inj hp hp' h).trans he'.symm))
  · rw [tmAt, tmAt, hu, hv]; exact h.ne fun _ _ h => h

omit H q32' V32 R in
theorem namedP_ok : Shows P m 5 namedP l (∀ g < b (q + 6), ∃ a ∈ paramsOf G.term b (b (q + 7) + 16 * g), ∃ i < b (q + 3), a.reads i) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have q6 := b32 (q + 6); have q7 := b32 (q + 7); have X9 := b32 (X + 9)
  refine .all (Nat.le_refl _) ((E.v0 (Nat.le_refl _)).at_ hb (by omega) 6) (by omega) fun g hg l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 =>
    .let_ (Nat.le_refl _) fun l3 L3 e3 => .need' fun g1 => .set' (Nat.le_refl _) fun l4 L4 e4 => .need' fun g2 => ?_
  have E1 := E.on L1; have E2 := E1.on (L2.mono (by omega)); have E3 := E2.on (L3.mono (by omega)); have E4 := E3.on (L4.mono (by omega))
  have e2 := e2.trans (((E1.v0 (by omega)).at_ hb (by omega) 7).nth (.loc e1 (by omega)) q7 (by omega) : Val m 6 l1 _ _).now
  have e3 := e3.trans ((((E2.v1 (by omega)).at_ hb (by omega) 9).add (.loc ((L2 5 (by omega)).trans e1) (by omega)) (by omega)).cell hb : Val m 7 l2 _ _).now
  obtain ⟨J, hJ⟩ : ∃ J, J = b (q + 7) + 16 * g := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = b (b (X + 9) + g) := ⟨_, rfl⟩
  have Y32 : Y < 2 ^ 32 := hY ▸ b32 _
  rw [← hJ] at e2 ⊢; rw [← hY] at e3
  have vj : Val m 8 l3 (&6) J := .loc ((L3 6 (by omega)).trans e2) (by omega)
  have vy : Val m 8 l3 (&7) Y := .loc e3 (by omega)
  have g1 : _ < _ := g1
  rw [(vy.cell hb).now, (vj.at_ hb (by omega) 1).now] at g1
  have b2 := b32 (J + 2); have bY := b32 Y
  have e4 := e4.trans (((vj.at_ hb (by omega) 2).add (vy.cell hb) (by omega)).cell hb).now
  obtain ⟨u, hu⟩ := usedC_ok N hI (show (&8).eval m l4 = _ from e4) g2
  refine ((findsP_ok (x := 8) (u := u) N hI hb ((vy.on L4 (by omega)).at_ hb (by omega) 1 |>.is) ((E4.v0 (by omega)).at_ hb (by omega) 3).is (b32 _) (e4 ▸ hu)).weaken fun h => ?_)
  exact ⟨u, List.mem_map.mpr ⟨b Y, List.mem_range.mpr g1, by rw [tmAt, hu]; rfl⟩, h⟩

def RootsOk (T : Nat → Option Tree) (b : Nat → Nat) (q X q' : Nat) : Prop :=
  ∀ p < b (q' + 3), ∀ i < b (b (q' + 4) + 16 * p + 3), let u := moAt b q p + i; let c := ctorCell b (b (q' + 4) + 16 * p) i
    ∃ j < b (X + 5), let e := b (X + 4) + 16 * j
      b e = rootAt b (b (X + 16)) c ∧ b (e + 1) = 0 ∧ b (e + 2) = b (b (X + 7) + u) ∧ b (e + 3) = b (b (X + 7) + u + 1)

omit [CmpHost N B] H V32 R hI N [Tabs B] in
theorem rootsP_ok : Shows P m 6 rootsP l (RootsOk T b q X q') := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have a1 := b32 (q' + 3); have a2 := b32 (q' + 4); have a3 := b32 (q + 16); have X4 := b32 (X + 4); have X6 := b32 (X + 6); have X7 := b32 (X + 7)
  refine .all (Nat.le_refl _) ((E.v2 (by omega)).at_ hb (by omega) 3) (by omega) fun p hp l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => ?_
  have E1 := E.on (L1.mono (by omega)); have E2 := E1.on (L2.mono (by omega)); have E3 := E2.on (L3.mono (by omega))
  have e2 := e2.trans (((E1.v2 (by omega)).at_ hb (by omega) 4).nth (.loc e1 (by omega)) a2 (by omega) : Val m 7 l1 _ _).now
  have e3 : l3 8 = moAt b q p := e3.trans ((((E2.v0 (by omega)).more hb (by omega) 16 (by decide)).add (.loc ((L2 6 (by omega)).trans e1) (by omega)) (by omega)).cell hb : Val m 8 l2 _ _).now
  obtain ⟨p', hp'⟩ : ∃ p', p' = b (q' + 4) + 16 * p := ⟨_, rfl⟩
  rw [← hp'] at e2 ⊢
  have c3 := b32 (p' + 3); have c4 := b32 (p' + 4); have m32 : moAt b q p < 2 ^ 32 := b32 _
  have vp : Val m 9 l3 (&7) p' := .loc ((L3 7 (by omega)).trans e2) (by omega)
  have vm : Val m 9 l3 (&8) (moAt b q p) := .loc e3 (by omega)
  refine .all (Nat.le_refl _) (vp.at_ hb (by omega) 3) (by omega) fun i hi l4 L4 e4 => .let_ (Nat.le_refl _) fun l5 L5 e5 => .let_ (Nat.le_refl _) fun l6 L6 e6 =>
    .let_ (Nat.le_refl _) fun l7 L7 e7 => .let_ (Nat.le_refl _) fun l8 L8 e8 => .let_ (Nat.le_refl _) fun l9 L9 e9 => .need fun ⟨g1, g2, g3, g4, g5⟩ => ?_
  have E4 := E3.on (L4.mono (by omega)); have E5 := E4.on (L5.mono (by omega)); have E6 := E5.on (L6.mono (by omega)); have E7 := E6.on (L7.mono (by omega))
  have E8 := E7.on (L8.mono (by omega)); have E9 := E8.on (L9.mono (by omega))
  have e5 : l5 10 = moAt b q p + i := e5.trans (((vm.on L4 (Nat.le_refl _)).up (by omega)).add (.loc e4 (by omega)) (by omega) : Val m 10 l4 _ _).now
  obtain ⟨u, hu⟩ : ∃ u, u = moAt b q p + i := ⟨_, rfl⟩
  rw [← hu] at e5
  have u33 : u < 2 ^ 33 := by omega
  have e6 : l6 11 = b (b (X + 6) + u) := e6.trans ((((E5.v1 (by omega)).at_ hb (by omega) 6).add (.loc e5 (by omega)) (by omega)).cell hb : Val m 11 l5 _ _).now
  obtain ⟨j, hj⟩ : ∃ j, j = b (b (X + 6) + u) := ⟨_, rfl⟩
  have j32 : j < 2 ^ 32 := hj ▸ b32 _
  rw [← hj] at e6
  have e7 : l7 12 = b (X + 4) + 16 * j := e7.trans (((E6.v1 (by omega)).at_ hb (by omega) 4).nth (.loc e6 (by omega)) X4 (by omega) : Val m 12 l6 _ _).now
  have L47 := L5.trans ((L6.mono (by omega)).trans (L7.mono (by omega)))
  have vp7 : Val m 13 l7 (&7) p' := (vp.on (L4.trans (L47.mono (by omega))) (Nat.le_refl _)).up (by omega)
  have e8 : l8 13 = ctorCell b p' i := e8.trans ((vp7.at_ hb (by omega) 4).nth (.loc ((L47 9 (by omega)).trans e4) (by omega)) c4 (by omega)).now
  have u8 : l8 10 = u := (L8 10 (by omega)).trans ((L7 10 (by omega)).trans ((L6 10 (by omega)).trans e5))
  have e9 : l9 14 = b (X + 7) + u := e9.trans (((E8.v1 (by omega)).at_ hb (by omega) 7).add (.loc u8 (by omega)) (by omega) : Val m 14 l8 _ _).now
  have cc : ctorCell b p' i < 2 ^ 41 := by unfold ctorCell; omega
  have ve : Val m 15 l9 (&12) (b (X + 4) + 16 * j) := .loc ((L9 12 (by omega)).trans ((L8 12 (by omega)).trans e7)) (by omega)
  have vc : Val m 15 l9 (&13) (ctorCell b p' i) := .loc ((L9 13 (by omega)).trans e8) (by omega)
  have vh : Val m 15 l9 (&14) (b (X + 7) + u) := .loc e9 (by omega)
  have g1 : l9 11 < _ := g1
  have g2 : b (b (X + 4) + 16 * j) = rootAt b (b (X + 16)) (ctorCell b p' i) := by
    have v16 := ((E9.v1 (by omega) : Val m 15 l9 _ _).more hb (by omega) 16 (by decide)).now
    unfold rootAt
    rcases g2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1 : _ = 0 := h1
      have h2 : _ = _ := h2
      rw [v16] at h1
      rw [(ve.cell hb).now, (vc.at_ hb cc 6).now] at h2
      rw [ite_eq_left h1, h2]
    · have h1 : ¬ _ = 0 := h1
      have h2 : _ = _ := h2
      rw [v16] at h1
      rw [(ve.cell hb).now, (vc.at_ hb cc 14).now] at h2
      rw [ite_eq_right h1, h2]
  have g3 : _ = _ := g3
  have g4 : _ = _ := g4
  have g5 : _ = _ := g5
  rw [((E9.v1 (by omega) : Val m 15 l9 _ _).at_ hb (by omega) 5).now, (L9 11 (by omega)).trans ((L8 11 (by omega)).trans ((L7 11 (by omega)).trans e6))] at g1
  rw [(ve.at_ hb (by omega) 1).now] at g3
  rw [(ve.at_ hb (by omega) 2).now, (vh.cell hb).now] at g4
  rw [(ve.at_ hb (by omega) 3).now, (vh.at_ hb (by omega) 1).now] at g5
  rw [← hu]
  exact ⟨j, g1, g2, g3, g4, g5⟩

def KnownOk (b : Nat → Nat) (q X : Nat) : Prop :=
  b (b (X + 7)) = 0 ∧ b (b (X + 7) + moAt b q (b (q + 9))) = b (q + 6) ∧ ∀ g < b (q + 6), g + 1 ≤ b (b (X + 7) + moAt b q (offAt b q (g + 1)))

omit [CmpHost N B] H V32 R hI N [Tabs B] q32' in
theorem knownP_ok : Shows P m 6 knownP l (KnownOk b q X) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have a3 := b32 (q + 16); have X7 := b32 (X + 7); have a9 := b32 (q + 9); have q6 := b32 (q + 6)
  have cell : ∀ {l' : Loc} {x : Nat} {e : Exp} {j : Nat}, Here l' b q X q' V (b (q + 17)) → 5 ≤ x → Val m x l' e j → j < 2 ^ 33 →
      Val m x l' (L .bs (at' (&1) 7 ⊞ L .bs (at' (&0) 16 ⊞ e))) (b (b (X + 7) + moAt b q j)) := fun {l' x e j} E' hx h hj => by
    have m32 : b (b (q + 16) + j) < 2 ^ 32 := b32 _
    exact (((E'.v1 hx).at_ hb (by omega) 7).add ((((E'.v0 hx).more hb (by omega) 16 (by decide)).add h (by omega)).cell hb) (by omega)).cell hb
  refine Shows.weaken (F := (b (b (X + 7)) = 0 ∧ b (b (X + 7) + moAt b q (b (q + 9))) = b (q + 6)) ∧ ∀ g < b (q + 6), g + 1 ≤ b (b (X + 7) + moAt b q (offAt b q (g + 1))))
    (.both (.need fun ⟨g1, g2⟩ => ?_) fun l1 L1 _ => ?_) fun h => ⟨h.1.1, h.1.2, h.2⟩
  · have g1 : _ = _ := g1
    have g2 : _ = _ := g2
    rw [(((E.v1 (by omega) : Val m 6 l _ _).at_ hb (by omega) 7).cell hb).now] at g1
    rw [(cell E (by omega) ((E.v0 (by omega) : Val m 6 l _ _).at_ hb (by omega) 9) (by omega)).now, ((E.v0 (by omega) : Val m 6 l _ _).at_ hb (by omega) 6).now] at g2
    exact ⟨g1, g2⟩
  · have E1 := E.on (L1.mono (by omega))
    refine .all (Nat.le_refl _) ((E1.v0 (by omega)).at_ hb (by omega) 6) (by omega) fun g hg l2 L2 e2 => .need fun g1 => ?_
    have E2 := E1.on (L2.mono (by omega))
    have o := b32 (q + 17); have o' : offAt b q (g + 1) < 2 ^ 32 := b32 _
    have g1 : ¬ _ < _ := g1
    have vg : Val m 7 l2 (&6) g := .loc e2 (by omega)
    rw [(cell E2 (by omega) (((E2.v4 (by omega)).add (vg.add .lit (by omega)) (by omega)).cell hb) (show offAt b q (g + 1) < 2 ^ 33 by omega)).now, (vg.add .lit (by omega) : Val m 7 l2 (&6 ⊞ #1) _).now] at g1
    exact Nat.not_lt.mp g1

end

structure FlatSays (Φ : Table) (T : Nat → Option Tree) (b : Nat → Nat) (M : Mem) (r : Name) (q X q' V : Nat) (κ : Nat → Option (Nat × Nat)) : Prop where
  nums : b (q' + 1) = b (q + 1) ∧ b (q' + 2) = b (q + 2) ∧ b (q' + 5) = b (q + 5) ∧ b (q' + 3) = b (q + 9) ∧ b (q' + 6) = 0
  own : ∀ s < b (q + 3), b (V + s) = b (b (q + 14) + b (q + 1) + s) ∧ OwnLink T b M r (b (X + 16)) q (b (q + 4) + 16 * s) (b (q' + 4) + 16 * s) (typesPut T b V (b (q + 9)))
  conts : ∀ g < b (q + 6), ∀ c qs ls, LevNames M b T (b (q + 7) + 16 * g) c qs ls →
    ContsLink T b M r q X q' V g qs ls (typesPut T b V (b (q + 9))) (typesPut T b (b (q + 14) + b (q + 1)) (b (q + 3)))
  apart : ∀ g < b (q + 6), ∀ h < b (q + 6), g < h → tmAt T (b (V + offAt b q (g + 1))) ≠ tmAt T (b (V + offAt b q (h + 1)))
  self : SelfSays T M b q X
  named : ∀ g < b (q + 6), ∃ a ∈ paramsOf T b (b (q + 7) + 16 * g), ∃ i < b (q + 3), a.reads i
  scan : EntBefore Φ.typeRecord κ T b (b (X + 4)) (b (X + 5))
  roots : RootsOk T b q X q'
  known : KnownOk b q X

theorem flatP_ok (N : Naming) [CmpHost N B] [LH : LevHost nm B] [H : FileHost B M fl] [CH : ContHost B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {q w : Nat}
    {κ : Nat → Option (Nat × Nat)} (h0 : l 0 = q) (q32 : q < 2 ^ 32) (R : RowsWf b M q)
    (hw' : ∀ g < b (q + 6), ∀ s < b (b (q + 7) + 16 * g + 3), gcAt M (typeRow b (b (b (q + 7) + 16 * g + 4)) s) 0 ≤ lastName M) (hn : gcAt m (b (b (q + 10) + 2)) 0 = w)
    (C : ∀ g < b (q + 6), ∃ c qs ls, LevNames M b G.term (b (q + 7) + 16 * g) c qs ls)
    (codes : ∀ p < b (b (b (q + 20)) + 3), b (b (b (b (q + 20)) + 8) + (b (b (b (q + 20)) + 1) + p)) = 2 ^ 16 + p) (k1 : ∀ i, b (q + 9) ≤ i → κ i = none)
    (k2 : ∀ i < b (q + 9), ∀ g ≤ b (q + 6), offAt b q g ≤ b (q + 9) - 1 - i → b (q + 9) - 1 - i < offAt b q (g + 1) → ∃ s, κ i = some (g, s))
    (k3 : ∀ i g s, κ i = some (g + 1, s) → i < b (q + 9) ∧ offAt b q 1 ≤ b (q + 9) - 1 - i) :
    Shows P m 1 flatP l (FlatSays Φ G.term b M (nm w) q (b (q + 20)) (b (b (q + 20))) (b (b (q + 20) + 1)) κ) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have v0 : Val m 1 l (&0) q := .loc h0 (by omega)
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
  obtain ⟨X, hX⟩ : ∃ X, X = b (q + 20) := ⟨_, rfl⟩
  rw [← hX] at codes ⊢
  have X32 : X < 2 ^ 32 := hX ▸ b32 _
  have e1 : l1 1 = X := e1.trans ((v0.more hb (by omega) 20 (by decide)).now.trans hX.symm)
  obtain ⟨q', hq⟩ : ∃ q', q' = b X := ⟨_, rfl⟩
  rw [← hq] at codes ⊢
  have q32' : q' < 2 ^ 32 := hq ▸ b32 _
  have e2 : l2 2 = q' := e2.trans (((Val.loc e1 (by omega) : Val m 2 l1 _ _).cell hb).now.trans hq.symm)
  obtain ⟨V, hV⟩ : ∃ V, V = b (X + 1) := ⟨_, rfl⟩
  rw [← hV]
  have V32 : V < 2 ^ 32 := hV ▸ b32 _
  have e3 : l3 3 = V := e3.trans (((Val.loc ((L2 1 (by omega)).trans e1) (by omega) : Val m 3 l2 _ _).at_ hb (by omega) 1).now.trans hV.symm)
  have z0 : l4 0 = q := (L4 0 (by omega)).trans ((L3 0 (by omega)).trans ((L2 0 (by omega)).trans ((L1 0 (by omega)).trans h0)))
  have e4 : l4 4 = b (q + 17) := e4.trans ((Val.loc ((L4 0 (by omega)).symm.trans z0) (by omega) : Val m 4 l3 _ _).more hb (by omega) 17 (by decide)).now
  have E : Here l4 b q X q' V (b (q + 17)) := ⟨z0, (L4 1 (by omega)).trans ((L3 1 (by omega)).trans ((L2 1 (by omega)).trans e1)), (L4 2 (by omega)).trans ((L3 2 (by omega)).trans e2),
    (L4 3 (by omega)).trans e3, e4⟩
  have a0 : ∀ i (_ : i < 32), Val m 5 l4 (at' (&0) i) (b (q + i)) := fun i hi => (E.v0 (Nat.le_refl _)).more hb (by omega) i hi
  have a2 : ∀ i (_ : i < 32), Val m 5 l4 (at' (&2) i) (b (q' + i)) := fun i hi => (E.v2 (Nat.le_refl _)).more hb (by omega) i hi
  have a1 : ∀ i (_ : i < 32), Val m 5 l4 (at' (&1) i) (b (X + i)) := fun i hi => (E.v1 (Nat.le_refl _)).more hb (by omega) i hi
  have w1 := b32 (q + 14); have w2 := b32 (q + 1); have w3 := b32 (q' + 1); have w4 := b32 (q' + 3)
  refine .need' fun ⟨g1, g2, g3, g4, g5, g6, g7⟩ => ?_
  have g1 : _ = _ := g1
  have g2 : _ = _ := g2
  have g3 : _ = _ := g3
  have g4 : _ = _ := g4
  have g5 : _ = _ := g5
  have g6 : _ < 2 ^ 32 := g6
  have g7 : _ < 2 ^ 32 := g7
  rw [(a2 1 (by decide)).now, (a0 1 (by decide)).now] at g1
  rw [(a2 2 (by decide)).now, (a0 2 (by decide)).now] at g2
  rw [(a2 5 (by decide)).now, (a0 5 (by decide)).now] at g3
  rw [(a2 3 (by decide)).now, (a0 9 (by decide)).now] at g4
  rw [(a2 6 (by decide)).now] at g5
  rw [((a0 14 (by decide)).add (a0 1 (by decide)) (by omega)).now] at g6
  rw [((a2 1 (by decide)).add (a2 3 (by decide)) (by omega)).now] at g7
  refine Shows.lower (k := 5) ?_ (by omega)
  refine .seq (puts_raw N hI hb (a1 2 (by decide)) (E.v3 (Nat.le_refl _)) .lit (a0 9 (by decide)) (b32 _) (by omega) (b32 _)) fun l5 L5 ⟨fw, Fw, hw⟩ => ?_
  rw [Nat.add_zero] at hw
  refine .seq (puts_raw N hI hb ((a0 13 (by decide)).on L5 (Nat.le_refl _)) ((a0 14 (by decide)).on L5 (Nat.le_refl _)) ((a0 1 (by decide)).on L5 (Nat.le_refl _))
    ((a0 3 (by decide)).on L5 (Nat.le_refl _)) (b32 _) g6 (b32 _)) fun l6 L6 ⟨fz, Fz, hz⟩ => ?_
  have L6 := L5.trans L6
  refine .seq (F := b (q + 6) ≠ 0 → LevelTabs nm m b X) ((Shows.when fun _ => levelTabsP_ok hb ((E.on L6).v1 (Nat.le_refl _)) (by omega)).weaken fun h h' => h fun g => h' ?_) fun t1 M1 S => ?_
  · have g : _ = _ := g
    rwa [((a0 6 (by decide)).on L6 (Nat.le_refl _)).now] at g
  have M1 := L6.trans M1
  refine .seq (unmarkP_ok (nm := nm) N hI hb ((E.on M1).v0 (Nat.le_refl _)) ((E.on M1).v1 (Nat.le_refl _)) q32 (by omega) hn S) fun t2 M2 MT => ?_
  have L6 := M1.trans M2
  refine .seq (ownsLinkP_ok N hI hb (E.on L6) q32 X32 q32' V32 R Fw MT g6) fun l7 L7 h7 => ?_
  have L7 := L6.trans L7
  refine .seq (contsLinkP_ok (nm := nm) N hI hb (E.on L7) q32 X32 q32' V32 R Fw Fz MT S C) fun l8 L8 h8 => ?_
  have L8 := L7.trans L8
  refine .seq (apartsP_ok (nm := nm) N hI hb (E.on L8) q32 X32 V32 S) fun l9 L9 h9 => ?_
  have L9 := L8.trans L9
  refine .seq (selfP_ok (nm := nm) N hI hb (E.on L9).h0 (E.on L9).h1 q32 X32 S hw') fun t3 M3 hs => ?_
  have L9 := L9.trans M3
  refine .seq (namedP_ok N hI hb (E.on L9) q32 X32) fun l10 L10 h10 => ?_
  have L10 := L9.trans L10
  have up : ∀ {l' : Loc} {x : Nat} {e v}, Val m 5 l4 e v → Below 5 l10 l' → 5 ≤ x → Val m x l' e v := fun h L hx => (h.on (L10.trans L) (Nat.le_refl _)).up hx
  refine .seq (F := EntBefore Φ.typeRecord κ G.term b (b (X + 4)) (b (X + 5))) ?_ fun l11 L11 h11 => ?_
  rotate_left
  · have E1 := E.on (L10.trans L11)
    refine Shows.weaken (F := RootsOk G.term b q X q' ∧ KnownOk b q X) (.both (.lower (rootsP_ok hb E1 q32 X32 q32') (by omega)) fun t2 U2 _ => .lower (knownP_ok hb (E1.on U2) q32 X32) (by omega))
      fun h => ⟨⟨g1, g2, g3, g4, g5⟩, fun s hs => ⟨(h7 s hs).1, hw ▸ (h7 s hs).2⟩, ?_, h9, hs, h10, h11, h.1, h.2⟩
    rw [← hw, ← hz]
    exact h8
  refine .let_ (Nat.le_refl _) fun s1 S1 f1 => .let_ (Nat.le_refl _) fun s2 S2 f2 => .let_ (Nat.le_refl _) fun s3 S3 f3 => .let_ (Nat.le_refl _) fun s4 S4 f4 =>
    .let_ (Nat.le_refl _) fun s5 S5 f5 => .let_ (Nat.le_refl _) fun s6 S6 f6 => ?_
  have T2 := S1.trans (S2.mono (by omega)); have T3 := T2.trans (S3.mono (by omega)); have T4 := T3.trans (S4.mono (by omega)); have T5 := T4.trans (S5.mono (by omega))
  have T6 := T5.trans (S6.mono (by omega))
  have f1 := f1.trans (up (a1 4 (by decide)) (.refl _ _) (Nat.le_refl _)).now
  have f2 := f2.trans (up (a2 8 (by decide)) S1 (Nat.le_refl _)).now
  have f3 := f3.trans (up ((a2 1 (by decide)).add (a2 3 (by decide)) (by omega)) T2 (Nat.le_refl _)).now
  have f4 := f4.trans (up (a2 3 (by decide)) T3 (Nat.le_refl _)).now
  have f5 := f5.trans (up (E.v4 (Nat.le_refl _)) T4 (Nat.le_refl _)).now
  have f6 := f6.trans (up (a0 6 (by decide)) T5 (Nat.le_refl _)).now
  have S : ScanEnv m b κ s6 5 (b (X + 4)) (b (q' + 8)) (b (q' + 1)) (b (q' + 3)) (b (q + 17)) (b (q + 6)) := {
    h0 := (S6 5 (by omega)).trans ((S5 5 (by omega)).trans ((S4 5 (by omega)).trans ((S3 5 (by omega)).trans ((S2 5 (by omega)).trans f1))))
    h1 := (S6 6 (by omega)).trans ((S5 6 (by omega)).trans ((S4 6 (by omega)).trans ((S3 6 (by omega)).trans f2)))
    h2 := (S6 7 (by omega)).trans ((S5 7 (by omega)).trans ((S4 7 (by omega)).trans f3))
    h3 := (S6 8 (by omega)).trans ((S5 8 (by omega)).trans f4)
    h4 := (S6 9 (by omega)).trans f5
    h5 := f6
    small := g7, r32 := b32 _, o32 := b32 _, z32 := b32 _, ni32 := b32 _, codes := codes, only := g4 ▸ k1, class_ := g4 ▸ k2, conts := g4 ▸ k3 }
  exact .lower (scanP_ok (find := Φ.typeRecord) N hI hb S (up (a1 5 (by decide)) T6 (by omega)) (b32 _) (fun h => CH.atoms hI.tabs h) (noTypeP_ok hI.tabs)) (by omega)

end Soulgem.R.Blk
