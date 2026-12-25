module

public import Soulgem.Checker.Blocks.RecFront
public import Soulgem.Checker.Blocks.BlkSee

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l : Loc} {k : Nat} {s : Stmt} {F : Prop}

/-- Uses the locals `x` to `x + 6`; `s` runs with the body in `x + 4`. -/
def majorP (x : Nat) (g t e n c e' : Exp) (s : Stmt) : Stmt :=
  tele2P x 2 g t e n ;; need (.shr 62 (L .nd &(x + 1)) ≐ #2) ;; x + 3 ≔ fnE (L .nd &(x + 1)) ;; x + 4 ≔ argE (L .nd &(x + 1)) ;;
  varArgsP (x + 5) &(x + 3) #0 n ;; nextRow c &(x + 6) e' #0 ;; s

def MajorIs (Φ : Table) (m : Mem) (G : Ghost) (ev n ev' : Nat) (Tg T C y : Tree) : Prop :=
  ∃ ds ds' r h, ds.length = n ∧ ds'.length = n ∧ Tg = chain .pi ds r ∧ T = chain .pi ds' (.pi (h.apps (downTo 0 n)) y) ∧ Rows2 Φ m G ev ds ds' ∧
    RowIs Φ m G ev' 0 C h

theorem Shows.major (N : Naming) [CmpHost N B] (hI : Inv m G B) {x n ev ev' cv : Nat} {eg et ee en ec ee' : Exp} {Tg T C : Tree} (hk : k ≤ x) (hx : x + 7 ≤ 99)
    (hT : G.term (et.eval m l) = some T) (hg : ∀ l', Below (x + 1) l l' → G.term (eg.eval m l') = some Tg) (he : Val m x l ee ev) (e32 : ev < 2 ^ 32)
    (hn : Val m x l en n) (n32 : n < 2 ^ 32) (hc : Val m x l ec cv) (hC : G.term cv = some C) (he' : Val m x l ee' ev') (e32' : ev' < 2 ^ 32)
    (h : ∀ l' y, Below x l l' → G.term (l' (x + 4)) = some y → MajorIs Φ m G ev n ev' Tg T C y → Shows P m (x + 7) s l' F) :
    Shows P m k (majorP x eg et ee en ec ee' s) l F := by
  refine .tele2 N hI hk (by omega) (.inr rfl) hT hg he e32 hn (by omega) fun l1 ds ds' g t L1 h1 h2 n1 n2 e1 e2 R => ?_
  refine .seq (F := rd m .nd (l1 (x + 1)) / 2 ^ 62 = 2) (.need fun h => h) fun l2 L2 g2 => ?_
  have q1 : l2 (x + 1) = l1 (x + 1) := L2 _ (by omega)
  obtain ⟨A, y, rfl, a1, a2⟩ := binder_of N hI h2 (.inr rfl) g2
  refine .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
  have e3 : l3 (x + 3) = fnOf (rd m .nd (l1 (x + 1))) := by rw [e3]; simp only [fnE, Exp.eval, q1]; rfl
  have e4 : l4 (x + 4) = argOf (rd m .nd (l1 (x + 1))) := by rw [e4]; simp only [argE, Exp.eval, L3 (x + 1) (by omega), q1]; rfl
  have e5 : l4 (x + 3) = l3 (x + 3) := L4 _ (by omega)
  have L14 : Below x l l4 := L1.trans ((L2.mono (by omega)).trans ((L3.mono (by omega)).trans (L4.mono (by omega))))
  refine Shows.lower (k := x + 5) (.varArgs hI (Nat.le_refl _) (T := A) (b := 0) (n := n) (by simp only [Exp.eval, e5, e3]; exact a1) (fun _ _ => rfl)
    (fun l' L => hn l' (L14.trans (L.mono (by omega)))) (by omega) fun l5 hd L5 h5 e6 => ?_) (by omega)
  have L15 : Below x l l5 := L14.trans (L5.mono (by omega))
  refine .seq (Shows.nextRow (gv := cv) (tv := l5 (x + 6)) (dv := 0) N hI (by omega) (hc l5 L15) rfl (he' l5 L15) rfl
    (Nat.lt_trans (hI.terms _ _ hC).id (by decide)) (Nat.lt_trans (hI.terms _ _ h5).id (by decide)) e32') fun l6 L6 ⟨gg, tt, f, r1, r2, r3, r4⟩ => ?_
  rw [hC] at r1; rw [h5] at r2; cases r1; cases r2
  have L16 : Below x l l6 := L15.trans (L6.mono (by omega))
  refine (h l6 y L16 ?_ ⟨ds, ds', g, hd, n1, n2, e1, ?_, R, f, r3, r4⟩).lower (by omega)
  · rw [L6 _ (by omega), L5 _ (by omega), e4]; exact a2
  · rw [e2, e6]; rfl

section
variable {S : DSkel} {r : RawBlock} {ls : List RawLevel} {u : RawLevel} {c : Nat × Nat} {ps qs : List Name} {vs : List RawLevel}
  {W : Nat → Tree} {x n ev ev' cv N₀ : Nat} {eg et ee en ec ee' : Exp} {Tg T C : Tree}

structure ClassKnown (Φ : Table) (m : Mem) (G : Ghost) (S : DSkel) (r : RawBlock) (ls : List RawLevel) (ps : List Name) (c : Nat × Nat) (D ev ev' : Nat) (Tg C : Tree) :
    Prop where
  type : ∃ qs vs N W, Gives Φ m G ps ev qs vs N W ∧ FitIn qs N Tg ∧ S.typeIn Φ r ls D c (S.typeAt Φ r c) = (Tg.instL qs vs).put W 0
  const : ∀ h, RowIs Φ m G ev' 0 C h → Written (Ann Φ) ps ((S.classAt Φ r ls S.np c ([])).lift (D + (S.typeAt Φ r c).nindices - S.np) 0) h

def motiveP (x : Nat) (g t e n c e' U : Exp) : Stmt := majorP x g t e n c e' (need (&(x + 4) ≐ U))

theorem Shows.motive (N : Naming) [CmpHost N B] {j : Nat} {eU : Exp} {U : Nat} (hS : S.InstsOK Φ r) (hI : Inv m G B) (hx : x + 7 ≤ 99) (K : ClassKnown Φ m G S r ls ps c (S.np + j) ev ev' Tg C)
    (hT : G.term (et.eval m l) = some T) (hg : ∀ l', Below (x + 1) l l' → G.term (eg.eval m l') = some Tg) (he : Val m x l ee ev) (e32 : ev < 2 ^ 32)
    (hn : Val m x l en n) (n32 : n < 2 ^ 32) (hc : Val m x l ec cv) (hC : G.term cv = some C) (he' : Val m x l ee' ev') (e32' : ev' < 2 ^ 32)
    (hi : (S.typeAt Φ r c).nindices = n) (hU : Val m x l eU U) (hu : G.term U = some (.sort u)) (hl : (Tree.sort u).levelsIn ps) :
    Shows P m x (motiveP x eg et ee en ec ee' eU) l (Written (Ann Φ) ps (S.motiveAt Φ r ls u j c) T) := by
  refine .major N hI (Nat.le_refl _) hx hT hg he e32 hn n32 hc hC he' e32' fun l' y L h4 M => .need fun h => ?_
  have h : l' (x + 4) = eU.eval m l' := h
  rw [h, hU l' L, hu] at h4; cases h4
  obtain ⟨ds, ds', rr, h, n1, n2, rfl, rfl, R, H⟩ := M
  obtain ⟨qs, vs, N, W, hG, hF, hX⟩ := K.type
  have := motive_meets hS hl hG hF hX R (n1.trans n2.symm) (n1.trans hi.symm) (by have := K.const h H; rwa [hi, ← n1] at this)
  rwa [n1] at this

def typeEndP (x : Nat) (g t e n c e' M : Exp) : Stmt :=
  majorP x g t e n c e' (need (L .nd &(x + 4) ≺ #(2 ^ 62) ⋏ .shr 58 (L .nd (argE (L .nd &(x + 4)))) ≐ #48 ⋏ idxE (L .nd (argE (L .nd &(x + 4)))) ≐ #0) ;;
  varArgsP (x + 7) (fnE (L .nd &(x + 4))) #1 n ;; need (.shr 58 (L .nd &(x + 8)) ≐ #48 ⋏ idxE (L .nd &(x + 8)) ≐ M))

theorem Shows.end_ (N : Naming) [CmpHost N B] {TB : List Tree} {eM : Exp} (hS : S.InstsOK Φ r) (hI : Inv m G B) (hx : x + 7 ≤ 99) (K : ClassKnown Φ m G S r ls ps c (S.nbefore Φ r) ev ev' Tg C)
    (hT : G.term (et.eval m l) = some T) (hg : ∀ l', Below (x + 1) l l' → G.term (eg.eval m l') = some Tg) (he : Val m x l ee ev) (e32 : ev < 2 ^ 32)
    (hn : Val m x l en n) (n32 : n < 2 ^ 32) (hc : Val m x l ec cv) (hC : G.term cv = some C) (he' : Val m x l ee' ev') (e32' : ev' < 2 ^ 32)
    (hi : (S.typeAt Φ r c).nindices = n) (hM : Val m x l eM (S.nbefore Φ r + n - (S.np + (S.classes Φ r).idxOf c)))
    (hB : ∀ {g t}, Written (Ann Φ) ps g t → Written (Ann Φ) ps (S.before Φ r ls u .pi g) (chain .pi TB t)) :
    Shows P m x (typeEndP x eg et ee en ec ee' eM) l (Written (Ann Φ) ps (S.recType Φ r ls u c) (chain .pi TB T)) := by
  refine .major N hI (Nat.le_refl _) hx hT hg he e32 hn n32 hc hC he' e32' fun l1 y L1 h4 M => .seq (.need fun h => h) fun l2 L2 ⟨g1, g2, g3⟩ => ?_
  have q4 : l2 (x + 4) = l1 (x + 4) := L2 _ (by omega)
  obtain ⟨f, a, rfl, a1, a2⟩ := app_of hI h4 g1
  obtain rfl := var_of hI a2 g2
  rw [show idxOf (rd m .nd (argOf (rd m .nd (l1 (x + 4))))) = 0 from g3] at M a2
  refine .varArgs hI (Nat.le_refl _) (T := f) (b := 1) (n := n) (by simp only [fnE, Exp.eval, q4]; exact a1) (fun _ _ => rfl)
    (fun l' L => hn l' (L1.trans ((L2.mono (by omega)).trans (L.mono (by omega))))) (by omega) fun l3 h' L3 h5 e6 => .need fun ⟨g4, g5⟩ => ?_
  obtain rfl := var_of hI h5 g4
  have g5 : idxOf (rd m .nd (l3 (x + 8))) = eM.eval m l3 := g5
  rw [hM l3 (L1.trans ((L2.mono (by omega)).trans (L3.mono (by omega))))] at g5
  obtain ⟨ds, ds', rr, h, n1, n2, rfl, rfl, R, H⟩ := M
  obtain ⟨qs, vs, N, W, hG, hF, hX⟩ := K.type
  have := end_meets hS (by simp only [DSkel.nbefore]; omega) hG hF hX R (n1.trans n2.symm) (n1.trans hi.symm) (by have := K.const h H; rwa [hi, ← n1] at this) hB
  rw [n1] at this
  rw [e6, g5]
  simpa only [DSkel.motiveVar, Nat.add_sub_cancel] using this

end

end Soulgem.R.Blk
