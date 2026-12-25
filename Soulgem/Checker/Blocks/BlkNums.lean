module

public import Soulgem.Checker.Blocks.BlkSee
public import Soulgem.Checker.Blocks.BlkBlock

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l : Loc} {k x : Nat} {b : Nat → Nat} {e e' : Exp} {F : Prop} {s : Stmt}

def NumsOk (b : Nat → Nat) (M : Mem) (e : Nat) : Prop := ∀ s < b (e + 3),
  gcAt M (typeRow b (b (e + 4)) s) 9 = b (b (e + 4) + 16 * s + 1) ∧ ∀ c < ctorCount b (b (e + 4)) s, let y := b (b (e + 4) + 16 * s + 4) + 16 * c
    gcAt M (ctorRow b (b (e + 4)) s c) 12 = b y ∧ ∀ i < b y, b (b (b (y + 2) + i) + 4) = 0 → b (b (b (y + 2) + i)) = 0

def numsP (x : Nat) (e : Exp) : Stmt :=
  forP x (at' e 3) (x + 1 ≔ nth (at' e 4) (&x) ;; need (gcE (at' (&(x + 1)) 11) 9 ≐ at' (&(x + 1)) 1) ;;
    forP (x + 2) (at' (&(x + 1)) 3) (x + 3 ≔ nth (at' (&(x + 1)) 4) (&(x + 2)) ;; need (gcE (at' (&(x + 3)) 12) 12 ≐ L .bs (&(x + 3))) ;;
      forP (x + 4) (L .bs (&(x + 3))) (x + 5 ≔ L .bs (at' (&(x + 3)) 2 ⊞ &(x + 4)) ;; need (.not (at' (&(x + 5)) 4 ≐ #0) ⋎ L .bs (&(x + 5)) ≐ #0))))

theorem numsP_ok (hM : ∀ i, rd m .gc i = rd M .gc i) (hb : ∀ i, rd m .bs i = b i) {j : Nat} (he : Val m x l e j)
    (hj : j < 2 ^ 32) : Shows P m x (numsP x e) l (NumsOk b M j) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => hM _
  have n3 := b32 (j + 3)
  have ej := fun {y l'} (L : Below x l l') (hy : x ≤ y) i hi => ((he.on L (Nat.le_refl _)).up hy).at_ hb (by omega) i hi
  refine .all (Nat.le_refl _) (he.at_ hb (by omega) 3) (by omega) fun s hs l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => ?_
  have p32 := b32 (b (j + 4) + 16 * s + 4)
  have e2 : l2 (x + 1) = b (j + 4) + 16 * s := e2.trans ((ej L1 (by omega) 4 (by decide)).nth (.loc e1 (Nat.lt_succ_self _)) (b32 _) (by omega)).now
  have q4 := b32 (j + 4)
  have v2 : Val m (x + 2) l2 (&(x + 1)) (b (j + 4) + 16 * s) := .loc e2 (by omega)
  refine .lower (k := x + 2) (.both (.need fun h => ?_) fun l3 L3 _ => ?_) (by omega)
  · have h : (gcE (at' (&(x + 1)) 11) 9).eval m l2 = (at' (&(x + 1)) 1).eval m l2 := h
    rwa [((v2.at_ hb (by omega) 11).gc 9).now, (v2.at_ hb (by omega) 1).now, gc] at h
  have v3 := v2.on L3 (Nat.le_refl _)
  have c32 := b32 (b (j + 4) + 16 * s + 3)
  refine .all (Nat.le_refl _) (v3.at_ hb (by omega) 3) (by unfold ctorCount; omega) fun c hc l4 L4 e4 => .let_ (Nat.le_refl _) fun l5 L5 e5 => ?_
  have v4 := v3.on L4 (Nat.le_refl _)
  have hc : c < b (b (j + 4) + 16 * s + 3) := hc
  obtain ⟨y, hy⟩ : ∃ y, y = b (b (j + 4) + 16 * s + 4) + 16 * c := ⟨_, rfl⟩
  have e5 : l5 (x + 3) = y := e5.trans ((((v4.at_ hb (by omega) 4).up (Nat.le_succ _)).nth (.loc e4 (Nat.lt_succ_self _)) (b32 _) (by omega)).now.trans hy.symm)
  have v5 : Val m (x + 4) l5 (&(x + 3)) y := .loc e5 (by omega)
  have y41 : y < 2 ^ 41 := by omega
  show Shows P m _ _ l5 (gcAt M (b (b (b (j + 4) + 16 * s + 4) + 16 * c + 12)) 12 = _ ∧ _)
  rw [← hy]
  refine .lower (k := x + 4) (.both (.need fun h => ?_) fun l6 L6 _ => ?_) (by omega)
  · have h : (gcE (at' (&(x + 3)) 12) 12).eval m l5 = (L .bs (&(x + 3))).eval m l5 := h
    rwa [((v5.at_ hb y41 12).gc 12).now, (v5.cell hb).now, gc] at h
  have v6 := v5.on L6 (Nat.le_refl _)
  have y32 := b32 y; have t32 := b32 (y + 2)
  refine .all (Nat.le_refl _) (v6.cell hb) (by omega) fun i hi l7 L7 e7 => .let_ (Nat.le_refl _) fun l8 L8 e8 => .need fun h h0 => ?_
  have v7 := v6.on L7 (Nat.le_refl _)
  have e8 : l8 (x + 5) = b (b (y + 2) + i) :=
    e8.trans (((((v7.at_ hb y41 2).up (Nat.le_succ _)).add (.loc e7 (Nat.lt_succ_self _)) (by omega)).cell hb).now)
  have w : Val m (x + 6) l8 (&(x + 5)) (b (b (y + 2) + i)) := .loc e8 (by omega)
  have f32 := b32 (b (y + 2) + i)
  rcases h with h | h
  · exact absurd ((w.at_ hb (by omega) 4).now.trans h0) h
  · exact (w.cell hb).now.symm.trans h

end Soulgem.R.Blk
