module

public import Soulgem.Checker.Blocks.BlkShow
public import Soulgem.Checker.Blocks.BlkTable

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {M : Mem} {f : File}

section
variable (b : Nat → Nat)

def typeRow (p s : Nat) : Nat := b (p + 16 * s + 11)
def ctorCount (p s : Nat) : Nat := b (p + 16 * s + 3)
def ctorRow (p s c : Nat) : Nat := b (b (p + 16 * s + 4) + 16 * c + 12)

def LinkOk (Φ : Table) (M : Mem) (h n p : Nat) : Prop :=
  gcAt M (typeRow b p 0) 0 = h ∧ ∃ r, Φ.decl (nameOf M h) = some (.block r) ∧ RowsOf M r n (typeRow b p) (ctorCount b p) (ctorRow b p)

end

def fileCols : List Col := [.gc, .gd, .gr, .nm, .nb, .dw]

class FileHost (B : Judge Φ) [Tabs B] (M : outParam Mem) (f : outParam File) : Prop where
  passed : Passed f Φ
  rows : ∃ w, Stores M w f.decls
  cells : ∀ {m G}, Tabs.holds B m G → ∀ c ∈ fileCols, ∀ i, rd m c i = rd M c i
  count : ∀ {m G}, Tabs.holds B m G → constCount m = constCount M
  term : ∀ {m G t}, Tabs.holds B m G → SharedTerm M t → G.term t = some (treeOf M t)
  name : ∀ {m G a}, Tabs.holds B m G → a ≤ lastName M → G.name a = some (nameOf M a)

def gcE (r : Exp) (k : Nat) : Exp := L .gc (.shl 4 r ⊞ #k)

/-- `&(x + 2)` is the number of constructors and `&(x + 3)` their cells. -/
def ctorsP (x : Nat) (t o : Exp) : Stmt :=
  forP (x + 4) (&(x + 2)) (x + 5 ≔ L .bs (&(x + 3) ⊞ .shl 4 (&(x + 4)) ⊞ #12) ;;
    need (&(x + 5) ≺ C 145 ⋏ gcE (&(x + 5)) 1 ≐ #3 ⋏ gcE (&(x + 5)) 3 ≐ gcE t 0 ⋏ gcE (&(x + 5)) 0 ≐ L .dw (o ⊞ #1 ⊞ &(x + 4))))

def linkP (x : Nat) (h n p : Exp) : Stmt :=
  x ≔ gcE (L .bs (p ⊞ #11)) 3 ;;
  need (.not (n ≐ #0) ⋏ .low 1 (gcE (L .bs (p ⊞ #11)) 10) ≐ #0 ⋏ gcE (L .bs (p ⊞ #11)) 0 ≐ h ⋏ L .dw (&x) ≐ n) ;;
  forP (x + 1) n (x + 2 ≔ p ⊞ .shl 4 (&(x + 1)) ;; x + 3 ≔ L .bs (&(x + 2) ⊞ #11) ;; x + 4 ≔ gcE (&(x + 3)) 4 ;;
    x + 5 ≔ L .bs (&(x + 2) ⊞ #3) ;; x + 6 ≔ L .bs (&(x + 2) ⊞ #4) ;;
    need (&(x + 3) ≺ C 145 ⋏ gcE (&(x + 3)) 1 ≐ #2 ⋏ gcE (&(x + 3)) 0 ≐ L .dw (&x ⊞ #1 ⊞ &(x + 1)) ⋏ L .dw (&(x + 4)) ≐ &(x + 5)) ;;
    ctorsP (x + 3) (&(x + 3)) (&(x + 4)))

theorem gcE_eval {m : Mem} {l : Loc} (r : Exp) (k : Nat) : (gcE r k).eval m l = gcAt m (r.eval m l) k := by
  simp only [gcE, Exp.eval, gcAt]; exact GateR.rd_congr _ (by omega)

theorem items_eq {o n : Nat} {g : Nat → Nat} (h : rd M .dw o = n) (h' : ∀ j < n, rd M .dw (o + 1 + j) = g j) : items M o = (List.range n).map g := by
  rw [items, h]; exact List.map_congr_left fun j hj => h' j (List.mem_range.mp hj)

variable {P : Fn → Stmt} {m : Mem} {l : Loc} {k : Nat} {b : Nat → Nat}

theorem ctorsP_ok {x : Nat} {t o : Exp} {tv ov pc nc : Nat} (hx : k ≤ x + 4) (hb : ∀ i, rd m .bs i = b i)
    (ht : ∀ l', Below (x + 4) l l' → t.eval m l' = tv) (ho : ∀ l', Below (x + 4) l l' → o.eval m l' = ov) (h2 : l (x + 2) = nc) (h3 : l (x + 3) = pc)
    (hn : nc < 2 ^ 32) :
    Shows P m k (ctorsP x t o) l (∀ c < nc, let q := b (pc + 16 * c + 12); q < constCount m ∧ gcAt m q 1 = 3 ∧ gcAt m q 3 = gcAt m tv 0 ∧
      rd m .dw (ov + 1 + c) = gcAt m q 0) := by
  refine Shows.all (by omega) (fun l' h => (h _ (by omega)).trans h2) (by omega) fun c hc l1 L1 e1 => ?_
  refine .let_ (by omega) fun l2 L2 e2 => .need fun h => ?_
  have v3 : l1 (x + 3) = pc := (L1 _ (by omega)).trans h3
  have v4 : l2 (x + 4) = c := (L2 _ (by omega)).trans e1
  have L : Below (x + 4) l l2 := L1.trans (L2.mono (by omega))
  have e2 : l2 (x + 5) = b (pc + 16 * c + 12) := by
    rw [e2, ← hb]; simp only [Exp.eval, v3, e1]; exact GateR.rd_congr _ (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := h
  simp only [Cnd.holds, gcE_eval, ht l2 L] at g1 g2 g3 g4
  simp only [Exp.eval, e2, ho l2 L, v4] at g1 g2 g3 g4
  exact ⟨g1, g2, g3, (GateR.rd_congr _ (by omega)).trans g4.symm⟩

theorem linkP_ok {B : Judge Φ} [B.Lawful] [Tabs B] [H : FileHost B M f] {G : Ghost} (hT : Tabs.holds B m G) (hb : ∀ i, rd m .bs i = b i)
    {x : Nat} {he ne pe : Exp} {h n p : Nat} (hx : k ≤ x) (hh : ∀ l', Below x l l' → he.eval m l' = h) (hn : ∀ l', Below x l l' → ne.eval m l' = n)
    (hp : ∀ l', Below x l l' → pe.eval m l' = p) (hs : n < 2 ^ 32) : Shows P m k (linkP x he ne pe) l (LinkOk b Φ M h n p) := by
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := H.cells hT .dw (by decide)
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have row0 : ∀ l', Below x l l' → (L .bs (pe ⊞ #11)).eval m l' = typeRow b p 0 := fun l' L => by
    rw [typeRow, ← hb]; simp only [Exp.eval, hp l' L]; exact GateR.rd_congr _ (by omega)
  refine Shows.lower (k := x) (.let_ (Nat.le_refl _) fun l1 L1 e1 => ?_) hx
  rw [gcE_eval, row0 l (.refl _ _)] at e1
  refine Shows.weaken (F := (0 < n ∧ flag M (typeRow b p 0) 0 = false ∧ gcAt M (typeRow b p 0) 0 = h ∧ rd M .dw (gcAt M (typeRow b p 0) 3) = n) ∧
    ∀ s < n, (typeRow b p s < constCount m ∧ gcAt m (typeRow b p s) 1 = 2 ∧ rd m .dw (gcAt M (typeRow b p 0) 3 + 1 + s) = gcAt m (typeRow b p s) 0 ∧
      rd m .dw (gcAt m (typeRow b p s) 4) = ctorCount b p s) ∧ ∀ c < ctorCount b p s, let q := ctorRow b p s c
        q < constCount m ∧ gcAt m q 1 = 3 ∧ gcAt m q 3 = gcAt m (typeRow b p s) 0 ∧ rd m .dw (gcAt m (typeRow b p s) 4 + 1 + c) = gcAt m q 0) ?_ ?_
  · refine .both (.need fun hc => ?_) fun l2 L2 _ => ?_
    · obtain ⟨g1, g2, g3, g4⟩ := hc
      have g2 : (gcE (L .bs (pe ⊞ #11)) 10).eval m l1 % 2 ^ 1 = 0 := g2
      have g3 : (gcE (L .bs (pe ⊞ #11)) 0).eval m l1 = he.eval m l1 := g3
      have g4 : rd m .dw (l1 x) = ne.eval m l1 := g4
      have g1 : ¬ ne.eval m l1 = 0 := g1
      rw [gcE_eval, row0 l1 L1, gc] at g2 g3
      rw [hn l1 L1] at g1 g4
      rw [hh l1 L1] at g3
      rw [e1, gc, dw] at g4
      exact ⟨by omega, by simpa [flag, Nat.testBit_zero] using g2, g3, g4⟩
    refine Shows.all (by omega) (fun l' L => hn l' (L1.trans ((L2.trans L).mono (by omega)))) (by omega) fun s hs l3 L3 e3 => ?_
    have L3' : Below x l l3 := L1.trans ((L2.mono (by omega)).trans (L3.mono (by omega)))
    refine .let_ (by omega) fun l4 L4 e4 => .let_ (by omega) fun l5 L5 e5 => .let_ (by omega) fun l6 L6 e6 => .let_ (by omega) fun l7 L7 e7 =>
      .let_ (by omega) fun l8 L8 e8 => ?_
    have a4 : ∀ i, rd m .bs ((l4 (x + 2) + i) % 2 ^ 64) = b (p + 16 * s + i) := fun i => by
      rw [e4, ← hb]; simp only [Exp.eval, hp l3 L3', e3]; exact GateR.rd_congr _ (by omega)
    have v5 : l5 (x + 3) = typeRow b p s := by rw [e5]; exact a4 11
    have v6 : l6 (x + 4) = gcAt m (typeRow b p s) 4 := by rw [e6, gcE_eval]; exact congrArg (gcAt m · 4) v5
    have v7 : l7 (x + 5) = ctorCount b p s := by
      rw [e7]; simp only [Exp.eval, L6 (x + 2) (by omega), L5 (x + 2) (by omega)]; exact a4 3
    have v8 : l8 (x + 6) = b (p + 16 * s + 4) := by
      rw [e8]; simp only [Exp.eval, L7 (x + 2) (by omega), L6 (x + 2) (by omega), L5 (x + 2) (by omega)]; exact a4 4
    have w0 : l8 x = gcAt M (typeRow b p 0) 3 := by
      rw [L8 x (by omega), L7 x (by omega), L6 x (by omega), L5 x (by omega), L4 x (by omega), L3 x (by omega), L2 x (by omega), e1, gc]
    have w1 : l8 (x + 1) = s := by
      rw [L8 _ (by omega), L7 _ (by omega), L6 _ (by omega), L5 _ (by omega), L4 _ (by omega), e3]
    have w3 : l8 (x + 3) = typeRow b p s := by rw [L8 _ (by omega), L7 _ (by omega), L6 _ (by omega), v5]
    have w4 : l8 (x + 4) = gcAt m (typeRow b p s) 4 := by rw [L8 _ (by omega), L7 _ (by omega), v6]
    have w5 : l8 (x + 5) = ctorCount b p s := by rw [L8 _ (by omega), v7]
    refine .both (.need fun hc => ?_) fun l9 L9 _ => ?_
    · obtain ⟨g1, g2, g3, g4⟩ := hc
      simp only [Cnd.holds, gcE_eval] at g1 g2 g3 g4
      simp only [Exp.eval, w0, w1, w3, w4, w5] at g1 g2 g3 g4
      exact ⟨g1, g2, (GateR.rd_congr _ (by omega)).trans g3.symm, g4⟩
    · have := ctorsP_ok (P := P) (m := m) (l := l9) (k := x + 7) (x := x + 3) (t := &(x + 3)) (o := &(x + 4)) (tv := typeRow b p s)
        (ov := gcAt m (typeRow b p s) 4) (pc := b (p + 16 * s + 4)) (nc := ctorCount b p s) (by omega) hb
        (fun l' L => (L _ (by omega)).trans ((L9 _ (by omega)).trans w3)) (fun l' L => (L _ (by omega)).trans ((L9 _ (by omega)).trans w4))
        ((L9 _ (by omega)).trans w5) ((L9 _ (by omega)).trans v8) (b32 _)
      exact this
  · rintro ⟨⟨c1, c2, c3, c4⟩, c5⟩
    simp only [gc, dw, H.count hT] at c5
    obtain ⟨w, hw⟩ := H.rows
    obtain ⟨r, h1, -, h2⟩ := block_of_rows (R := typeRow b p) (k := ctorCount b p) (Q := ctorRow b p) hw H.passed.toIsTable
      { pos := c1, safe := c2
        all := items_eq c4 fun s hs => (c5 s hs).1.2.2.1
        type := fun s hs => ⟨(c5 s hs).1.1, (c5 s hs).1.2.1⟩
        ctors := fun s hs => items_eq (c5 s hs).1.2.2.2 fun c hc => ((c5 s hs).2 c hc).2.2.2
        ctor := fun s hs c hc => ⟨((c5 s hs).2 c hc).1, ((c5 s hs).2 c hc).2.1, ((c5 s hs).2 c hc).2.2.1⟩ }
    exact ⟨c3, r, by rw [← c3]; exact h1, h2⟩

end Soulgem.R.Blk
