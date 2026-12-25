module

public import Soulgem.Checker.Blocks.FlatScan
public import Soulgem.Checker.Blocks.BlkHere
public import Soulgem.Checker.Blocks.BlkSplits
public import Soulgem.Checker.Blocks.RecNum
public import Soulgem.Checker.Blocks.FlatBlock
public import Soulgem.Checker.Blocks.FlatLevP

@[expose] public section

namespace Soulgem

open Metalean

theorem Passed.no_type {f : File} {Φ : Table} (hP : Passed f Φ) {c : Name} (h : ∀ t, .type t ∈ f.safe → t.name ≠ c) : Φ.typeRecord c = none := by
  unfold Table.typeRecord
  split
  · next b hd =>
    refine ite_eq_right fun hc => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact h t ((hP.block (hP.decl_iff.mp hd)).2.1 t ht) rfl
  · rfl

def Tree.partAt : Tree → Nat → Option (Tree × Nat)
  | .app f a, t => some (if t = 0 then f else a, 0)
  | .lam A c, t | .pi A c, t => some (if t = 0 then (A, 0) else (c, 1))
  | .letE A v c, t => some (if t = 0 then (A, 0) else if t = 1 then (v, 0) else (c, 1))
  | .proj _ _ e, _ => some (e, 0)
  | _, _ => none

def Tree.walk : List Nat → Tree → Nat → Option (Tree × Nat)
  | [], u, d => some (u, d)
  | t :: ts, u, d => (u.partAt t).bind fun x => walk ts x.1 (d + x.2)

theorem Tree.walk_snoc {t : Nat} : ∀ {ts : List Nat} {u : Tree} {d : Nat}, walk (ts ++ [t]) u d = (walk ts u d).bind fun x => (x.1.partAt t).map fun y => (y.1, x.2 + y.2)
  | [], u, d => by simp only [List.nil_append, walk, Option.bind_some]; cases u.partAt t <;> rfl
  | s :: ts, u, d => by
    simp only [List.cons_append, walk]
    cases u.partAt s with
    | none => rfl
    | some x => exact walk_snoc

theorem Tree.partAt_reads {u p : Tree} {t d i : Nat} (h : u.partAt t = some (p, d)) (hr : p.reads (i + d)) : u.reads i := by
  cases u <;> simp only [partAt, Option.some.injEq, reduceCtorEq] at h
  case app => split at h <;> cases h; exacts [.inl hr, .inr hr]
  case lam => split at h <;> cases h; exacts [.inl hr, .inr hr]
  case pi => split at h <;> cases h; exacts [.inl hr, .inr hr]
  case letE =>
    split at h
    · cases h; exact .inl hr
    · split at h <;> cases h; exacts [.inr (.inl hr), .inr (.inr hr)]
  case proj => cases h; exact hr

theorem Tree.walk_reads : ∀ {ts : List Nat} {u p : Tree} {d d' i : Nat}, walk ts u d = some (p, d') → p.reads (i + d') → u.reads (i + d)
  | [], _, _, _, _, _, h, hr => by cases h; exact hr
  | _ :: _, _, _, d, _, i, h, hr => by
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact partAt_reads h1 (by have := walk_reads h2 hr; rwa [← Nat.add_assoc] at this)

namespace R.Blk

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l l' : Loc} {x k : Nat} {b : Nat → Nat} {fl : File}

theorem row_name [H : FileHost B M fl] (hT : Tabs.holds B m G) {a j : Nat} {c : Name} (hj : j < constCount M) (ha : gcAt M j 0 = a) (hn : G.name a = some c) :
    c = nameOf M (gcAt M j 0) := by
  obtain ⟨w, hw⟩ := H.rows
  have := H.name hT (GateR.entry_at hw hj).name.2
  rw [ha] at this ⊢
  exact Option.some.inj (hn.symm.trans this)

theorem noTypeP_ok [H : FileHost B M fl] (hT : Tabs.holds B m G) {e : Exp} {a : Nat} (he : Is m l x e a) :
    Shows P m x (noTypeP x e) l (∀ c, G.name a = some c → Φ.typeRecord c = none) := by
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .need fun g c hc => H.passed.no_type fun t ht h => ?_
  obtain ⟨g1, g2, g3⟩ := g
  refine g3 ?_
  have g1 : l1 x < rd m .gl 145 := g1
  have hj : l1 x < constCount M := H.count hT ▸ g1
  have g2 : (gcE (&x) 0).eval m l1 = e.eval m l1 := g2
  rw [gcE_eval, gc, he.get l1 L1] at g2
  show (gcE (&x) 1).eval m l1 = 2
  rw [gcE_eval, gc]
  have hc := row_name hT hj g2 hc
  obtain ⟨w, hw⟩ := H.rows
  have := info_eq hw H.passed.toIsTable hj ht (h.trans hc)
  have := (GateR.entry_at hw hj).kind
  rw [‹GateR.infoAt M w (l1 x) = _›] at this
  exact this.symm

def rawC (p g t e : Exp) : Cnd := p ≺ C 160 ⋏ L .xg p ≐ cell g t ⋏ L .xe p ≐ .shl 32 e ⊞ #3

theorem rawC_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {ep eg et ee : Exp} {g t e : Nat} {f : Frm} (hg : eg.eval m l = g) (ht : et.eval m l = t)
    (he : ee.eval m l = e) (g32 : g < 2 ^ 32) (t32 : t < 2 ^ 32) (e32 : e < 2 ^ 32) (F : FrmAt m G e f) (h : (rawC ep eg et ee).holds m l) :
    ∃ D u, G.term g = some D ∧ G.term t = some u ∧ D.put f.raw 0 = u := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Cnd.holds, Exp.eval, cell, hg, ht, he] at h1 h2 h3
  obtain ⟨-, D, u, f', k1, k2, k3, k4, -⟩ := (CmpHost.rows (N := N) hI.tabs).row _ h1
  generalize ep.eval m l = p at *
  rw [show rd m .xg p / 2 ^ 32 = g by omega] at k1
  rw [show rd m .xg p % 2 ^ 32 = t by omega] at k2
  generalize rd m .xe p = w at *
  rw [show w / 2 ^ 32 = e by omega] at k3
  rw [show w % 4 = 3 by omega, show w / 4 % 2 ^ 15 = 0 by omega, show w / 2 ^ 17 % 2 ^ 15 = 0 by omega] at k4
  rw [← F.inj k3] at k4
  exact ⟨D, u, k1, k2, Frm.Says.raw k4 (by decide)⟩

theorem Shows.put {e : Exp} {t : Stmt} {F : Prop} (hx : k ≤ x) (h : Shows P m k t (set l x (e.eval m l)) F) : Shows P m k (x ≔ e ;; t) l F := by
  refine fun n => wp_seq (wp_set (wp_mono (h n) ?_))
  rintro m' l' ⟨rfl, h1, h2⟩
  exact ⟨rfl, Below.trans (.set hx) h1, h2⟩

/-! A path holds its number of steps in the first cell; a step is the number of a part. -/

def turnP (t w y : Nat) : Stmt :=
  .ite (&w ≺ #(3 * 2 ^ 62)) (.ite (&y ≐ #0) (t ≔ fnE (&w)) (t ≔ argE (&w))) (
  .ite (.shr 58 (&w) ≐ #51) (.ite (&y ≐ #0) (Blk.cellOf .lt .wt (&t) (&w) 0 t) (.ite (&y ≐ #1) (Blk.cellOf .lt .wt (&t) (&w) 1 t) (Blk.cellOf .lt .wt (&t) (&w) 2 t)))
    (need (.shr 58 (&w) ≐ #52) ;; Blk.cellOf .jt .jw (&t) (&w) 2 t))

def boundC (w y : Nat) : Cnd := (.not (&w ≺ #(2 ^ 62)) ⋏ &w ≺ #(3 * 2 ^ 62) ⋏ .not (&y ≐ #0)) ⋎ (.shr 58 (&w) ≐ #51 ⋏ #1 ≺ &y)

def walkP (x : Nat) (a : Exp) : Stmt :=
  x + 1 ≔ #0 ;; upto (x + 2) (L .bs a) (x + 3 ≔ L .nd (&x) ;; x + 4 ≔ L .bs (a ⊞ #1 ⊞ &(x + 2)) ;; when (boundC (x + 3) (x + 4)) (x + 1 ≔ &(x + 1) ⊞ #1) ;;
    turnP x (x + 3) (x + 4))

def stepsAt (b : Nat → Nat) (a : Nat) : List Nat := (List.range (b a)).map fun j => b (a + 1 + j)

omit [Tabs B] in
theorem wp_cellOf {c c' : Col} {i t y n : Nat} {Q : Mem → Loc → Prop} {e e' : Exp} (hi : i < 3) (h1 : e.eval m l = t) (h2 : e'.eval m l = rd m .nd t)
    (h : Q m (set l y (rd m (if t < 2 ^ 30 then c else c') (idxOf (rd m .nd t) * 3 + i)))) : wp P (fun _ => True) n (Blk.cellOf c c' e e' i y) Q m l := by
  have ad : ∀ d, (L d (.mul (idxE e') #3 ⊞ #i)).eval m l = rd m d (idxOf (rd m .nd t) * 3 + i) := fun d => by
    have h' : idxOf (rd m .nd t) < 2 ^ 31 := Nat.mod_lt _ (by decide)
    have h3 : (idxE e').eval m l = idxOf (rd m .nd t) := by simp only [idxE, Exp.eval, h2]; rfl
    simp only [Exp.eval] at h3 ⊢
    rw [h3]; congr 1; omega
  refine wp_ite (fun g => wp_set ?_) fun g => wp_set ?_
  · have g : e.eval m l < 2 ^ 30 := g
    rw [h1] at g; rw [ite_eq_left g] at h; rw [ad]; exact h
  · have g : ¬ e.eval m l < 2 ^ 30 := g
    rw [h1] at g; rw [ite_eq_right g] at h; rw [ad]; exact h

theorem turnP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {t w y n : Nat} {u : Tree} {Q : Mem → Loc → Prop} (hu : G.term (l t) = some u) (hw : l w = rd m .nd (l t))
    (h : ∀ v p, u.partAt (l y) = some (p, if (boundC w y).holds m l then 1 else 0) → G.term v = some p → Q m (set l t v)) : wp P (fun _ => True) n (turnP t w y) Q m l := by
  have node := (hI.terms _ _ hu).node
  have ht : (&t : Exp).eval m l = l t := rfl
  have hw' : (&w : Exp).eval m l = rd m .nd (l t) := hw
  have ef : (fnE (&w)).eval m l = fnOf (rd m .nd (l t)) := by simp only [fnE, Exp.eval, hw]; rfl
  have ea : (argE (&w)).eval m l = argOf (rd m .nd (l t)) := by simp only [argE, Exp.eval, hw]; rfl
  have bd : (boundC w y).holds m l ↔ (¬ rd m .nd (l t) < 2 ^ 62 ∧ rd m .nd (l t) < 3 * 2 ^ 62 ∧ l y ≠ 0) ∨ (rd m .nd (l t) / 2 ^ 58 = 51 ∧ 1 < l y) := by
    simp only [boundC, Cnd.holds, Exp.eval, hw]
  refine wp_ite (fun c1 => ?_) fun c1 => ?_
  · have c1 : rd m .nd (l t) < 3 * 2 ^ 62 := hw ▸ c1
    refine wp_ite (fun c2 => wp_set ?_) fun c2 => wp_set ?_
    · have c2 : l y = 0 := c2
      rw [ef]
      cases node with
      | app _ h2 _ => exact h _ _ (by rw [ite_eq_right (by rw [bd]; omega), c2]; rfl) h2
      | lam _ _ => exact h _ _ (by rw [ite_eq_right (by rw [bd]; omega), c2]; rfl) (CmpHost.dom N hI.tabs (.inl hu))
      | pi _ _ => exact h _ _ (by rw [ite_eq_right (by rw [bd]; omega), c2]; rfl) (CmpHost.dom N hI.tabs (.inr hu))
      | _ => omega
    · have c2 : l y ≠ 0 := c2
      rw [ea]
      cases node with
      | app _ _ h3 => exact h _ _ (by rw [ite_eq_right (by rw [bd]; omega), Tree.partAt, ite_eq_right c2]) h3
      | lam _ h2 => exact h _ _ (by rw [ite_eq_left (by rw [bd]; omega), Tree.partAt, ite_eq_right c2]) h2
      | pi _ h2 => exact h _ _ (by rw [ite_eq_left (by rw [bd]; omega), Tree.partAt, ite_eq_right c2]) h2
      | _ => omega
  have c1 : ¬ rd m .nd (l t) < 3 * 2 ^ 62 := hw ▸ c1
  refine wp_ite (fun c2 => ?_) fun c2 => wp_seq (wp_need fun c3 => ?_)
  · have c2 : rd m .nd (l t) / 2 ^ 58 = 51 := hw ▸ c2
    cases node with
    | letE _ hv hd =>
      refine wp_ite (fun c3 => wp_cellOf (by decide) ht hw' ?_) fun c3 => wp_ite (fun c4 => wp_cellOf (by decide) ht hw' ?_) fun c4 => wp_cellOf (by decide) ht hw' ?_
      · have c3 : l y = 0 := c3
        exact h _ _ (by rw [ite_eq_right (by rw [bd]; omega), c3]; rfl) (CmpHost.letE N hI.tabs hu)
      · have c4 : l y = 1 := c4
        exact h _ _ (by rw [ite_eq_right (by rw [bd]; omega), c4]; rfl) hv
      · have c3 : l y ≠ 0 := c3
        have c4 : l y ≠ 1 := c4
        exact h _ _ (by rw [ite_eq_left (by rw [bd]; omega), Tree.partAt, ite_eq_right c3, ite_eq_right c4]) hd
    | _ => omega
  · have c3 : rd m .nd (l t) / 2 ^ 58 = 52 := hw ▸ c3
    cases node with
    | proj _ _ _ hd => exact wp_cellOf (by decide) ht hw' (h _ _ (by rw [ite_eq_right (by rw [bd]; omega)]; rfl) hd)
    | _ => omega

theorem walkP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {e : Exp} {a : Nat} (he : Is m l x e a) {u : Tree} (hu : G.term (l x) = some u)
    {s : Stmt} {F : Prop} (h : ∀ l' u', Below x l l' → G.term (l' x) = some u' → Tree.walk (stepsAt b a) u 0 = some (u', l' (x + 1)) → Shows P m x s l' F) :
    Shows P m x (walkP x e ;; s) l F := by
  have b32 : b a < 2 ^ 32 := hb a ▸ rd_lt m .bs a
  intro n
  refine wp_seq (wp_seq (wp_set ?_))
  generalize h0 : set l (x + 1) (Exp.eval m l #0) = l0
  have z1 : l0 (x + 1) = 0 := by subst h0; simp [set, Exp.eval]
  have L0 : Below x l l0 := by subst h0; exact .set (by omega)
  have z0 : l0 x = l x := by subst h0; simp [set]
  refine wp_upto (i := x + 2) (k := b a) (fun j l' => Below x l l' ∧ l' (x + 1) ≤ j ∧ ∃ u', G.term (l' x) = some u' ∧
      Tree.walk ((List.range j).map fun j => b (a + 1 + j)) u 0 = some (u', l' (x + 1)))
    ⟨L0.trans (.set (by omega)), by simp [set, z1], u, by simpa [set, z0] using hu, by simp [set, z1, Tree.walk]⟩ (by omega)
    (fun j l' h _ => by simp only [Exp.eval, he.get l' h.1, hb]) (fun k' _ j jk l1 ⟨L1, le, u', h1, h3⟩ hj => ?_) fun l1 ⟨L1, _, u', h1, h3⟩ _ => ?_
  · refine wp_seq (wp_set (wp_seq (wp_set ?_)))
    generalize hl : set (set l1 (x + 3) _) (x + 4) _ = l2
    have f0 : l2 x = l1 x := by subst hl; simp [set]
    have f1 : l2 (x + 1) = l1 (x + 1) := by subst hl; simp [set]
    have f2 : l2 (x + 2) = j := by subst hl; simp [set, hj]
    have f3 : l2 (x + 3) = rd m .nd (l1 x) := by subst hl; simp [set, Exp.eval]
    have L2 : Below x l l2 := by subst hl; exact fun y hy => by simpa [set, show y ≠ x + 3 ∧ y ≠ x + 4 by omega] using L1 y hy
    have f4 : l2 (x + 4) = b (a + 1 + j) := by
      subst hl
      have hj' : (set l1 (x + 3) ((L .nd (&x) : Exp).eval m l1)) (x + 2) = j := by simp [set, hj]
      have he' := he.get _ (L1.trans (.set (by omega) : Below x l1 (set l1 (x + 3) ((L .nd (&x) : Exp).eval m l1))))
      simp only [set, ite_true]
      show rd m .bs (((e.eval m _ + 1) % 2 ^ 64 + _) % 2 ^ 64) = _
      rw [rd_mod, hb, bmod_add hb]
      exact congrArg b (by rw [← he', ← hj']; rfl)
    clear hl
    have step : ∀ l3, (∀ y, y ≠ x + 1 → l3 y = l2 y) → l3 (x + 1) = l1 (x + 1) + (if (boundC (x + 3) (x + 4)).holds m l2 then 1 else 0) →
        wp P (fun _ => True) k' (turnP x (x + 3) (x + 4)) (fun m' l'' => m' = m ∧ l'' (x + 2) = j ∧ (Below x l (set l'' (x + 2) (j + 1)) ∧ set l'' (x + 2) (j + 1) (x + 1) ≤ j + 1 ∧
          ∃ u', G.term (set l'' (x + 2) (j + 1) x) = some u' ∧ Tree.walk ((List.range (j + 1)).map fun j => b (a + 1 + j)) u 0 = some (u', set l'' (x + 2) (j + 1) (x + 1)))) m l3 := fun l3 K K1 => by
      have hc : (boundC (x + 3) (x + 4)).holds m l3 ↔ (boundC (x + 3) (x + 4)).holds m l2 := by
        simp only [boundC, Cnd.holds, Exp.eval, K (x + 3) (by omega), K (x + 4) (by omega)]
      refine turnP_ok N hI (u := u') (by rw [K x (by omega), f0]; exact h1) (by rw [K _ (by omega), K x (by omega), f0]; exact f3) fun v p k1 k2 => ?_
      refine ⟨rfl, by simp [set, K (x + 2) (by omega), f2], fun y hy => by simpa [set, show y ≠ x ∧ y ≠ x + 2 by omega, K y (by omega)] using L2 y hy, ?_, p, by simpa [set] using k2, ?_⟩
      · simp [set, K1]; split <;> omega
      · rw [List.range_succ, List.map_append, List.map_singleton, Tree.walk_snoc, h3, Option.bind_some]
        rw [K _ (by omega), f4] at k1
        rw [k1]
        simp [set, K1, hc]
    refine wp_seq (wp_when (fun c => wp_set ?_) fun c => ?_)
    · refine step _ (fun y hy => by simp [set, hy]) ?_
      rw [ite_eq_left c]
      simp only [set, ite_true, Exp.eval, f1]; omega
    · exact step _ (fun _ _ => rfl) (by rw [ite_eq_right c, f1]; rfl)
  · refine wp_mono (h l1 u' L1 h1 h3 n) ?_
    rintro m' l' ⟨rfl, k1, k2⟩
    exact ⟨rfl, L1.trans k1, k2⟩

def distC (q nq j j' v v' : Exp) : Cnd :=
  let p := q ⊞ .shl 2 j; let p' := q ⊞ .shl 2 j'
  j ≺ nq ⋏ j' ≺ nq ⋏ L .bs p ≐ v ⋏ L .bs p' ≐ v' ⋏ .not (at_ p 1 ≐ at_ p' 1)

/-- Behind the steps are the places of two levels and that of the level in its list. -/
def apartP (x : Nat) (eu ev a q nq : Exp) : Stmt :=
  let u := &(x + 2); let v := &(x + 3); let w := &(x + 4)
  let o : Exp := .low 27 u; let o' : Exp := .low 27 v
  x ≔ eu ;; need (usedC (&x)) ;; walkP x a ;; x + 1 ≔ ev ;; need (usedC (&(x + 1))) ;; walkP (x + 1) a ;; x + 2 ≔ L .nd (&x) ;; x + 3 ≔ L .nd (&(x + 1)) ;; x + 4 ≔ a ⊞ (#1 ⊞ L .bs a) ;;
    .ite (.shr 58 u ≐ #52 ⋏ .shr 58 v ≐ #52) (Blk.cellOf .jt .jw (&x) u 0 (x + 5) ;; Blk.cellOf .jt .jw (&x) u 1 (x + 6) ;; Blk.cellOf .jt .jw (&(x + 1)) v 0 (x + 7) ;;
      Blk.cellOf .jt .jw (&(x + 1)) v 1 (x + 8) ;; need (.not (&(x + 5) ≐ &(x + 7)) ⋎ .not (&(x + 6) ≐ &(x + 8))))
    (need (.not (.shr 62 u ≐ .shr 62 v) ⋎ (#47 ≺ .shr 58 u ⋏ .not (.shr 58 u ≐ .shr 58 v)) ⋎
      (.shr 58 u ≐ #50 ⋏ .shr 58 v ≐ #50 ⋏ (.not (idxE u ≐ idxE v) ⋎ (at_ w 2 ≺ L .dw o ⋏ distC q nq (L .bs w) (at_ w 1) (L .dw (o ⊞ (at_ w 2 ⊞ #1))) (L .dw (o' ⊞ (at_ w 2 ⊞ #1)))))) ⋎
      (.shr 58 u ≐ #49 ⋏ .shr 58 v ≐ #49 ⋏ distC q nq (L .bs w) (at_ w 1) (idxE u) (idxE v)) ⋎
      (.shr 58 u ≐ #48 ⋏ .shr 58 v ≐ #48 ⋏ .not (idxE u ≐ idxE v)) ⋎
      (.shr 58 u ≐ #53 ⋏ .shr 58 v ≐ #53 ⋏ .low 27 u ≐ #0 ⋏ .low 27 v ≐ #0 ⋏ .not (idxE u ≐ idxE v))))

def findsP (x : Nat) (a n : Exp) : Stmt :=
  walkP x a ;; x + 3 ≔ L .nd (&x) ;; need (.shr 58 (&(x + 3)) ≐ #48 ⋏ .not (idxE (&(x + 3)) ≺ &(x + 1)) ⋏ idxE (&(x + 3)) ≺ &(x + 1) ⊞ n)

def kindOf : Tree → Nat
  | .app .. => 0
  | .lam .. => 1
  | .pi .. => 2
  | .bvar _ => 48
  | .sort _ => 49
  | .const .. => 50
  | .letE .. => 51
  | .proj .. => 52
  | .lit (.nat _) => 53
  | .lit (.str _) => 54
  | .lit (.bytes _) => 55
  | .atom .. => 99

theorem node_kind {t : Nat} {u : Tree} (h : NodeOk m G t u) : kindOf u < 3 ∧ rd m .nd t / 2 ^ 62 = kindOf u ∨ 47 < kindOf u ∧ rd m .nd t / 2 ^ 58 = kindOf u := by
  cases h <;> simp only [kindOf] <;> omega

theorem kinds_same {t t' : Nat} {u : Tree} (n1 : NodeOk m G t u) (n2 : NodeOk m G t' u) :
    rd m .nd t / 2 ^ 62 = rd m .nd t' / 2 ^ 62 ∧ (47 < rd m .nd t / 2 ^ 58 → rd m .nd t / 2 ^ 58 = rd m .nd t' / 2 ^ 58) := by
  have h1 := node_kind n1; have h2 := node_kind n2
  constructor <;> omega

theorem bvar_of_node {t : Nat} {u : Tree} (h : NodeOk m G t u) (h1 : rd m .nd t / 2 ^ 58 = 48) : u = .bvar (idxOf (rd m .nd t)) := by
  cases h <;> first | rfl | omega

theorem node_nat {t : Nat} {u : Tree} (h : NodeOk m G t u) (h1 : rd m .nd t / 2 ^ 58 = 53) (h2 : rd m .nd t % 2 ^ 27 = 0) : u = .lit (.nat (idxOf (rd m .nd t))) := by
  cases h with
  | nat _ => rw [ite_eq_left h2]
  | _ => omega

omit [Tabs B] in
theorem distC_ok {nm : Nat → Name} {z n q nq i i' v v' : Nat} (hb : ∀ i, rd m .bs i = b i) (T : LevTab.Ok b z n) (hn : Function.Injective nm) (I : ∀ j < nq, IdOk nm m b z n q j)
    {eq en ei ei' ev ev' : Exp} (h1 : eq.eval m l = q) (h2 : en.eval m l = nq) (h3 : ei.eval m l = i) (h4 : ei'.eval m l = i') (h5 : ev.eval m l = v) (h6 : ev'.eval m l = v')
    (q32 : q < 2 ^ 32) (n32 : nq < 2 ^ 32) (h : (distC eq en ei ei' ev ev').holds m l) : (Levels.flev m v).raw nm ≠ (Levels.flev m v').raw nm := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  have g1 : _ < _ := g1
  have g2 : _ < _ := g2
  rw [h3, h2] at g1
  rw [h4, h2] at g2
  simp only [Cnd.holds, Blk.at_, Exp.eval, h1, h3, h4, h5, h6, hb] at g3 g4 g5
  have a1 : (q + i * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 = q + 4 * i := by omega
  have a2 : (q + i' * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 = q + 4 * i' := by omega
  rw [a1] at g3 g5
  rw [a2] at g4 g5
  rw [show (q + 4 * i + 1) % 2 ^ 64 = q + 4 * i + 1 by omega, show (q + 4 * i' + 1) % 2 ^ 64 = q + 4 * i' + 1 by omega] at g5
  have k1 := I i g1; have k2 := I i' g2
  rw [← g3, ← g4, k1.2, k2.2]
  exact fun e => g5 (T.inj hn k1.1 k2.1 e)

theorem apartP_ok (N : Naming) [CmpHost N B] {nm : Nat → Name} [LH : LevHost nm B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {z n q nq a t t' : Nat} {ea eu ev eq en : Exp}
    (ha : Is m l x ea a) (hu : Is m l x eu t) (hv : Is m l x ev t') (hq : Is m l x eq q) (hn : Is m l x en nq) (a32 : a < 2 ^ 32) (q32 : q < 2 ^ 32) (n32 : nq < 2 ^ 32)
    (T : LevTab.Ok b z n) (I : ∀ j < nq, IdOk nm m b z n q j) :
    Shows P m x (apartP x eu ev ea eq en) l (∃ u v, G.term t = some u ∧ G.term t' = some v ∧ u ≠ v) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have up : ∀ {l' : Loc} {y : Nat} {e v}, Is m l x e v → Below x l l' → x ≤ y → Is m l' y e v := fun h L hy => ⟨fun l'' L' => h.get l'' (L.trans (L'.mono hy))⟩
  refine .set' (Nat.le_refl _) fun l1 L1 e1 => .need' fun g1 => ?_
  have e1 : l1 x = t := e1.trans (hu.get l (fun _ _ => rfl))
  obtain ⟨u, hu⟩ := usedC_ok N hI (show (&x : Exp).eval m l1 = t from e1) g1
  refine walkP_ok N hI hb (up ha L1 (Nat.le_refl _)) (e1 ▸ hu) fun l2 u' L2 k1 k2 => ?_
  have L2 := L1.trans L2
  refine .put (by omega) ?_
  generalize hl : set l2 (x + 1) _ = l3
  have L3 : Below x l l3 := L2.trans (by subst hl; exact .set (by omega))
  have e3 : l3 (x + 1) = t' := by subst hl; simp only [set, ite_true]; exact hv.get l2 L2
  have e3' : l3 x = l2 x := by subst hl; simp [set]
  clear hl
  refine .need' fun g2 => ?_
  obtain ⟨v, hv⟩ := usedC_ok N hI (show (&(x + 1) : Exp).eval m l3 = t' from e3) g2
  refine .lower (k := x + 1) (walkP_ok N hI hb (up ha L3 (Nat.le_succ _)) (e3 ▸ hv) fun l4 v' L4 k3 k4 => ?_) (Nat.le_succ _)
  have L4' := L3.trans (L4.mono (Nat.le_succ _))
  have e4 : l4 x = l2 x := (L4 x (by omega)).trans e3'
  refine .lower (k := x + 2) (.let_ (Nat.le_refl _) fun l5 L5 e5 => .let_ (Nat.le_refl _) fun l6 L6 e6 => .let_ (Nat.le_refl _) fun l7 L7 e7 => ?_) (by omega)
  have L6' := L5.trans (L6.mono (by omega))
  have L7' := L6'.trans (L7.mono (by omega))
  have h0 : l7 x = l2 x := (L7' x (by omega)).trans e4
  have h1 : l7 (x + 1) = l4 (x + 1) := L7' (x + 1) (by omega)
  have h2 : l7 (x + 2) = rd m .nd (l2 x) := (L7 _ (by omega)).trans ((L6 _ (by omega)).trans (e5.trans (congrArg _ e4)))
  have h3 : l7 (x + 3) = rd m .nd (l4 (x + 1)) := (L7 _ (by omega)).trans (e6.trans (congrArg _ (L5 _ (by omega))))
  have ab := b32 a
  have h4 : l7 (x + 4) = a + (1 + b a) := by
    rw [e7]; show (ea.eval m l6 + (1 + rd m .bs (ea.eval m l6)) % 2 ^ 64) % 2 ^ 64 = _
    rw [ha.get l6 (L4'.trans (L6'.mono (by omega))), hb]; omega
  have n1 := (hI.terms _ _ k1).node; have n2 := (hI.terms _ _ k3).node
  have fin : u' ≠ v' → ∃ u v, G.term t = some u ∧ G.term t' = some v ∧ u ≠ v := fun h => ⟨u, v, hu, hv, fun e => h (by
    subst e; exact congrArg Prod.fst (Option.some.inj (k2.symm.trans k4)))⟩
  have hx : (&x : Exp).eval m l7 = l2 x := h0
  have hx' : (&(x + 1) : Exp).eval m l7 = l4 (x + 1) := h1
  generalize l2 x = p at *
  generalize l4 (x + 1) = p' at *
  refine .lower (k := x + 5) (.ite (fun ⟨c1, c2⟩ => ?_) fun _ => .need fun g => fin ?_) (by omega)
  · have c1 : rd m .nd p / 2 ^ 58 = 52 := h2 ▸ c1
    have c2 : rd m .nd p' / 2 ^ 58 = 52 := h3 ▸ c2
    refine .cellOf (Nat.le_refl _) (by decide) hx h2 fun s1 S1 f1 => .cellOf (Nat.le_refl _) (by decide) ((S1 _ (by omega)).trans hx) ((S1 _ (by omega)).trans h2) fun s2 S2 f2 => ?_
    have T2 := S1.trans (S2.mono (by omega))
    refine .cellOf (Nat.le_refl _) (by decide) ((T2 _ (by omega)).trans hx') ((T2 _ (by omega)).trans h3) fun s3 S3 f3 => ?_
    have T3 := T2.trans (S3.mono (by omega))
    refine .cellOf (Nat.le_refl _) (by decide) ((T3 _ (by omega)).trans hx') ((T3 _ (by omega)).trans h3) fun s4 S4 f4 => .need fun g => fin fun e => ?_
    subst e
    have a1 : s4 (x + 5) = pcell m p 0 := (S4 _ (by omega)).trans ((S3 _ (by omega)).trans ((S2 _ (by omega)).trans f1))
    have a2 : s4 (x + 6) = pcell m p 1 := (S4 _ (by omega)).trans ((S3 _ (by omega)).trans f2)
    have a3 : s4 (x + 7) = pcell m p' 0 := (S4 _ (by omega)).trans f3
    have a4 : s4 (x + 8) = pcell m p' 1 := f4
    simp only [Cnd.holds, Exp.eval, a1, a2, a3, a4] at g
    cases n1 with
    | proj _ hS hi _ => cases n2 with
      | proj _ hS' hi' _ => exact g.elim (fun g => g (LH.inj ((LH.name hI.tabs hS).symm.trans (LH.name hI.tabs hS')))) fun g => g (hi.trans hi'.symm)
      | _ => omega
    | _ => omega
  · intro e
    subst e
    have k := kinds_same n1 n2
    have wt : ∀ i, (at_ (&(x + 4)) i).eval m l7 = b (a + (1 + b a) + i) := fun i => by ev [Blk.at_, h4]; rw [hb]
    have wt0 : (L .bs (&(x + 4))).eval m l7 = b (a + (1 + b a)) := by show rd m .bs (l7 (x + 4)) = _; rw [h4, hb]
    have L7'' := L4'.trans (L7'.mono (by omega))
    have u2 : (&(x + 2) : Exp).eval m l7 = rd m .nd p := h2
    have u3 : (&(x + 3) : Exp).eval m l7 = rd m .nd p' := h3
    have i2 : (idxE (&(x + 2))).eval m l7 = idxOf (rd m .nd p) := by simp only [idxE, Exp.eval, h2]; rfl
    have i3 : (idxE (&(x + 3))).eval m l7 = idxOf (rd m .nd p') := by simp only [idxE, Exp.eval, h3]; rfl
    have sh : ∀ {e : Exp} {v i j : Nat}, e.eval m l7 = v → (Cnd.eq (.shr i e) #j).holds m l7 → v / 2 ^ i = j := fun h h' => h ▸ h'
    rcases g with g | ⟨g1, g2⟩ | ⟨g1, g2, g⟩ | ⟨g1, g2, g⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, g4, g5⟩
    · exact g (by show (&(x + 2) : Exp).eval m l7 / 2 ^ 62 = (&(x + 3) : Exp).eval m l7 / 2 ^ 62; rw [u2, u3]; exact k.1)
    · exact g2 (by show (&(x + 2) : Exp).eval m l7 / 2 ^ 58 = (&(x + 3) : Exp).eval m l7 / 2 ^ 58; rw [u2, u3]; exact k.2 (u2 ▸ g1))
    · have g1 := sh u2 g1; have g2 := sh u3 g2
      cases n1 with
      | const _ a1 c1 => cases n2 with
        | const _ a2 c2 =>
          rcases g with g | ⟨g, g'⟩
          · exact g (i2.trans ((LH.inj ((LH.name hI.tabs a1).symm.trans (LH.name hI.tabs a2))).trans i3.symm))
          · have g : (at_ (&(x + 4)) 2).eval m l7 < rd m .dw (l7 (x + 2) % 2 ^ 27) := g
            rw [wt, h2] at g
            have o1 := rd_lt m .dw (rd m .nd p % 2 ^ 27)
            have e1 := LH.list hI.tabs c1; have e2 := LH.list hI.tabs c2
            have len := congrArg List.length (e1.symm.trans e2)
            simp only [List.length_map, List.length_range] at len
            have dw : ∀ {y : Nat} {v : Nat}, l7 y = v → (L .dw (.low 27 (&y) ⊞ (at_ (&(x + 4)) 2 ⊞ #1))).eval m l7 = rd m .dw (v % 2 ^ 27 + (b (a + (1 + b a) + 2) + 1)) := fun {y v} h => by
              show rd m .dw ((l7 y % 2 ^ 27 + ((at_ (&(x + 4)) 2).eval m l7 + 1) % 2 ^ 64) % 2 ^ 64) = _
              rw [wt, h, Nat.add_mod_mod, rd_mod]
            refine distC_ok hb T LH.inj I (hq.get _ L7'') (hn.get _ L7'') wt0 (wt 1) (dw h2) (dw h3) q32 n32 g' ?_
            have := congrArg (fun us => us[b (a + (1 + b a) + 2)]?) (e1.symm.trans e2)
            simpa [List.getElem?_range g, List.getElem?_range (len ▸ g)] using this
        | _ => omega
      | _ => omega
    · have g1 := sh u2 g1; have g2 := sh u3 g2
      refine distC_ok hb T LH.inj I (hq.get _ L7'') (hn.get _ L7'') wt0 (wt 1) i2 i3 q32 n32 g ?_
      have := (LH.sort hI.tabs k1 g1).symm.trans (LH.sort hI.tabs k3 g2)
      injection this
    · have g1 := sh u2 g1; have g2 := sh u3 g2
      have := (bvar_of_node n1 g1).symm.trans (bvar_of_node n2 g2)
      injection this with this
      exact g3 (i2.trans (this.trans i3.symm))
    · have g1 := sh u2 g1; have g2 := sh u3 g2
      have g3 : (&(x + 2) : Exp).eval m l7 % 2 ^ 27 = 0 := g3
      have g4 : (&(x + 3) : Exp).eval m l7 % 2 ^ 27 = 0 := g4
      rw [u2] at g3; rw [u3] at g4
      have := (node_nat n1 g1 g3).symm.trans (node_nat n2 g2 g4)
      injection this with this
      injection this with this
      exact g5 (i2.trans (this.trans i3.symm))

theorem findsP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {e en : Exp} {a n : Nat} (he : Is m l x e a) (hn : Is m l x en n) (n32 : n < 2 ^ 32)
    {u : Tree} (hu : G.term (l x) = some u) : Shows P m x (findsP x e en) l (∃ i < n, u.reads i) := by
  refine walkP_ok N hI hb he hu fun l1 u' L1 h1 h3 => ?_
  refine .lower (k := x + 3) (.let_ (Nat.le_refl _) fun l2 L2 e2 => .need fun ⟨g1, g2, g3⟩ => ?_) (by omega)
  have e2 : l2 (x + 3) = rd m .nd (l1 x) := e2
  have z1 := L2 (x + 1) (by omega)
  have L := L1.trans (L2.mono (by omega))
  have g1 : rd m .nd (l1 x) / 2 ^ 58 = 48 := e2 ▸ g1
  have hi : (idxE (&(x + 3))).eval m l2 = idxOf (rd m .nd (l1 x)) := by simp only [idxE, Exp.eval, e2]; rfl
  have g2 : ¬ _ < l2 (x + 1) := g2
  have g3 : _ < (l2 (x + 1) + en.eval m l2) % 2 ^ 64 := g3
  rw [hi, z1] at g2 g3
  rw [hn.get l2 L] at g3
  have i32 : idxOf (rd m .nd (l1 x)) < 2 ^ 31 := Nat.mod_lt _ (by decide)
  cases (hI.terms _ _ h1).node with
  | bvar _ =>
    refine ⟨idxOf (rd m .nd (l1 x)) - l1 (x + 1), by omega, Tree.walk_reads (d := 0) h3 ?_⟩
    first | exact Nat.sub_add_cancel (Nat.not_lt.mp g2) | exact (Nat.sub_add_cancel (Nat.not_lt.mp g2)).symm
  | _ => omega

end R.Blk

end Soulgem
