module

public import Soulgem.Theory.Native.CredOk
public import Soulgem.Theory.Native.SideOk

/-! A row that passes: at the numbers `ρ` its sides are the same if its conditions hold there. -/

@[expose] public section

namespace Soulgem.R

open Soulgem.Tree

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {n : Nat} {m m' m'' : Mem} {G G' G'' : Ghost}
  {l : Loc} {Q : Mem → Loc → Prop} {ρ : Nat → Nat} {q I : Nat}

structure RCond where
  op : Name
  a : Tree
  b : Tree
  out : Tree

abbrev fn3 (t : Tree) : Tree := lams 0 [nat, nat, nat] t

structure RCond.Fine (B : Judge Φ) (c : RCond) : Prop where
  a : c.a.Closed ∧ c.a.Upto 3
  b : c.b.Closed ∧ c.b.Upto 3
  typed : ∃ C D T, (C.Closed ∧ C.atoms = ∅) ∧ (D.Closed ∧ D.atoms = ∅) ∧ Shut B {Φ.home c.op} (fn3 c.a) (pis 0 [nat, nat, nat] C) ∧
    Shut B {Φ.home c.op} (fn3 c.b) (pis 0 [nat, nat, nat] D) ∧ Shut B {Φ.home c.op} c.out T
  nums : ∀ k, Shut B {Φ.home c.op} (Tree.num k) nat
  atoms : c.out.atoms = ∅
  closed : (fn3 c.a).Closed ∧ (fn3 c.b).Closed ∧ c.out.Closed

def RCond.At (B : Judge Φ) (ρ : Nat → Nat) (c : RCond) : Prop :=
  let s := at_ (nums [ρ 0, ρ 1, ρ 2])
  Cv B ((call₂ c.op (c.a.sub s) (c.b.sub s)).consts Φ) [] (call₂ c.op (c.a.sub s) (c.b.sub s)) c.out

structure CondAt (m : Mem) (G : Ghost) (p : Nat) (c : RCond) : Prop where
  op : G.term (rd m .st p) = some (.const c.op [])
  a : G.term (rd m .st (p + 1)) = some (fn3 c.a)
  b : G.term (rd m .st (p + 2)) = some (fn3 c.b)
  out : G.term (rd m .st (p + 3)) = some c.out

theorem CondAt.rest {p d : Nat} {c : RCond} (h : CondAt m G p c) (R : Outlives B d m G m' G') (hd : p + 4 ≤ d) : CondAt m' G' p c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor <;> rw [R.st _ (by omega), R.term] <;> assumption

def CondMay (m : Mem) (G : Ghost) (p : Nat) (c : RCond) : Prop := (∀ j < 4, rd m .st (p + j) ≠ absent) → CondAt m G p c

theorem CondMay.rest {p d : Nat} {c : RCond} (h : CondMay m G p c) (R : Outlives B d m G m' G') (hd : p + 4 ≤ d) : CondMay m' G' p c :=
  fun hn => (h fun j hj => by rw [← R.st _ (by omega)]; exact hn j hj).rest R hd

theorem Conds.rest {X : Prop} {p c d : Nat} (h : Conds X m G B p c) (hI : Inv m G B) (K : StackRest B d m G m' G') (hd : p + 4 * c ≤ d) :
    Conds X m' G' B p c := by
  refine ⟨by rw [K.vsp]; exact h.1, fun i hi => ?_⟩
  rw [K.st _ (by omega), K.st _ (by omega), K.st _ (by omega), K.st _ (by omega)]
  exact ⟨(h.2 i hi).1.imp K.grow.is (.imp K.grow.is K.grow.is), fun x => ((h.2 i hi).2 x).fwd hI.vals K.grow⟩

theorem wp_cond {P : Fn → Stmt} (hB : B.Facts) (he : ∀ k < n, EvalSpec B P k .eval) (ha : ∀ k < n, ApplySpec B P k) (hv : ∀ k < n, LevelsSpec B P k)
    (h : Rig B q I m G) (f : ArgCells B ρ q m G) {X : Prop} {p cb i : Nat} {c : RCond} (l1 : l 1 = q) (l4 : l 4 = I) (l8 : l 8 = p) (l12 : l 12 = i)
    (hp : p + 5 ≤ q) (hcb : rd m .st (p + 4) = cb) (hc4 : cb + 4 * i + 4 ≤ q) (hc : CondMay m G (cb + 4 * i) c) (hf : c.Fine B)
    (hX : X → c.At B ρ) (hC : Conds X m G B (q + 8) i)
    (hQ : ∀ m' G' l', Rig B q I m' G' → ArgCells B ρ q m' G' → StackRest B q m G m' G' → Conds X m' G' B (q + 8) (i + 1) →
      LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 16, 18] l l' → Q m' l') :
    wp P (fun _ => True) n condP Q m l := by
  have hq := h.lt
  have hv31 := h.inv.vsp
  have e13 : Exp.eval m l (L .st (&8 ⊞ #4) ⊞ .shl 2 &12) = cb + 4 * i := by
    simp only [Exp.eval, l8, l12, Nat.mod_eq_of_lt (show p + 4 < 2 ^ 64 by omega), hcb]; omega
  refine wp_seq (wp_set ?_)
  rw [e13]
  have K₁ : LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 16, 18] l (set l 13 (cb + 4 * i)) := (LocsEq.refl _ l).set (by decide)
  have e14 : Exp.eval m (set l 13 (cb + 4 * i)) (&1 ⊞ #8 ⊞ .shl 2 &12) = q + 8 + 4 * i := by
    simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false, l1, l12]; omega
  refine wp_seq (wp_set ?_)
  rw [e14]
  obtain ⟨l₂, hl₂⟩ : ∃ x, x = set (set l 13 (cb + 4 * i)) 14 (q + 8 + 4 * i) := ⟨_, rfl⟩
  rw [← hl₂]
  have K₂ : LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 16, 18] l l₂ := hl₂ ▸ K₁.set (by decide)
  have a13 : l₂ 13 = cb + 4 * i := by rw [hl₂]; rfl
  have a14 : l₂ 14 = q + 8 + 4 * i := by rw [hl₂]; rfl
  refine wp_seq (wp_need fun h1 => ?_)
  have h1 : q + 8 + 4 * i + 3 < vsp m := by
    simp only [Cnd.holds, Exp.eval, a14] at h1; rwa [Nat.mod_eq_of_lt (by omega)] at h1
  refine wp_seq (wp_need fun h0 => ?_)
  have hc : CondAt m G (cb + 4 * i) c := hc fun j hj => by
    have ad : ∀ j < 4, (cb + 4 * i + j) % 2 ^ 64 = cb + 4 * i + j := fun j hj => Nat.mod_eq_of_lt (by omega)
    simp only [Cnd.holds, Exp.eval, a13, ad 1 (by decide), ad 2 (by decide), ad 3 (by decide), not_or] at h0
    match j, hj with
    | 0, _ => exact h0.1
    | 1, _ => exact h0.2.1
    | 2, _ => exact h0.2.2.1
    | 3, _ => exact h0.2.2.2
  have e7 : Exp.eval m l₂ (L .nd (L .st &13)) = rd m .nd (rd m .st (cb + 4 * i)) := by simp only [Exp.eval, a13]
  refine wp_seq (wp_set ?_)
  rw [e7]
  have hnode := (h.inv.terms _ _ hc.op).node
  obtain ⟨w, hw⟩ : ∃ w, w = rd m .nd (rd m .st (cb + 4 * i)) := ⟨_, rfl⟩
  rw [← hw]
  refine wp_seq (wp_need fun h2 => ?_)
  have h2 : w / 2 ^ 58 = 50 := by simpa only [Cnd.holds, Exp.eval, set, ite_true] using h2
  obtain ⟨n1, n2⟩ : G.name (idxOf w) = some c.op ∧ G.list (w % 2 ^ 27) = some [] := by
    rw [hw]; cases hnode with
    | const _ a b => exact ⟨a, b⟩
  obtain ⟨l₃, hl₃⟩ : ∃ x, x = set l₂ 7 w := ⟨_, rfl⟩
  rw [← hl₃]
  have K₃ : LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 16, 18] l l₃ := hl₃ ▸ K₂.set (by decide)
  have b7 : l₃ 7 = w := by rw [hl₃]; rfl
  have b13 : l₃ 13 = cb + 4 * i := by rw [hl₃]; exact a13
  have b14 : l₃ 14 = q + 8 + 4 * i := by rw [hl₃]; exact a14
  refine wp_seq (call_of (R := fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ r < 2 ^ 32 ∧
    ∃ vs, List.Forall₂ LevelEq (([] : List RawLevel).map (·.subst [] [])) vs ∧ ∀ a c, G.name a = some c → G'.con a r = some (c, vs)) (fun k hk => ?_) ?_)
  · have := hv k hk m G (w % 2 ^ 27) I [] [] [] h.inv n2 h.inst
    simpa only [List.map_cons, List.map_nil, listE, Exp.eval, b7, (K₃ 4 (by decide)).trans l4] using this
  rintro m₁ r ⟨G₁, S₁, -, vs, v1, v2⟩
  obtain rfl : vs = [] := by cases v1; rfl
  refine wp_seq (wp_need fun h3 => ?_)
  obtain rfl : r = 0 := by simpa only [Cnd.holds, Exp.eval, set, ite_true] using h3
  have c1 := v2 _ _ n1
  have R₁ : StackRest B (vsp m) m G m₁ G₁ := (S₁ 0).rest (Nat.le_refl _)
  have g₁ := h.step (S₁ 1)
  have f₁ := f.rest h.inv R₁ (by omega)
  obtain ⟨l₄, hl₄⟩ : ∃ x, x = set l₃ 15 0 := ⟨_, rfl⟩
  rw [← hl₄]
  have K₄ : LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 16, 18] l l₄ := hl₄ ▸ K₃.set (by decide)
  have d7 : l₄ 7 = w := by rw [hl₄]; exact b7
  have d13 : l₄ 13 = cb + 4 * i := by rw [hl₄]; exact b13
  have d14 : l₄ 14 = q + 8 + 4 * i := by rw [hl₄]; exact b14
  refine wp_seq (wp_store ?_)
  rw [show Exp.eval m₁ l₄ &14 = q + 8 + 4 * i from d14, show Exp.eval m₁ l₄ (idxE &7) = idxOf w by simp only [idxE, Exp.eval, d7]; rfl]
  have x₁ : idxOf w < 2 ^ 32 := by unfold idxOf; omega
  have R₂ : StackRest B (q + 8 + 4 * i) m₁ G₁ (wr m₁ .st (q + 8 + 4 * i) (idxOf w)) G₁ := .store g₁.inv (Nat.le_refl _) (by omega)
  have g₂ : Rig B q I (wr m₁ .st (q + 8 + 4 * i) (idxOf w)) G₁ := g₁.store (by omega)
  have r₂ : rd (wr m₁ .st (q + 8 + 4 * i) (idxOf w)) .st (q + 8 + 4 * i) = idxOf w := (rd_wr_same ..).trans (Nat.mod_eq_of_lt x₁)
  have f₂ := f₁.rest g₁.inv R₂ (by omega)
  have R02 := (R₁.mono (d' := q + 8 + 4 * i) (by omega)).trans R₂ (Nat.le_refl _)
  generalize wr m₁ .st (q + 8 + 4 * i) (idxOf w) = m₂ at *
  have k₂ := hc.rest R02.outlives (by omega)
  have ad : ∀ {m₀ : Mem} {l₀ : Loc}, l₀ 13 = cb + 4 * i → ∀ j < 4, Exp.eval m₀ l₀ (&13 ⊞ #j) = cb + 4 * i + j := fun h j hj => by
    simp only [Exp.eval, h]; omega
  have ad' : ∀ {m₀ : Mem} {l₀ : Loc}, l₀ 14 = q + 8 + 4 * i → ∀ j < 4, Exp.eval m₀ l₀ (&14 ⊞ #j) = q + 8 + 4 * i + j := fun h j hj => by
    simp only [Exp.eval, h]; omega
  refine wp_seq (wp_side he ha g₂ f₂ (c := 3) ((K₄ 1 (by decide)).trans l1) ((K₄ 4 (by decide)).trans l4) (by decide)
    (by rw [ad d13 1 (by decide)]; exact k₂.a) hf.closed.1 (by decide) (fun _ _ _ => rfl) ?_)
  intro m₃ G₃ x g₃ f₃ S₃ o₃
  have K₅ := K₄.set (x := 7) (v := x) (by decide)
  have d13 : set l₄ 7 x 13 = cb + 4 * i := d13
  have d14 : set l₄ 7 x 14 = q + 8 + 4 * i := d14
  have d7 : set l₄ 7 x 7 = x := rfl
  generalize set l₄ 7 x = l₅ at *
  refine wp_seq (wp_store ?_)
  rw [ad' d14 1 (by decide), show Exp.eval m₃ l₅ &7 = x from d7]
  have v₂ : vsp m₂ = vsp m := R02.vsp
  have R₃ : StackRest B (q + 8 + 4 * i + 1) m₂ G₁ m₃ G₃ := S₃.rest (by omega)
  have x₃ : x < 2 ^ 32 := by have := g₃.inv.is_lt o₃.1; omega
  have R₄ : StackRest B (q + 8 + 4 * i + 1) m₃ G₃ (wr m₃ .st (q + 8 + 4 * i + 1) x) G₃ := .store g₃.inv (Nat.le_refl _) (by omega)
  have g₄ : Rig B q I (wr m₃ .st (q + 8 + 4 * i + 1) x) G₃ := g₃.store (by omega)
  have r₄ : rd (wr m₃ .st (q + 8 + 4 * i + 1) x) .st (q + 8 + 4 * i + 1) = x := (rd_wr_same ..).trans (Nat.mod_eq_of_lt x₃)
  have f₄ := f₃.rest g₃.inv R₄ (by omega)
  have o₄ := o₃.rest f₃ g₃.inv R₄ (by omega) (by decide)
  have R24 := R₃.trans R₄ (Nat.le_refl _)
  generalize wr m₃ .st (q + 8 + 4 * i + 1) x = m₄ at *
  have k₄ := k₂.rest R24.outlives (by omega)
  refine wp_seq (wp_side he ha g₄ f₄ (c := 3) ((K₅ 1 (by decide)).trans l1) ((K₅ 4 (by decide)).trans l4) (by decide)
    (by rw [ad d13 2 (by decide)]; exact k₄.b) hf.closed.2.1 (by decide) (fun _ _ _ => rfl) ?_)
  intro m₅ G₅ y g₅ f₅ S₅ o₅
  have K₆ := K₅.set (x := 7) (v := y) (by decide)
  have d13 : set l₅ 7 y 13 = cb + 4 * i := d13
  have d14 : set l₅ 7 y 14 = q + 8 + 4 * i := d14
  have d7 : set l₅ 7 y 7 = y := rfl
  generalize set l₅ 7 y = l₆ at *
  refine wp_seq (wp_store ?_)
  rw [ad' d14 2 (by decide), show Exp.eval m₅ l₆ &7 = y from d7]
  have v₄ : vsp m₄ = vsp m := R24.vsp.trans v₂
  have R₅ : StackRest B (q + 8 + 4 * i + 2) m₄ G₃ m₅ G₅ := S₅.rest (by omega)
  have x₅ : y < 2 ^ 32 := by have := g₅.inv.is_lt o₅.1; omega
  have R₆ : StackRest B (q + 8 + 4 * i + 2) m₅ G₅ (wr m₅ .st (q + 8 + 4 * i + 2) y) G₅ := .store g₅.inv (Nat.le_refl _) (by omega)
  have g₆ : Rig B q I (wr m₅ .st (q + 8 + 4 * i + 2) y) G₅ := g₅.store (by omega)
  have r₆ : rd (wr m₅ .st (q + 8 + 4 * i + 2) y) .st (q + 8 + 4 * i + 2) = y := (rd_wr_same ..).trans (Nat.mod_eq_of_lt x₅)
  have f₆ := f₅.rest g₅.inv R₆ (by omega)
  have o₆ := o₅.rest f₅ g₅.inv R₆ (by omega) (by decide)
  have R46 := R₅.trans R₆ (Nat.le_refl _)
  generalize wr m₅ .st (q + 8 + 4 * i + 2) y = m₆ at *
  have k₆ := k₄.rest R46.outlives (by omega)
  refine wp_seq (wp_side he ha g₆ f₆ (c := 0) ((K₆ 1 (by decide)).trans l1) ((K₆ 4 (by decide)).trans l4) (by decide)
    (by rw [ad d13 3 (by decide)]; exact k₆.out) hf.closed.2.2 (by decide) (fun _ _ _ => rfl) ?_)
  intro m₇ G₇ z g₇ f₇ S₇ o₇
  have K₇ := K₆.set (x := 7) (v := z) (by decide)
  have d14 : set l₆ 7 z 14 = q + 8 + 4 * i := d14
  have d7 : set l₆ 7 z 7 = z := rfl
  generalize set l₆ 7 z = l₇ at *
  refine wp_store ?_
  rw [ad' d14 3 (by decide), show Exp.eval m₇ l₇ &7 = z from d7]
  have v₆ : vsp m₆ = vsp m := R46.vsp.trans v₄
  have R₇ : StackRest B (q + 8 + 4 * i + 3) m₆ G₅ m₇ G₇ := S₇.rest (by omega)
  have x₇ : z < 2 ^ 32 := by have := g₇.inv.is_lt o₇.1; omega
  have R₈ : StackRest B (q + 8 + 4 * i + 3) m₇ G₇ (wr m₇ .st (q + 8 + 4 * i + 3) z) G₇ := .store g₇.inv (Nat.le_refl _) (by omega)
  have g₈ : Rig B q I (wr m₇ .st (q + 8 + 4 * i + 3) z) G₇ := g₇.store (by omega)
  have r₈ : rd (wr m₇ .st (q + 8 + 4 * i + 3) z) .st (q + 8 + 4 * i + 3) = z := (rd_wr_same ..).trans (Nat.mod_eq_of_lt x₇)
  have f₈ := f₇.rest g₇.inv R₈ (by omega)
  have o₈ := o₇.rest f₇ g₇.inv R₈ (by omega) (by decide)
  have R68 := R₇.trans R₈ (Nat.le_refl _)
  generalize wr m₇ .st (q + 8 + 4 * i + 3) z = m₈ at *
  have R48 := R46.trans R68 (by omega)
  have R28 := R24.trans R48 (by omega)
  have R08 := R02.trans R28 (by omega)
  have oa := o₄.rest f₄ g₄.inv R48 (by omega) (by decide)
  have ob := o₆.rest f₆ g₆.inv R68 (by omega) (by decide)
  refine hQ m₈ G₇ l₇ g₈ f₈ (R08.mono (by omega)) ⟨by rw [R08.vsp]; omega, fun j hj => ?_⟩ K₇
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact (hC.rest h.inv R08 (Nat.le_refl _)).2 j hj
  rw [r₈, R68.st (q + 8 + 4 * j + 2) (by omega), r₆, R48.st (q + 8 + 4 * j + 1) (by omega), r₄, R28.st (q + 8 + 4 * j) (by omega), r₂]
  refine ⟨⟨oa.1, ob.1, o₈.1⟩, fun x => ?_⟩
  obtain ⟨C, D, T, hC1, hD1, t1, t2, t3⟩ := hf.typed
  refine cond_of_row hB (ns := [ρ 0, ρ 1, ρ 2]) (vs := vec m₈ q 3) (R28.grow.ghost.con c1) hf.a hf.b hC1 hD1 t1 t2 t3 hf.nums oa ob ?_ hf.atoms
    (fun W => f₈.args g₈.inv (row_nums W ρ)) (hX x)
  exact o₈.mono fun w s hs => ⟨c.out, [], rfl, .nil, hs⟩

structure SRow where
  conds : List RCond
  lhs : Tree
  rhs : Tree
  argc : Nat

structure SRow.Fine (B : Judge Φ) (r : SRow) : Prop where
  lhs : r.lhs.Closed
  rhs : r.rhs.Closed
  argc : r.argc ≤ 6
  conds : ∀ c ∈ r.conds, c.Fine B

def SRow.At (B : Judge Φ) (ρ : Nat → Nat) (r : SRow) : Prop := (∀ c ∈ r.conds, c.At B ρ) → ∀ (W : Named B) as, RowArgs W ρ r.argc as →
  W.Good (r.lhs.apps as) → W.Good (r.rhs.apps as) → W.Same (r.lhs.apps as) (r.rhs.apps as)

structure SRowAt (B : Judge Φ) (m : Mem) (G : Ghost) (q p : Nat) (r : SRow) : Prop where
  lt : p + 5 ≤ q
  lhs : rd m .st p ≠ absent → G.term (rd m .st p) = some r.lhs
  rhs : rd m .st (p + 1) ≠ absent → G.term (rd m .st (p + 1)) = some r.rhs
  goneL : rd m .st p = absent → ∃ h ∈ r.lhs.consts Φ, Away B h
  goneR : rd m .st (p + 1) = absent → ∃ h ∈ r.rhs.consts Φ, Away B h
  argc : rd m .st (p + 2) = r.argc
  len : rd m .st (p + 3) = r.conds.length
  cells : rd m .st (p + 4) + 4 * r.conds.length ≤ q
  conds : ∀ i (h : i < r.conds.length), CondMay m G (rd m .st (p + 4) + 4 * i) r.conds[i]

theorem SRowAt.rest {p : Nat} {r : SRow} (h : SRowAt B m G q p r) (K : Outlives B q m G m' G') : SRowAt B m' G' q p r := by
  obtain ⟨h1, h2, h3, g1, g2, h4, h5, h6, h7⟩ := h
  have e : ∀ j < 5, rd m' .st (p + j) = rd m .st (p + j) := fun j hj => K.st _ (by omega)
  refine ⟨h1, by rw [K.st _ (by omega), K.term]; exact h2, by rw [e 1 (by decide), K.term]; exact h3, by rw [K.st _ (by omega)]; exact g1, by rw [e 1 (by decide)]; exact g2,
    (e 2 (by decide)).trans h4, (e 3 (by decide)).trans h5, by rw [e 4 (by decide)]; exact h6, fun i hi => ?_⟩
  rw [e 4 (by decide)]; exact (h7 i hi).rest K (by omega)

section
variable {Y : Fn → Stmt}

theorem wp_rowQ (hB : B.Facts) (he : ∀ k < n, EvalSpec B (prog Y) k .eval) (ha : ∀ k < n, ApplySpec B (prog Y) k) (hv : ∀ k < n, LevelsSpec B (prog Y) k)
    (hr : ∀ k < n, CredSpec B (prog Y) k) (hn : ∀ k < n, ConvSpec B (prog Y) k) (hs : ∀ k < n, RedSameSpec B (prog Y) k)
    (h : Rig B q I m G) (f : ArgCells B ρ q m G) {p : Nat} {r : SRow} (l1 : l 1 = q) (l4 : l 4 = I) (l8 : l 8 = p)
    (hp : SRowAt B m G q p r) {o : Nat} (l18 : l 18 = 2 ^ o) (nl : rd m .st p ≠ absent) (nr : rd m .st (p + 1) ≠ absent) (hf : r.Fine B)
    (hQ : ∀ m' G' l', Rig B q I m' G' → ArgCells B ρ q m' G' → StackRest B q m G m' G' → LocsEq [0, 1, 2, 3, 4, 5, 16] l l' →
      BitsIn (l 6) (l' 6) → ((l' 6).testBit o = false → r.At B ρ) → Q m' l') :
    wp (prog Y) (fun _ => True) n rowQ Q m l := by
  have hq := h.lt
  have hp5 := hp.lt
  have ad : ∀ j < 5, (p + j) % 2 ^ 64 = p + j := fun j hj => Nat.mod_eq_of_lt (by omega)
  refine wp_seq (wp_set ?_)
  rw [show Exp.eval m l (L .st (&8 ⊞ #3)) = r.conds.length by simp only [Exp.eval, l8, ad 3 (by decide), hp.len]]
  refine wp_seq (wp_set ?_)
  rw [show Exp.eval m (set l 11 r.conds.length) #0 = 0 from rfl]
  let ks := [0, 1, 2, 3, 4, 5, 6, 8, 11, 16, 18]
  have K₁ : LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 16, 18] l (set (set l 11 r.conds.length) 12 0) := ((LocsEq.refl _ l).set (by decide)).set (by decide)
  refine wp_seq (wp_loop (fun m' v => ∃ G', Rig B q I m' G' ∧ ArgCells B ρ q m' G' ∧ StackRest B q m G m' G' ∧ LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 16, 18] l v ∧
    v 11 = r.conds.length ∧ v 12 ≤ r.conds.length ∧ Conds (∀ c ∈ r.conds, c.At B ρ) m' G' B (q + 8) (v 12)) ?_ ?_ ?_)
  · exact ⟨G, h, f, .refl h.inv, K₁, rfl, Nat.zero_le _, by have := h.room; unfold nativeRoom at this; show q + 8 + 4 * 0 ≤ _; omega,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · rintro k hk m' v ⟨G', h', f', R', K, v11, -, hC⟩ hlt
    have hlt : v 12 < v 11 := hlt
    have hi : v 12 < r.conds.length := by omega
    have hp' := hp.rest R'.outlives
    have hc4 := hp'.cells
    refine wp_seq (wp_cond hB (fun j hj => he j (by omega)) (fun j hj => ha j (by omega)) (fun j hj => hv j (by omega)) h' f'
      ((K 1 (by decide)).trans l1) ((K 4 (by decide)).trans l4) ((K 8 (by decide)).trans l8) rfl hp5 rfl (by omega) (hp'.conds _ hi)
      (hf.conds _ (List.getElem_mem hi)) (fun x => x _ (List.getElem_mem hi)) hC ?_)
    intro m'' G'' v' h'' f'' R'' hC' K'
    have e12 : v' 12 = v 12 := K' 12 (by decide)
    refine wp_set ?_
    rw [show Exp.eval m'' v' (&12 ⊞ #1) = v 12 + 1 by simp only [Exp.eval, e12]; omega]
    exact ⟨G'', h'', f'', R'.trans R'' (Nat.le_refl _), (K.trans K' (by decide)).set (by decide), (K' 11 (by decide)).trans v11, hi, hC'⟩
  rintro m₁ v ⟨G₁, h₁, f₁, R₁, K₂, v11, v12, hC⟩ hge
  have hge : ¬ v 12 < v 11 := hge
  obtain e12 : v 12 = r.conds.length := by omega
  rw [e12] at hC
  clear_value ks
  have p₁ := hp.rest R₁.outlives
  have rm := h₁.room
  unfold nativeRoom at rm
  have b1 := (K₂ 1 (by decide)).trans l1
  have b4 := (K₂ 4 (by decide)).trans l4
  have b8 := (K₂ 8 (by decide)).trans l8
  refine wp_seq (wp_side (c := r.argc) he ha h₁ f₁ b1 b4 (by decide) (by rw [show Exp.eval m₁ v &8 = p from b8]; exact p₁.lhs (by rw [R₁.st _ (by omega)]; exact nl)) hf.lhs hf.argc
    (fun m' w st => by simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false, b8, ad 2 (by decide)]; rw [st _ (by omega)]; exact p₁.argc) ?_)
  intro m₂ G₂ a h₂ f₂ S₂ o₂
  have R₂ : StackRest B (q + 4096) m₁ G₁ m₂ G₂ := S₂.rest rm
  have hC₂ := hC.step h₁.inv S₂
  have K₃ := K₂.set (x := 9) (v := a) (by decide)
  have c9 : set v 9 a 9 = a := rfl
  have c11 : set v 9 a 11 = r.conds.length := v11
  generalize set v 9 a = v₂ at *
  have b1 := (K₃ 1 (by decide)).trans l1
  refine wp_seq (call_of (R := fun m' z => ∃ G', Step m₂ G₂ B m' G' border ∧ OkIf (∀ c ∈ r.conds, c.At B ρ) B m' G' a z) (fun k hk => ?_) ?_)
  · have := hr k hk _ m₂ G₂ a (q + 8) r.conds.length border h₂.inv o₂.1 hC₂ (by decide)
    simpa only [List.map_cons, List.map_nil, Exp.eval, b1, c9, c11, Nat.mod_eq_of_lt (show q + 8 < 2 ^ 64 by omega)] using this
  rintro m₃ z ⟨G₃, S₃, oz⟩
  have S₃ := S₃.mono (show 1 ≤ border by decide)
  have h₃ := h₂.step S₃
  have rm₂ := h₂.room
  unfold nativeRoom at rm₂
  have R₃ : StackRest B (q + 4096) m₂ G₂ m₃ G₃ := S₃.rest rm₂
  have f₃ := f₂.rest h₂.inv R₃ (by omega)
  have R13 := R₂.trans R₃ (Nat.le_refl _)
  have p₃ := p₁.rest (R13.mono (by omega)).outlives
  have K₄ := K₃.set (x := 9) (v := z) (by decide)
  have c9 : set v₂ 9 z 9 = z := rfl
  generalize set v₂ 9 z = v₃ at *
  have b1 := (K₄ 1 (by decide)).trans l1
  have b4 := (K₄ 4 (by decide)).trans l4
  have b8 := (K₄ 8 (by decide)).trans l8
  refine wp_seq (wp_side (c := r.argc) he ha h₃ f₃ b1 b4 (by decide) (by
      rw [show Exp.eval m₃ v₃ (&8 ⊞ #1) = p + 1 by simp only [Exp.eval, b8, ad 1 (by decide)]]; exact p₃.rhs (by rw [R13.st _ (by omega), R₁.st _ (by omega)]; exact nr)) hf.rhs hf.argc
    (fun m' w st => by simp only [Exp.eval, set, Nat.reduceEqDiff, ite_false, b8, ad 2 (by decide)]; rw [st _ (by omega)]; exact p₃.argc) ?_)
  intro m₄ G₄ b h₄ f₄ S₄ o₄
  have rm₃ := h₃.room
  unfold nativeRoom at rm₃
  have R₄ : StackRest B (q + 4096) m₃ G₃ m₄ G₄ := S₄.rest rm₃
  have R24 := R₃.trans R₄ (Nat.le_refl _)
  have K₅ := K₄.set (x := 10) (v := b) (by decide)
  have c9 : set v₃ 10 b 9 = z := c9
  have c10 : set v₃ 10 b 10 = b := rfl
  generalize set v₃ 10 b = v₄ at *
  have oa := o₂.rest f₂ h₂.inv R24 (by omega) hf.argc
  have oz := oz.step R₄.grow h₃.inv.vals (R₃.grow.is o₂.1)
  refine wp_seq (wp_same hn hs h₄.inv (by decide) (by decide) (by decide) rfl fun m₅ G₅ v₅ y T₅ e₅ e7 hy => ?_)
  have S₅ := T₅.mono (show 1 ≤ border by decide)
  have R₅ : StackRest B q m₄ G₄ m₅ G₅ := S₅.rest (by have := h₄.room; omega)
  have h₅ := h₄.step S₅
  have f₅ : ArgCells B ρ q m₅ G₅ := f₄.rest h₄.inv (S₅.rest (Nat.le_refl _)) (by have := h₄.room; unfold nativeRoom at this; omega)
  have R05 : StackRest B q m G m₅ G₅ := (R₁.trans ((R13.trans R₄ (Nat.le_refl _)).mono (by omega)) (Nat.le_refl _)).trans R₅ (Nat.le_refl _)
  have K₆ : LocsEq [0, 1, 2, 3, 4, 5, 6, 8, 16, 18] l v₅ := fun y hy => (e₅ y (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
    (by rintro rfl; revert hy; decide)).trans (K₅ y hy)
  refine wp_when (fun _ => wp_set ?_) fun h7 => ?_
  · have e : set v₅ 6 (Exp.eval m₅ v₅ (.or &6 &18)) 6 = l 6 ||| 2 ^ o := by
      show v₅ 6 ||| v₅ 18 = _; rw [K₆ 6 (by decide), K₆ 18 (by decide), l18]
    exact hQ m₅ G₅ _ h₅ f₅ R05 ((K₆.sub (by decide)).set (by decide)) (by rw [e]; exact BitsIn.or _ _) fun h => by rw [e, bit_or] at h; cases h
  · refine hQ m₅ G₅ v₅ h₅ f₅ R05 (K₆.sub (by decide)) (by rw [K₆ 6 (by decide)]; exact .refl _) fun _ hc W as har g g' => ?_
    have h7 : y ≠ 0 := by rw [← e7]; exact h7
    obtain ⟨-, -, e⟩ := hy h7
    rw [show Exp.eval m₄ v₄ &9 = z from c9, show Exp.eval m₄ v₄ &10 = b from c10] at e
    exact row_same oa (oz.2 hc) o₄ (e.back T₅.grow h₄.inv.vals oz.1 o₄.1) (f₄.args h₄.inv har) g g'

omit [Tabs B] in
theorem consts_apps_left : ∀ (as : List Tree) {t : Tree} {h : Name}, h ∈ t.consts Φ → h ∈ (t.apps as).consts Φ
  | [], _, _, hh => hh
  | a :: as, t, _, hh => consts_apps_left as (t := .app t a) (.inl hh)

/-- What `pickP` finds for row `k`. -/
def pickAt : List (Nat × Nat × Nat) → Nat → Option (Nat × Nat)
  | [], _ => none
  | (e, rests, own) :: gs, k => if k < e then some (rests, own) else pickAt gs k

omit [Tabs B] [B.Lawful] in
theorem pick_ok {P : Fn → Stmt} {rests own : Nat} : ∀ {gs : List (Nat × Nat × Nat)}, pickAt gs (l 5) = some (rests, own) →
    Q m (set (set l 17 rests) 18 (2 ^ own)) → wp P (fun _ => True) n (pickP gs) Q m l
  | [], h, _ => by cases h
  | (e, r, o) :: gs, h, hQ => by
    unfold pickAt at h
    refine wp_ite (fun g => ?_) fun g => ?_
    · rw [ite_eq_left (show l 5 < e from g)] at h
      cases h; exact wp_seq (wp_set (wp_set hQ))
    · rw [ite_eq_right (show ¬ l 5 < e from g)] at h
      exact pick_ok h hQ

theorem wp_srow (hB : B.Facts) (he : ∀ k < n, EvalSpec B (prog Y) k .eval) (ha : ∀ k < n, ApplySpec B (prog Y) k) (hv : ∀ k < n, LevelsSpec B (prog Y) k)
    (hr : ∀ k < n, CredSpec B (prog Y) k) (hn : ∀ k < n, ConvSpec B (prog Y) k) (hs : ∀ k < n, RedSameSpec B (prog Y) k)
    (h : Rig B q I m G) (f : ArgCells B ρ q m G) {p : Nat} {r : SRow} (l1 : l 1 = q) (l4 : l 4 = I) (l8 : l 8 = p)
    (hp : SRowAt B m G q p r) {gs : List (Nat × Nat × Nat)} {rests o : Nat} (hg : pickAt gs (l 5) = some (rests, o)) (hf : l 6 &&& rests = 0 → r.Fine B)
    (hQ : ∀ m' G' l', Rig B q I m' G' → ArgCells B ρ q m' G' → StackRest B q m G m' G' → LocsEq [0, 1, 2, 3, 4, 5, 16] l l' →
      BitsIn (l 6) (l' 6) → ((l' 6).testBit o = false → l 6 &&& rests = 0 ∧ r.At B ρ) → Q m' l') :
    wp (prog Y) (fun _ => True) n (rowP gs) Q m l := by
  have hq := h.lt
  have hp5 := hp.lt
  have no : ∀ {t : Tree}, (∃ h ∈ t.consts Φ, Away B h) → ∀ (W : Named B) as, ¬ W.Good (t.apps as) := fun ⟨x, hx, hA⟩ W as g => by
    have := g.1.1 x (consts_apps_left as hx)
    exact hA W.toWorld this
  refine wp_seq (pick_ok hg ?_)
  have K : LocsEq [0, 1, 2, 3, 4, 5, 16] l (set (set l 17 rests) 18 (2 ^ o)) := ((LocsEq.refl _ l).set (by decide)).set (by decide)
  have b1 : set (set l 17 rests) 18 (2 ^ o) 1 = q := l1
  have b4 : set (set l 17 rests) 18 (2 ^ o) 4 = I := l4
  have b8 : set (set l 17 rests) 18 (2 ^ o) 8 = p := l8
  have b6 : set (set l 17 rests) 18 (2 ^ o) 6 = l 6 := rfl
  have b17 : set (set l 17 rests) 18 (2 ^ o) 17 = rests := rfl
  have b18 : set (set l 17 rests) 18 (2 ^ o) 18 = 2 ^ o := rfl
  generalize set (set l 17 rests) 18 (2 ^ o) = v at *
  have e : (L .st &8 ≐ #absent ⋎ L .st (&8 ⊞ #1) ≐ #absent).holds m v ↔ (rd m .st p = absent ∨ rd m .st (p + 1) = absent) := by
    simp only [Cnd.holds, Exp.eval, b8, Nat.mod_eq_of_lt (show p + 1 < 2 ^ 64 by omega)]
  refine wp_ite (fun g0 => ?_) fun _ => ?_
  · have g0 : l 6 &&& rests = 0 := by rw [← b6, ← b17]; exact g0
    refine wp_ite (fun g => wp_skip (hQ m G v h f (.refl h.inv) K (b6 ▸ .refl _) fun _ => ⟨g0, fun _ W as _ g1 g2 => ?_⟩)) fun g => ?_
    · rcases e.mp g with g | g
      · exact absurd g1 (no (hp.goneL g) W as)
      · exact absurd g2 (no (hp.goneR g) W as)
    · have g := not_or.mp (mt e.mpr g)
      exact wp_rowQ hB he ha hv hr hn hs h f b1 b4 b8 hp b18 g.1 g.2 (hf g0) fun m' G' l' x1 x2 x3 K' x4 x5 =>
        hQ m' G' l' x1 x2 x3 (K.trans K' (by decide)) (b6 ▸ x4) fun h => ⟨g0, x5 h⟩
  · have e : set v 6 (Exp.eval m v (.or &6 &18)) 6 = l 6 ||| 2 ^ o := by
      show v 6 ||| v 18 = _; rw [b6, b18]
    exact wp_set (hQ m G _ h f (.refl h.inv) (K.set (by decide)) (by rw [e]; exact BitsIn.or _ _) fun h => by rw [e, bit_or] at h; cases h)

end

end Soulgem.R
