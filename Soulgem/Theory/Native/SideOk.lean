module

public import Soulgem.Theory.Native.ItemsOk
public import Soulgem.Theory.Native.RowCore

/-! A closed function of the file at the arguments on the stack: three unknown numbers and three proofs. -/

@[expose] public section

namespace Soulgem.R

open Metalean Soulgem.Tree

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' G'' : Ghost}
  {l : Loc} {Q : Mem → Loc → Prop} {ρ : Nat → Nat} {q I : Nat}

theorem StackRest.store {d i v : Nat} (hI : Inv m G B) (h : d ≤ i) (h32 : i < 2 ^ 32) : StackRest B d m G (wr m .st i v) G := by
  have x := hI.quiet (m' := wr m .st i v) (fun c _ h1 _ j => rd_wr_col h1 ..) (fun j _ _ => rd_wr_col (by decide) ..)
    (by rw [show R.vsp (wr m .st i v) = R.vsp m from rd_wr_col (by decide) ..]; exact hI.vsp)
  exact ⟨x.1, x.2, rd_wr_col (by decide) .., (StackAbove.store h h32).2⟩

theorem StackRest.mono {d d' : Nat} (h : StackRest B d m G m' G') (hd : d' ≤ d) : StackRest B d' m G m' G' :=
  { h with st := fun i hi => h.st i (Nat.lt_of_lt_of_le hi hd) }

structure Rig (B : Blocks Φ) [Tabs B] (q I : Nat) (m : Mem) (G : Ghost) : Prop where
  inv : Inv m G B
  room : q + nativeRoom ≤ vsp m
  frame : ∃ E, Frame m G 1 (fun _ => False) E I
  inst : G.inst I = some ([], [])
  lt32 : I < 2 ^ 32

theorem Rig.lt (h : Rig B q I m G) : q + 4096 ≤ 2 ^ 31 := by
  have := h.inv.vsp; have := h.room; unfold nativeRoom at this; omega

theorem Rig.step (h : Rig B q I m G) (S : Step m G B m' G' 1) : Rig B q I m' G' :=
  ⟨S.inv, by rw [S.vsp]; exact h.room, h.frame.imp fun _ f => f.step S, S.grow.ghost.inst h.inst, h.lt32⟩

theorem Rig.store {i v : Nat} (h : Rig B q I m G) (h32 : i < 2 ^ 32) : Rig B q I (wr m .st i v) G := by
  have R := StackRest.store (d := 0) (v := v) h.inv (Nat.zero_le i) h32
  refine ⟨R.inv, by rw [R.vsp]; exact h.room, h.frame.imp fun E f => ⟨f.pos, fun _ h => h.elim, ?_⟩, h.inst, h.lt32⟩
  rw [rd_wr_col (by decide)]; exact f.top

structure ArgCells (B : Blocks Φ) (ρ : Nat → Nat) (q : Nat) (m : Mem) (G : Ghost) : Prop where
  num : ∀ j < 3, Is m (rd m .st (q + j)) ∧ ∀ W : Named B, Fill m G W (rd m .st (q + j)) (Tree.num (ρ j))
  one : ∀ j < 6, 3 ≤ j → rd m .st (q + j) = 1

theorem ArgCells.rest {d : Nat} (h : ArgCells B ρ q m G) (hI : Inv m G B) (R : StackRest B d m G m' G') (hd : q + 6 ≤ d) : ArgCells B ρ q m' G' where
  num j hj := by
    rw [R.st _ (by omega)]
    exact ⟨R.grow.is (h.num j hj).1, fun W => ((h.num j hj).2 W).fwd R.grow hI.vals (h.num j hj).1⟩
  one j hj h3 := by rw [R.st _ (by omega)]; exact h.one j hj h3

theorem ArgCells.is (h : ArgCells B ρ q m G) (hI : Inv m G B) (j : Nat) (hj : j < 6) : Is m (rd m .st (q + j)) := by
  by_cases h3 : j < 3
  · exact (h.num j h3).1
  · rw [h.one j hj (by omega)]; exact ⟨by decide, hI.blank.1⟩

def RowArgs (W : Named B) (ρ : Nat → Nat) (c : Nat) (as : List Tree) : Prop := as.length = c ∧ c ≤ 6 ∧
  ∀ j (h : j < as.length), (j < 3 → as[j] = Tree.num (ρ j)) ∧ (3 ≤ j → W.IsProof as[j] ∧ as[j].Closed)

theorem num_closed (k : Nat) : (Tree.num k).Closed := fun _ h => h

theorem vec_length (m : Mem) (p c : Nat) : (vec m p c).length = c := by simp [vec]

theorem vec_rest {d c : Nat} (R : StackRest B d m G m' G') (hd : q + c ≤ d) : vec m' q c = vec m q c :=
  List.map_congr_left fun j hj => R.st _ (by have := List.mem_range.mp hj; omega)

theorem ArgCells.args (h : ArgCells B ρ q m G) (hI : Inv m G B) {W : Named B} {c : Nat} {as : List Tree} (ha : RowArgs W ρ c as) :
    List.Forall₂ (Arg m G W) (vec m q c) as := by
  obtain ⟨h1, h2, h3⟩ := ha
  refine List.forall₂_iff_get.mpr ⟨(vec_length ..).trans h1.symm, fun j hj hj' => ?_⟩
  simp only [List.get_eq_getElem, vec_get]
  obtain ⟨h4, h5⟩ := h3 j hj'
  by_cases hc : j < 3
  · rw [h4 hc]; exact ⟨num_closed _, .inr ((h.num j hc).2 W)⟩
  · obtain ⟨h6, h7⟩ := h5 (by omega)
    refine ⟨h7, .inr ?_⟩
    rw [h.one j (by omega) (by omega)]
    exact .blank hI.blank.2.1 h6 h7

omit [Tabs B] in
theorem row_nums (W : Named B) (ρ : Nat → Nat) : RowArgs W ρ 3 (nums [ρ 0, ρ 1, ρ 2]) := by
  refine ⟨rfl, by decide, fun j hj => ⟨fun _ => ?_, fun h => absurd hj (by simp; omega)⟩⟩
  match j, hj with
  | 0, _ | 1, _ | 2, _ => rfl

abbrev AtArgs (B : Blocks Φ) (q : Nat) (m : Mem) (G : Ghost) (t : Tree) (c v : Nat) : Prop := Ok (B := B) m G (Ap m G (The t) (vec m q c)) v

theorem AtArgs.rest {d c v : Nat} {t : Tree} (h : AtArgs B q m G t c v) (f : ArgCells B ρ q m G) (hI : Inv m G B) (R : StackRest B d m G m' G')
    (hd : q + 6 ≤ d) (hc : c ≤ 6) : AtArgs B q m' G' t c v := by
  unfold AtArgs
  rw [vec_rest R (by omega)]
  refine h.fwd R.grow hI.vals fun w s hs => hs.back R.grow hI.vals (fun a ha => .inr ?_) fun _ h => h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  rw [vec_get]; rw [vec_length] at hj; exact f.is hI j (by omega)

theorem wp_side (he : ∀ k < n, EvalSpec B P k .eval) (ha : ∀ k < n, ApplySpec B P k) (h : Rig B q I m G) (f : ArgCells B ρ q m G)
    {x c : Nat} {a e : Exp} {t : Tree} (l1 : l 1 = q) (l4 : l 4 = I) (hx : 1 ≠ x) (ht : G.term (rd m .st (a.eval m l)) = some t)
    (hc : t.Closed) (h5 : c ≤ 6) (hce : ∀ m' v, (∀ i < q, rd m' .st i = rd m .st i) → e.eval m' (set l x v) = c)
    (hQ : ∀ m' G' r, Rig B q I m' G' → ArgCells B ρ q m' G' → Step m G B m' G' 1 → AtArgs B q m' G' t c r → Q m' (set l x r)) :
    wp P (fun _ => True) n (sideP x a e) Q m l := by
  obtain ⟨E, fr⟩ := h.frame
  have hq := h.lt
  have hr := h.room
  unfold nativeRoom at hr
  refine wp_seq (call_of (R := fun m' r => ∃ G', Step m G B m' G' 1 ∧ Ok (B := B) m' G' (Cl m' G' t E I) r) (fun k hk => ?_) ?_)
  · have := he k hk m G (rd m .st (a.eval m l)) t 1 I border E h.inv ht (fr.mono fun i hi => absurd hi (hc i)) (by decide) (by decide) h.lt32
    simp only [List.map_cons, List.map_nil, Exp.eval, l4]
    exact wp_mono this fun _ _ ⟨G', S, _, o⟩ => ⟨G', S, o⟩
  rintro m₁ v ⟨G₁, S₁, o₁⟩
  have h₁ := h.step S₁
  have r₁ : StackRest B (q + 4096) m G m₁ G₁ := S₁.rest hr
  have f₁ := f.rest h.inv r₁ (by omega)
  have o : Ok (B := B) m₁ G₁ (The t) v := o₁.mono fun w s hs => by
    obtain rfl := hs
    exact ⟨[], [], fun _ => .sort .zero, h₁.inst, fun _ _ h => h, fun i hi => absurd hi (hc i), by
      rw [Tree.instL_nil]; exact (close_closed _ _ 0 fun j hj => absurd hj (hc j)).symm⟩
  refine call_of (R := fun m' r => ∃ G', Step m₁ G₁ B m' G' border ∧ Ok (B := B) m' G' (Ap m' G' (The t) (vec m₁ q c)) r) (fun k hk => ?_) ?_
  · have := ha k hk m₁ G₁ v q c border (The t) h₁.inv o (by rw [S₁.vsp]; omega) (fun j hj => f₁.is h₁.inv j (by omega)) (by decide)
    simp only [List.map_cons, List.map_nil, hce m₁ v fun i hi => r₁.st i (by omega)]
    simp only [Exp.eval, set, ite_true, ite_eq_right hx, l1]
    exact this
  rintro m₂ r ⟨G₂, S₂, o₂⟩
  have S₂ := S₂.mono (show 1 ≤ border by decide)
  have r₂ : StackRest B (q + 4096) m₁ G₁ m₂ G₂ := S₂.rest (by rw [S₁.vsp]; exact hr)
  have e : set (set l x v) x r = set l x r := by funext y; simp only [set]; split <;> rfl
  rw [e]
  refine hQ m₂ G₂ r (h₁.step S₂) (f₁.rest h₁.inv r₂ (by omega)) (S₁.trans S₂ (Nat.le_refl _)) ?_
  unfold AtArgs
  rw [vec_rest r₂ (by omega)]; exact o₂

end Soulgem.R
