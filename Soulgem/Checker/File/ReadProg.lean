module

public import Soulgem.Checker.Read.File
public import Soulgem.Checker.File.Keeps

@[expose] public section

namespace Soulgem.Reader

open R Json

/-! Column `pt` has five cells for each run: the nodes, frozen nodes, names, levels and declarations before it. -/

def pointAt (m : Mem) (k : Nat) : Point :=
  ⟨rd m .pt (5 * k), rd m .pt (5 * k + 1), rd m .pt (5 * k + 2), rd m .pt (5 * k + 3), rd m .pt (5 * k + 4)⟩

def ptE (j : Nat) : Exp := .load .pt (.add (x 2) (c j))

def enter : Stmt :=
  .set 2 (.mul (x 0) (c 5)) ;; .set 30 (ptE 0) ;; .set 31 (c 0) ;; .set 32 (ptE 1) ;; .set 33 (ptE 2) ;; .set 26 (ptE 3) ;;
  .set 25 (ptE 4) ;; .set 28 (ptE 5) ;; .set 29 (ptE 6) ;; .set 27 (ptE 7) ;; .set 24 (ptE 8) ;; .set 23 (ptE 9) ;;
  .set 34 (x 1) ;; .set 40 (c 0) ;; need (.and (.not (.lt (c high) (x 34))) (.not (.lt (x 28) (x 30)))) ;;
  .store .gl (c 37) (.add (c (2 ^ 30)) (.sub (x 28) (x 30)))

def declE (j : Nat) : Exp := .load .gd (.add (.shl 3 (x 3)) (c j))
def ckE : Exp := .load .ck (.add (declE 1) (c 1))
def isProofE : Cnd := .and (.or (.eq (declE 0) (c 3)) (.eq (declE 0) (c 4))) (.or (.eq ckE (c 1)) (.eq ckE (c 5)))

def recE : Exp := .add (declE 1) (c 1)
def typeE : Exp := .load .gc (.add (.shl 4 (declE 1)) (c 6))
def isOwnE : Cnd := .and (.lt (c 2) (declE 0)) (.and (.not (.lt typeE (c (2 ^ 31)))) (.not (.eq ckE (c 0))))

def ownS : Stmt :=
  need (.not (.lt (.load .gl (c 145)) recE)) ;;
  child 36 (.sub typeE (c (2 ^ 31))) ;; need (.eq (.load .ct recE) (x 36)) ;;
  .ite (.lt (c 4) (declE 0)) (need (.not (.lt (declE 5) (c (2 ^ 31)))) ;; child 36 (.sub (declE 5) (c (2 ^ 31))) ;;
    need (.and (.eq (.load .cp recE) (.add (x 36) (c 1))) (.eq (.low 31 (.load .mk (x 36))) (c 0)))) .skip ;;
  .store .ci (.load .gc (.shl 4 (declE 1))) recE ;; .store .pr recE (c 0)

def lineE : Exp := .shr 1 (declE 7)

def values : Stmt :=
  .set 2 (.mul (x 0) (c 5)) ;; .set 3 (ptE 4) ;; need (.not (.lt (x 23) (x 3))) ;;
  .loop (.lt (x 3) (x 23)) (
    need (.and (.lt lineE (x 23)) (.eq (.load .gd (.add (.shl 3 lineE) (c 6))) (x 3))) ;;
    .ite isProofE (child 36 (declE 5) ;; .store .cp (.add (declE 1) (c 1)) (.add (x 36) (c 1))) .skip ;;
    .ite isOwnE ownS .skip ;;
    .set 3 (.add (x 3) (c 1)))

def points : Stmt :=
  need (.and (.and (.eq (x 30) (c 0)) (.eq (x 32) (c 0))) (.and (.and (.eq (x 33) (c 1)) (.eq (x 26) (c 1))) (.eq (x 25) (c 0)))) ;;
  .set 2 (.mul (.load .cu (c 0)) (c 5)) ;;
  need (.and (.and (.eq (ptE 1) (.load .gl (c 36))) (.eq (nameTo (ptE 2)) (.add (.load .gl (c 144)) (c 1))))
    (.and (.eq (ptE 3) (.load .gl (c 35))) (.eq (ptE 4) (.load .gl (c 146)))))

def keep (j y : Nat) : Stmt := .store .wm (c j) (x y) ;; need (.eq (.load .wm (c j)) (x y))
def save : Stmt := keep 0 31 ;; keep 1 32 ;; keep 2 33 ;; keep 3 26 ;; keep 4 25 ;; keep 5 40
def back (j y : Nat) : Stmt := .set y (.load .wm (c j))
def load : Stmt := back 0 31 ;; back 1 32 ;; back 2 33 ;; back 3 26 ;; back 4 25 ;; back 5 40

def readP : Stmt := need (.eq (.load .gl (c 35)) (.load .gl (c 157))) ;; .store .gl (c 160) (c 0) ;; .store .gl (c 161) (c 0) ;;
  enter ;; .ite (.eq (x 0) (c 0)) (points ;; tables ;; header) .skip ;; save ;; .call 0 .put [x 0, x 34]

def partP : Stmt := enter ;; load ;; readRun ;; .set 40 (c 0) ;; save

def finP : Stmt := enter ;; load ;; counts ;; values

def runGls : List Nat := [37, 160, 161]

variable {Pr : Fn → Stmt} {n : Nat} {M m m0 m' : Mem} {l l' : Loc} {a F n0 : Nat} {τ : State} {w : Nat → Tree} {p q : Point}

structure Entered (M m : Mem) (l : Loc) (a : Nat) (m' : Mem) (l' : Loc) : Prop where
  start : Start M (pointAt M a) (pointAt M (a + 1)) m' l'
  order : (pointAt M a).node ≤ (pointAt M (a + 1)).node
  loc : l' 40 = 0 ∧ l' 34 = l 1 ∧ l' 0 = l 0
  mem : ∀ c i, c ≠ .gl ∨ i < 2 ^ 32 ∧ i ≠ 37 → rd m' c i = rd m c i

theorem enter_ok (L : Like M m) (hp : ∀ i, rd m .pt i = rd M .pt i) (h0 : l 0 = a) (ha : a < 2 ^ 32) :
    Ends Pr n enter (Entered M m l a) m l := by
  unfold enter
  iterate 14 refine wp_seq (wp_set ?_)
  refine wp_seq (wp_need fun ⟨g1, g2⟩ => wp_store ?_)
  have e : a * 5 % 2 ^ 64 = 5 * a := by omega
  have ix : ∀ j < 10, (5 * a + j) % 2 ^ 64 = 5 * a + j := by omega
  simp only [Cnd.holds, ptE, x, c, Exp.eval, R.set, Nat.reduceEqDiff, ite_true, ite_false, h0, e, hp, ix, Nat.reduceLT] at g1 g2 ⊢
  have s0 : rd M .pt (5 * a + 0) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have s5 : rd M .pt (5 * a + 5) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have mem : ∀ v c i, c ≠ .gl ∨ i < 2 ^ 32 ∧ i ≠ 37 → rd (wr m .gl 37 v) c i = rd m c i := by
    rintro v c i (h | h)
    · exact rd_wr_col h ..
    · rw [rd_wr, ite_eq_right]; rintro ⟨_, e⟩; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, mem _⟩
  · exact L.trans' (fun c hc i => mem _ c i (.inl (by rintro rfl; revert hc; decide)))
      (fun i hi => mem _ .gl i (.inr (by revert i; decide))) fun i _ => ⟨mem _ _ _ (.inl (by decide)), mem _ _ _ (.inl (by decide))⟩
  · rw [rd_wr_same]; simp only [pointAt, Col.size, Nat.mul_add, Nat.add_zero, Nat.mul_one] at *; omega
  · simp only [R.set, Nat.reduceEqDiff, ite_true, ite_false]; omega
  · simp [R.set, pointAt]
  · simp [R.set, pointAt, Nat.mul_add, Nat.add_assoc]
  · simp only [pointAt, Nat.mul_add, Nat.mul_one, Nat.add_zero] at *; omega
  · simp [R.set, h0]

/-- The record of declaration `i` holds the number of its constant plus one. -/
def cellOf (M : Mem) (i : Nat) : Nat := (gdAt M i 1 + 1) % 2 ^ 32
def IsProof (M : Mem) (i : Nat) : Prop := (gdAt M i 0 = 3 ∨ gdAt M i 0 = 4) ∧ (rd M .ck (cellOf M i) = 1 ∨ rd M .ck (cellOf M i) = 5)

def IsOwn (M : Mem) (i : Nat) : Prop := 2 < gdAt M i 0 ∧ 2 ^ 31 ≤ gcAt M (gdAt M i 1) 6 ∧ rd M .ck (cellOf M i) ≠ 0

structure OwnOk (M m : Mem) (w : Nat → Tree) (m' : Mem) (i : Nat) : Prop where
  const : gdAt M i 1 < constCount M
  type : rd m .ct (cellOf M i) < rd m' .gl 37 ∧ Held m' (rd m .ct (cellOf M i)) (w (gcAt M (gdAt M i 1) 6 - 2 ^ 31))
  value : 4 < gdAt M i 0 → 2 ^ 31 ≤ gdAt M i 5 ∧ ∃ e, rd m .cp (cellOf M i) = e + 1 ∧ e < rd m' .gl 37 ∧ Held m' e (w (gdAt M i 5 - 2 ^ 31)) ∧
    ∀ j, ¬ (w (gdAt M i 5 - 2 ^ 31)).reads j

structure ProofsIn (M m : Mem) (p i : Nat) (w : Nat → Tree) (m' : Mem) : Prop where
  put : ∀ j, p ≤ j → j < i → IsProof M j → ∃ e, rd m' .cp (cellOf M j) = e + 1 ∧ e < rd m' .gl 37 ∧ Held m' e (w (gdAt M j 5))
  rest : ∀ r < 2 ^ 32, (∀ j, p ≤ j → j < i → IsProof M j → r ≠ cellOf M j) → rd m' .cp r = rd m .cp r
  own : ∀ j, p ≤ j → j < i → IsOwn M j → OwnOk M m w m' j
  names : ∀ a, rd m' .ci a = rd m .ci a ∨ ∃ j, p ≤ j ∧ j < i ∧ IsOwn M j ∧ a % 2 ^ 32 = gcAt M (gdAt M j 1) 0 ∧ rd m' .ci a = cellOf M j ∧
    rd m' .pr (cellOf M j) = 0
  proofs : ∀ i, rd m' .pr i = rd m .pr i ∨ rd m' .pr i = 0

structure Valued (M m : Mem) (p i : Nat) (w : Nat → Tree) (m' : Mem) : Prop extends ProofsIn M m p i w m' where
  mem : ∀ c, c ∉ [Col.cp, .ci, .pr] → ∀ i, rd m' c i = rd m c i

theorem Held.other {e : Nat} {t : Tree} (h : Held m e t) (hm : ∀ c, c ∉ [Col.cp, .ci, .pr] → ∀ i, rd m' c i = rd m c i) : Held m' e t := by
  refine h.move (.of (fun c hc => hm c (by revert c; decide)) fun i _ => hm _ (by decide) i) fun i _ =>
    ⟨⟨hm _ (by decide) _, hm _ (by decide) _⟩, fun _ j _ => ?_, fun _ j _ => ?_⟩
  · simp only [letCell, hm .nd (by decide)]; split <;> exact hm _ (by decide) _
  · simp only [projCell, hm .nd (by decide)]; split <;> exact hm _ (by decide) _

theorem OwnOk.other {m1 : Mem} {i : Nat} (h : OwnOk M m w m1 i) (hm : ∀ c, c ∉ [Col.cp, .ci, .pr] → ∀ i, rd m' c i = rd m1 c i) : OwnOk M m w m' i :=
  have t : rd m' .gl 37 = rd m1 .gl 37 := hm _ (by decide) _
  ⟨h.const, ⟨t ▸ h.type.1, h.type.2.other hm⟩, fun g => let ⟨a, e, b1, b0, b2, b3⟩ := h.value g; ⟨a, e, b1, t ▸ b0, b2.other hm, b3⟩⟩

theorem first_mono {p n : Nat} (h : ∀ i, p ≤ i → i < n → DeclWf M i) : ∀ {i j}, p ≤ i → i ≤ j → j ≤ n → gdAt M i 1 ≤ gdAt M j 1 := by
  intro i j hp hij hj
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h1 | h1
    · have := ih (by omega) (by omega); rw [(h j (by omega) (by omega)).next]; omega
    · rw [Nat.le_antisymm hij h1]

theorem cellOf_ne {p n : Nat} (h : ∀ i, p ≤ i → i < n → DeclWf M i) {i j : Nat} (hj : IsProof M j) (hp : p ≤ j) (hij : j < i) (hi : i < n) :
    cellOf M i ≠ cellOf M j := by
  have h1 := first_mono h (i := j + 1) (j := i) (by omega) hij (by omega)
  rw [(h j hp (by omega)).next, size, ite_eq_right (by rcases hj.1 with e | e <;> omega)] at h1
  have h2 : gdAt M i 1 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [cellOf]; omega

theorem same_count {m0' : Mem} {n0' : Nat} (N : Nodes m0 m l F n0 τ) (N' : Nodes m0' m' l' F n0' τ) : l' 31 = l 31 := by
  have a := fun v => (N.dense v).symm.trans (N'.dense v)
  have h1 := a (F + l 31); have h2 := a (F + l' 31); omega

theorem own_ok {k i : Nat} (N : Nodes m0 m l F n0 τ) (top : rd m .gl 37 = 2 ^ 30 + l 31) (h3 : l 3 = i) (hi : i < 2 ^ 32) (hgd : ∀ a, rd m .gd a = rd M .gd a)
    (hgc : ∀ a, rd m .gc a = rd M .gc a) (hgl : rd m .gl 145 = constCount M) (T : ∀ v, Cites M i v → τ.terms[v]? = some (w v)) (O : IsOwn M i) :
    Ends Pr k ownS (fun m' l' => (∀ y, y ≠ 42 → y ≠ 36 → l' y = l y) ∧ OwnOk M m w m i ∧
      m' = wr (wr m .ci (gcAt M (gdAt M i 1) 0) (gdAt M i 1 + 1)) .pr (gdAt M i 1 + 1) 0) m l := by
  obtain ⟨o1, o2, -⟩ := O
  have g1 : gdAt M i 1 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have g5 : gdAt M i 5 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have g6 : gcAt M (gdAt M i 1) 6 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have cell : ∀ {m1 : Mem} {l2 : Loc} {j}, (∀ a, rd m1 .gd a = rd M .gd a) → l2 3 = i → j < 8 → (declE j).eval m1 l2 = gdAt M i j := fun {m1 l2 j} e h hj => by
    simp only [declE, x, c, Exp.eval, h, e, gdAt]
    rw [Nat.mod_eq_of_lt (a := i * 2 ^ 3) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have row : ∀ {m1 : Mem} {l2 : Loc}, (∀ a, rd m1 .gd a = rd M .gd a) → l2 3 = i → recE.eval m1 l2 = gdAt M i 1 + 1 := fun {m1 l2} e h => by
    simp only [recE, Exp.eval, cell e h (show 1 < 8 by decide), c]; omega
  have type : ∀ {l2 : Loc}, l2 3 = i → typeE.eval m l2 = gcAt M (gdAt M i 1) 6 := fun {l2} h => by
    simp only [typeE, Exp.eval, cell hgd h (show 1 < 8 by decide), c, hgc, gcAt]; congr 1; omega
  have at_row : ∀ d, rd m d (gdAt M i 1 + 1) = rd m d (cellOf M i) := fun d => by simp only [rd, cellOf, Nat.mod_mod]
  have fin : ∀ {l2 : Loc}, (∀ y, y ≠ 42 → y ≠ 36 → l2 y = l y) → OwnOk M m w m i →
      Ends Pr k (.store .ci (.load .gc (.shl 4 (declE 1))) recE ;; .store .pr recE (c 0)) (fun m' l' => (∀ y, y ≠ 42 → y ≠ 36 → l' y = l y) ∧ OwnOk M m w m i ∧
        m' = wr (wr m .ci (gcAt M (gdAt M i 1) 0) (gdAt M i 1 + 1)) .pr (gdAt M i 1 + 1) 0) m l2 := fun {l2} hl hO => by
    have h3 : l2 3 = i := (hl 3 (by decide) (by decide)).trans h3
    refine wp_seq (wp_store (wp_store ⟨hl, hO, ?_⟩))
    have e1 : (Exp.load .gc (.shl 4 (declE 1))).eval m l2 = gcAt M (gdAt M i 1) 0 := by
      simp only [Exp.eval, cell hgd h3 (show 1 < 8 by decide), hgc, gcAt]; congr 1; omega
    rw [e1, row hgd h3, row (fun a => (rd_wr_col (by decide) ..).trans (hgd a)) h3]; rfl
  refine wp_seq (wp_need fun q1 => ?_)
  have hc : gdAt M i 1 < constCount M := by
    have q1 : ¬ rd m .gl 145 < recE.eval m l := q1
    rw [row hgd h3, hgl] at q1; omega
  have e6 : (Exp.sub typeE (c (2 ^ 31))).eval m l = gcAt M (gdAt M i 1) 6 - 2 ^ 31 := by
    simp only [Exp.eval, type h3, c]; omega
  refine wp_seq (child_ok N (by rw [e6]; omega) (by decide) fun l1 a1 lt1 t ht H => wp_seq (wp_need fun q2 => ?_))
  rw [e6, T _ (.inr (.inl ⟨o1, by omega⟩))] at ht; cases ht
  have b1 : l1 3 = i := (a1 3 (by decide) (by decide)).trans h3
  have q2 : rd m .ct (recE.eval m l1) = l1 36 := q2
  rw [row hgd b1, at_row] at q2
  rw [← q2] at H lt1
  rw [← top] at lt1
  refine wp_seq (wp_ite (fun g => ?_) fun g => wp_skip (fin a1 ⟨hc, ⟨lt1, H⟩, fun g' => absurd ?_ g⟩))
  · have g : 4 < (declE 0).eval m l1 := g
    rw [cell hgd b1 (by decide)] at g
    refine wp_seq (wp_need fun q3 => ?_)
    have q3 : ¬ (declE 5).eval m l1 < 2 ^ 31 := q3
    rw [cell hgd b1 (by decide)] at q3
    have e5 : (Exp.sub (declE 5) (c (2 ^ 31))).eval m l1 = gdAt M i 5 - 2 ^ 31 := by
      simp only [Exp.eval, cell hgd b1 (show 5 < 8 by decide), c]; omega
    refine wp_seq (child_ok (N.frame (fun _ _ _ => rfl) ⟨a1 _ (by decide) (by decide), a1 _ (by decide) (by decide), a1 _ (by decide) (by decide)⟩)
      (by rw [e5]; omega) (by decide) fun l2 a2 lt2 t ht H2 => wp_need fun ⟨q4, q5⟩ => ?_)
    rw [e5, T _ (.inr (.inr ⟨g, by omega⟩))] at ht; cases ht
    have a3 : ∀ y, y ≠ 42 → y ≠ 36 → l2 y = l y := fun y h1 h2 => (a2 y h1 h2).trans (a1 y h1 h2)
    have b2 : l2 3 = i := (a3 3 (by decide) (by decide)).trans h3
    have lt := H2.lt
    have q4 : rd m .cp (recE.eval m l2) = (l2 36 + 1) % 2 ^ 64 := q4
    rw [row hgd b2, at_row, Nat.mod_eq_of_lt (by omega)] at q4
    exact fin a3 ⟨hc, ⟨lt1, H⟩, fun _ => ⟨by omega, _, q4, by rw [top, ← a1 31 (by decide) (by decide)]; exact lt2, H2, H2.reps.tree ▸ H2.reps.wf.closed q5⟩⟩
  · show 4 < (declE 0).eval m l1
    rw [cell hgd b1 (by decide)]; exact g'

theorem values_ok (N : Nodes m0 m l F n0 τ) (top : rd m .gl 37 = 2 ^ 30 + l 31) (hgd : ∀ i, rd m .gd i = rd M .gd i) (hgc : ∀ i, rd m .gc i = rd M .gc i)
    (hgl : rd m .gl 145 = constCount M) (hpt : ∀ i, rd m .pt i = rd M .pt i)
    (hck : ∀ i, rd m .ck i = rd M .ck i) (h0 : l 0 = a) (ha : a < 2 ^ 32) (hq : l 23 = q.decl) (hq' : q.decl < 2 ^ 32) (D : ∀ k < q.decl, DeclWf M (rowAt M k))
    (T : ∀ k < q.decl, ∀ v, Cites M (rowAt M k) v → τ.terms[v]? = some (w v)) :
    Ends Pr n values (fun m' _ => Valued M m (pointAt M a).decl q.decl w m' ∧ Placed M (pointAt M a).decl q.decl) m l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun le => ?_)))))
  have h2 : (Exp.mul (x 0) (c 5)).eval m l = 5 * a := by simp only [Exp.eval, x, c, h0]; omega
  rw [h2] at le ⊢
  replace h2 : set l 2 (5 * a) 2 = 5 * a := set_same
  replace N : Nodes m0 m (set l 2 (5 * a)) F n0 τ := N.frame (fun _ _ _ => rfl) ⟨set_ne (by decide), set_ne (by decide), set_ne (by decide)⟩
  replace top : rd m .gl 37 = 2 ^ 30 + set l 2 (5 * a) 31 := top.trans (congrArg _ (set_ne (by decide)).symm)
  replace hq : set l 2 (5 * a) 23 = q.decl := (set_ne (by decide)).trans hq
  clear h0
  generalize set l 2 (5 * a) = l at *
  have e3 : (ptE 4).eval m l = (pointAt M a).decl := by
    simp only [ptE, x, c, Exp.eval, h2, hpt, pointAt]; rw [Nat.mod_eq_of_lt (by omega)]
  rw [e3] at le ⊢
  replace le : (pointAt M a).decl ≤ q.decl := Nat.not_lt.mp (by simpa only [Cnd.holds, Exp.eval, x, set_same, set_ne (show 23 ≠ 3 by decide), hq] using le)
  generalize (pointAt M a).decl = p at *
  have cl : ∀ j, cellOf M j < 2 ^ 32 := fun j => Nat.mod_lt _ (by decide)
  refine wp_loop (fun m1 l1 => ∃ i, l1 3 = i ∧ l1 23 = q.decl ∧ p ≤ i ∧ i ≤ q.decl ∧ Nodes m0 m1 l1 F n0 τ ∧ Valued M m p i w m1 ∧
      ∀ j, p ≤ j → j < i → lineAt M j < q.decl ∧ rowAt M (lineAt M j) = j)
    ⟨p, set_same, (set_ne (by decide)).trans hq, Nat.le_refl p, le,
      N.frame (fun _ _ _ => rfl) ⟨set_ne (by decide), set_ne (by decide), set_ne (by decide)⟩,
      ⟨⟨fun j h1 h2 => absurd h1 (by omega), fun _ _ _ => rfl, fun j h1 h2 => absurd h1 (by omega), fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ _ => rfl⟩, fun j h1 h2 => absurd h1 (by omega)⟩ ?_ ?_
  · rintro k - m1 l1 ⟨i, a3, a23, hp, hi, N1, V, B⟩ hc
    have hc : i < q.decl := by simpa only [Cnd.holds, Exp.eval, x, a3, a23] using hc
    have cell : ∀ {m2 : Mem} {l2 : Loc} {j}, (∀ c, c ∉ [Col.cp, .ci, .pr] → ∀ i, rd m2 c i = rd m c i) → l2 3 = i → j < 8 → (declE j).eval m2 l2 = gdAt M i j :=
      fun {m2 l2 j} e h hj => by
      simp only [declE, x, c, Exp.eval, h, e .gd (by decide), hgd, gdAt]
      rw [Nat.mod_eq_of_lt (a := i * 2 ^ 3) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have g1 : gdAt M i 1 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have ck : ∀ {m2 : Mem} {l2 : Loc}, (∀ c, c ∉ [Col.cp, .ci, .pr] → ∀ i, rd m2 c i = rd m c i) → l2 3 = i → ckE.eval m2 l2 = rd M .ck (cellOf M i) := fun {m2 l2} e h => by
      simp only [ckE, Exp.eval, cell e h (show 1 < 8 by decide), c, e .ck (by decide), hck, cellOf]
      rw [Nat.mod_eq_of_lt (by omega)]; simp only [rd, Nat.mod_mod]
    refine wp_seq (wp_need fun ⟨r1, r2⟩ => ?_)
    replace B : ∀ j, p ≤ j → j < i + 1 → lineAt M j < q.decl ∧ rowAt M (lineAt M j) = j := fun j h1 h2 => by
      by_cases e : j = i
      · subst e
        have g7 : gdAt M j 7 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        have e7 : lineE.eval m1 l1 = lineAt M j := by simp only [lineE, Exp.eval, cell V.mem a3 (show 7 < 8 by decide), lineAt, Nat.pow_one]
        have r1 : lineE.eval m1 l1 < l1 23 := r1
        have r2 : rd m1 .gd ((lineE.eval m1 l1 * 2 ^ 3 % 2 ^ 64 + 6) % 2 ^ 64) = l1 3 := r2
        rw [e7] at r1 r2; rw [a23] at r1; rw [a3, V.mem _ (by decide), hgd] at r2
        refine ⟨r1, .trans ?_ r2⟩
        rw [rowAt, gdAt]; congr 1; unfold lineAt at *; omega
      · exact B j h1 (by omega)
    replace D : ∀ j, p ≤ j → j < i + 1 → DeclWf M j := fun j h1 h2 => (B j h1 h2).2 ▸ D _ (B j h1 h2).1
    replace T := T _ (B i hp (Nat.lt_succ_self i)).1
    rw [(B i hp (Nat.lt_succ_self i)).2] at T
    refine wp_seq (wp_mono (Q' := fun m2 l2 => l2 3 = i ∧ l2 23 = q.decl ∧ Nodes m0 m2 l2 F n0 τ ∧ (∀ c, c ≠ .cp → ∀ i, rd m2 c i = rd m1 c i) ∧
      (IsProof M i → ∃ e, rd m2 .cp (cellOf M i) = e + 1 ∧ e < rd m2 .gl 37 ∧ Held m2 e (w (gdAt M i 5))) ∧
      ∀ s < 2 ^ 32, (IsProof M i → s ≠ cellOf M i) → rd m2 .cp s = rd m1 .cp s) (wp_ite (fun hk => ?_) fun hk => wp_skip ?_) ?_)
    · have hk : IsProof M i := by
        unfold IsProof; simpa only [isProofE, Cnd.holds, ck V.mem a3, cell V.mem a3 (show 0 < 8 by decide), c, Exp.eval] using hk
      have e5 : (declE 5).eval m1 l1 = gdAt M i 5 := cell V.mem a3 (by decide)
      refine wp_seq (child_ok N1 (by rw [e5]; exact Nat.mod_lt _ (by decide)) (by decide) fun l2 o hlt t ht H => ?_)
      rw [e5, T _ (.inl ⟨hk.1, rfl⟩)] at ht; cases ht
      refine wp_store ?_
      have b3 : l2 3 = i := (o 3 (by decide) (by decide)).trans a3
      have lt := H.lt
      have hr : (Exp.add (declE 1) (c 1)).eval m1 l2 % 2 ^ 32 = cellOf M i := by
        simp only [Exp.eval, cell V.mem b3 (show 1 < 8 by decide), c, cellOf]; omega
      have hv : (Exp.add (x 36) (c 1)).eval m1 l2 = l2 36 + 1 := by simp only [Exp.eval, x, c]; omega
      rw [hv]
      generalize (Exp.add (declE 1) (c 1)).eval m1 l2 = r at hr
      have other : ∀ c, c ≠ .cp → ∀ i, rd (wr m1 .cp r (l2 36 + 1)) c i = rd m1 c i := fun c hc i => rd_wr_col hc ..
      have at_cp : ∀ s < 2 ^ 32, rd (wr m1 .cp r (l2 36 + 1)) .cp s = if s = cellOf M i then l2 36 + 1 else rd m1 .cp s := fun s hs => by
        rw [rd_wr, Nat.mod_eq_of_lt hs, hr]; simp only [true_and]; split
        · exact Nat.mod_eq_of_lt (by simp only [Col.size]; omega)
        · rfl
      exact ⟨b3, (o 23 (by decide) (by decide)).trans a23, N1.frame_cp (fun c i _ h => other c (by rintro rfl; exact h (by decide)) i)
        ⟨o _ (by decide) (by decide), o _ (by decide) (by decide), o _ (by decide) (by decide)⟩, other,
        fun _ => ⟨l2 36, by rw [at_cp _ (cl _), ite_eq_left rfl], by
          rw [other _ (by decide), V.mem _ (by decide), top, ← same_count N N1]; exact hlt, H.other fun c hc => other c (by rintro rfl; exact hc (by decide))⟩,
        fun s hs h => by rw [at_cp s hs, ite_eq_right (h hk)]⟩
    · have hk : ¬ IsProof M i := by
        unfold IsProof; simpa only [isProofE, Cnd.holds, ck V.mem a3, cell V.mem a3 (show 0 < 8 by decide), c, Exp.eval] using hk
      exact ⟨a3, a23, N1, fun _ _ _ => rfl, fun h => absurd h hk, fun _ _ _ => rfl⟩
    rintro m2 l2 ⟨a3, a23, N2, other, new, same⟩
    have o' : ∀ c, c ∉ [Col.cp, .ci, .pr] → ∀ i, rd m2 c i = rd m1 c i := fun c hc => other c (by rintro rfl; exact hc (by decide))
    have mem : ∀ c, c ∉ [Col.cp, .ci, .pr] → ∀ i, rd m2 c i = rd m c i := fun c hc i => (o' c hc i).trans (V.mem c hc i)
    have b1 : ∀ {j}, j < i + 1 → j < i ∨ j = i := fun h => Nat.lt_succ_iff_lt_or_eq.mp h
    have put : ∀ j, p ≤ j → j < i + 1 → IsProof M j → ∃ e, rd m2 .cp (cellOf M j) = e + 1 ∧ e < rd m2 .gl 37 ∧ Held m2 e (w (gdAt M j 5)) := fun j h1 h2 hj => by
      rcases b1 h2 with h2 | rfl
      · obtain ⟨e', q1, q3, q2⟩ := V.put j h1 h2 hj
        exact ⟨e', by rw [same _ (cl _) fun _ => (cellOf_ne D hj h1 h2 (Nat.lt_succ_self i)).symm]; exact q1, by rw [o' _ (by decide)]; exact q3, q2.other o'⟩
      · exact new hj
    have rest : ∀ r < 2 ^ 32, (∀ j, p ≤ j → j < i + 1 → IsProof M j → r ≠ cellOf M j) → rd m2 .cp r = rd m .cp r := fun s hs h =>
      (same s hs (h i hp (Nat.lt_succ_self i))).trans (V.rest s hs fun j h1 h2 => h j h1 (by omega))
    have step : ∀ {m3 l3}, l3 3 = i → l3 23 = q.decl → Nodes m0 m3 l3 F n0 τ → Valued M m p (i + 1) w m3 →
        Ends Pr k (.set 3 (.add (x 3) (c 1))) (fun m1 l1 => ∃ i, l1 3 = i ∧ l1 23 = q.decl ∧ p ≤ i ∧ i ≤ q.decl ∧
          Nodes m0 m1 l1 F n0 τ ∧ Valued M m p i w m1 ∧ ∀ j, p ≤ j → j < i → lineAt M j < q.decl ∧ rowAt M (lineAt M j) = j) m3 l3 := fun {m3 l3} h1 h2 N3 V3 => by
      refine wp_set ⟨i + 1, ?_, (set_ne (by decide)).trans h2, by omega, hc,
        N3.frame (fun _ _ _ => rfl) ⟨set_ne (by decide), set_ne (by decide), set_ne (by decide)⟩, V3, B⟩
      rw [set_same]; simp only [Exp.eval, x, c, h1]; omega
    have isOwn : isOwnE.holds m2 l2 ↔ IsOwn M i := by
      have t : typeE.eval m2 l2 = gcAt M (gdAt M i 1) 6 := by
        simp only [typeE, Exp.eval, cell mem a3 (show 1 < 8 by decide), c, mem .gc (by decide), hgc, gcAt]; congr 1; omega
      show 2 < (declE 0).eval m2 l2 ∧ ¬ typeE.eval m2 l2 < 2 ^ 31 ∧ ¬ ckE.eval m2 l2 = 0 ↔ _
      rw [ck mem a3, cell mem a3 (by decide), t, Nat.not_lt]; rfl
    refine wp_seq (wp_ite (fun hk => ?_) fun hk => wp_skip ?_)
    · have hk := isOwn.mp hk
      refine wp_mono (own_ok (M := M) (w := w) N2 (by rw [mem _ (by decide), top, ← same_count N N2]) a3 (by omega) (fun a => (mem _ (by decide) a).trans (hgd a)) (fun a => (mem _ (by decide) a).trans (hgc a))
        ((mem _ (by decide) _).trans hgl) T hk) ?_
      rintro m3 l3 ⟨o, O, rfl⟩
      generalize h3 : wr (wr m2 .ci (gcAt M (gdAt M i 1) 0) (gdAt M i 1 + 1)) .pr (gdAt M i 1 + 1) 0 = m3
      have u : ∀ c, c ≠ .ci → c ≠ .pr → ∀ i, rd m3 c i = rd m2 c i := fun c h1 h2 i => by rw [← h3, rd_wr_col h2, rd_wr_col h1]
      have u' : ∀ c, c ∉ [Col.cp, .ci, .pr] → ∀ i, rd m3 c i = rd m2 c i := fun c hc => u c (by rintro rfl; exact hc (by decide)) (by rintro rfl; exact hc (by decide))
      have pr : ∀ i, rd m3 .pr i = rd m2 .pr i ∨ rd m3 .pr i = 0 := fun y => by
        rw [← h3, rd_wr]; split
        · exact .inr rfl
        · exact .inl (rd_wr_col (by decide) ..)
      have O' : OwnOk M m w m3 i := by
        refine OwnOk.other ⟨O.const, ?_, fun g => ?_⟩ u'
        · rw [← mem .ct (by decide)]; exact O.type
        · obtain ⟨v1, e, v2, v3⟩ := O.value g
          refine ⟨v1, e, ?_, v3⟩
          rw [← v2]
          have np : ∀ j, IsProof M j → j = i → False := fun j h e => by subst e; have := h.1; omega
          exact ((same _ (cl _) fun h => (np i h rfl).elim).trans (V.rest _ (cl _) fun j h1 h2 h => cellOf_ne D h h1 h2 (Nat.lt_succ_self i))).symm
      refine step ((o 3 (by decide) (by decide)).trans a3) ((o 23 (by decide) (by decide)).trans a23)
        (N2.frame_cp (fun c i _ h => u' c h i) ⟨o _ (by decide) (by decide), o _ (by decide) (by decide), o _ (by decide) (by decide)⟩)
        ⟨⟨fun j h1 h2 h => ?_, fun s hs h => (u _ (by decide) (by decide) s).trans (rest s hs h), fun j h1 h2 h => ?_, fun a => ?_, fun y => ?_⟩,
          fun c hc i => (u' c hc i).trans (mem c hc i)⟩
      · obtain ⟨e, q1, q3, q2⟩ := put j h1 h2 h
        exact ⟨e, (u _ (by decide) (by decide) _).trans q1, by rw [u _ (by decide) (by decide)]; exact q3, q2.other u'⟩
      · rcases b1 h2 with h2 | rfl
        · exact ((V.own j h1 h2 h).other o').other u'
        · exact O'
      · by_cases e : a % 2 ^ 32 = gcAt M (gdAt M i 1) 0
        · have g0 : gcAt M (gdAt M i 1) 0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
          refine .inr ⟨i, hp, Nat.lt_succ_self i, hk, e, ?_, ?_⟩
          · rw [← h3, rd_wr_col (by decide), rd_wr, ite_eq_left ⟨rfl, by omega⟩]; rfl
          · rw [← h3, rd_wr, ite_eq_left ⟨rfl, by simp only [cellOf, Nat.mod_mod]⟩]; rfl
        · have e' : rd m3 .ci a = rd m1 .ci a := by
            rw [← h3, rd_wr_col (by decide), rd_wr, ite_eq_right (fun h => e (h.2.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))))]
            exact other _ (by decide) a
          rw [e']
          exact (V.names a).imp id fun ⟨j, h1, h2, h3', h4, h5, h6⟩ => ⟨j, h1, by omega, h3', h4, h5,
            (pr _).elim (fun z => z.trans ((other _ (by decide) _).trans h6)) id⟩
      · exact (pr y).elim (fun z => (V.proofs y).imp (fun z' => z.trans ((other _ (by decide) _).trans z')) fun z' => z.trans ((other _ (by decide) _).trans z')) .inr
    · have hk : ¬ IsOwn M i := fun h => hk (isOwn.mpr h)
      refine step a3 a23 N2 ⟨⟨put, rest, fun j h1 h2 h => ?_, fun a => ?_, fun y => ?_⟩, mem⟩
      · rcases b1 h2 with h2 | rfl
        · exact (V.own j h1 h2 h).other o'
        · exact absurd h hk
      · rw [other _ (by decide)]
        exact (V.names a).imp id fun ⟨j, h1, h2, h3', h4, h5, h6⟩ => ⟨j, h1, by omega, h3', h4, h5, (other _ (by decide) _).trans h6⟩
      · rw [other _ (by decide)]; exact V.proofs y
  · rintro m1 l1 ⟨i, a3, a23, hp, hi, N1, V, B⟩ hc
    have hc : ¬ i < q.decl := by simpa only [Cnd.holds, Exp.eval, x, a3, a23] using hc
    obtain rfl : i = q.decl := by omega
    exact ⟨V, hp, B⟩

structure PointsOk (M : Mem) : Prop where
  first : pointAt M 0 = ⟨0, 0, 1, 1, 0⟩
  last : namesTo M (pointAt M (rd M .cu 0)).name = lastName M + 1 ∧ (pointAt M (rd M .cu 0)).level = levelCount M ∧
    (pointAt M (rd M .cu 0)).decl = declCount M ∧ (pointAt M (rd M .cu 0)).frozen = rd M .gl 36

structure Front (M : Mem) (a : Nat) (t : List Char) : Prop where
  first : a = 0 → PointsOk M ∧ Tables M ∧ ∃ h H, t = h ++ ['\n'] ∧ Header M h H
  later : a ≠ 0 → t = []

theorem Start.frame (S : Start M p q m l) (hm : ∀ c i, c ≠ .dg → rd m' c i = rd m c i) (hl : ∀ y, 20 < y → y < 40 → l' y = l y) :
    Start M p q m' l' := by
  obtain ⟨S1, S2, S3, S4, S5⟩ := S
  refine ⟨S1.trans' (fun c hc i => hm c i (by rintro rfl; revert hc; decide)) (fun i _ => hm _ _ (by decide))
    (fun i _ => ⟨hm _ _ (by decide), hm _ _ (by decide)⟩), (hm _ _ (by decide)).trans S2, ?_, ?_, ?_⟩
  · rw [hl 34 (by decide) (by decide)]; exact S3
  · rw [hl 30 (by decide) (by decide), hl 31 (by decide) (by decide), hl 32 (by decide) (by decide), hl 33 (by decide) (by decide),
      hl 26 (by decide) (by decide), hl 25 (by decide) (by decide)]; exact S4
  · rw [hl 28 (by decide) (by decide), hl 29 (by decide) (by decide), hl 27 (by decide) (by decide), hl 24 (by decide) (by decide),
      hl 23 (by decide) (by decide)]; exact S5

theorem front_ok [Procs Pr] (S : Start M (pointAt M a) q m l) (h0 : l 0 = a) (h40 : l 40 = 0) (hp : ∀ i, rd m .pt i = rd M .pt i)
    (hcu : rd m .cu 0 = rd M .cu 0) (hr : rd M .cu 0 ≤ 16382) :
    Ends Pr n (.ite (.eq (x 0) (c 0)) (points ;; tables ;; header) .skip) (fun m' l' => ∃ t, Front M a t ∧ Has m 0 t ∧
      l' 40 = (bytes t).length ∧ (∀ c i, c ≠ .dg → rd m' c i = rd m c i) ∧ ∀ y, y ≠ 2 → y < 40 → l' y = l y) m l := by
  refine wp_ite (fun g => ?_) fun g => wp_skip ⟨[], ⟨fun e => absurd (h0.trans e) g, fun _ => rfl⟩, trivial, h40, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have g : a = 0 := h0.symm.trans g
  subst g
  obtain ⟨b1, -, b2, b3, b4, b5⟩ := S.first
  have K := S.like
  refine wp_seq (wp_seq (wp_need fun ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5⟩ => wp_seq (wp_set (wp_need fun ⟨⟨k1, k2⟩, k3, k4⟩ => ?_))))
  have e : (Exp.mul (.load .cu (c 0)) (c 5)).eval m l = 5 * rd M .cu 0 := by
    show rd m .cu 0 * 5 % 2 ^ 64 = _; rw [hcu]; omega
  have pt : ∀ j, j < 5 → (ptE j).eval m (set l 2 (5 * rd M .cu 0)) = rd M .pt (5 * rd M .cu 0 + j) := fun j hj => by
    simp only [ptE, x, c, Exp.eval, set_same, hp]; rw [Nat.mod_eq_of_lt (by omega)]
  simp only [Cnd.holds] at g1 g2 g3 g4 g5 k1 k2 k3 k4
  rw [e, pt _ (by decide)] at k1 k3 k4
  rw [e, nameTo_eval (pt 2 (by decide)) (rd_lt M .pt _)] at k2
  refine wp_seq (wp_mono tables_ok ?_)
  rintro _ _ ⟨e1, e2, T⟩
  obtain rfl := e1.symm; obtain rfl := e2.symm
  have T : Tables M := by
    obtain ⟨t1, t2, t3, t4, t5⟩ := T
    simp only [gdAt, lastName, constCount, declCount, levelCount, K.kept .nm (by decide), K.kept .gd (by decide),
      K.gl 144 (by decide), K.gl 145 (by decide), K.gl 146 (by decide), K.gl 35 (by decide), (K.nameAt _).2, K.namesTo] at t1 t2 t3 t4 t5
    exact ⟨t1, t2, t3, t4, t5⟩
  have small := T.small.1
  have P : PointsOk M := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have ext : ∀ p : Point, p.node = 0 → p.frozen = 0 → p.name = 1 → p.level = 1 → p.decl = 0 → p = ⟨0, 0, 1, 1, 0⟩ := by
        rintro ⟨⟩ rfl rfl rfl rfl rfl; rfl
      exact ext _ (b1.symm.trans g1) (b2.symm.trans g2) (b3.symm.trans g3) (b4.symm.trans g4) (b5.symm.trans g5)
    · refine ((K.namesTo _).symm.trans (show namesTo m (pointAt M (rd M .cu 0)).name = _ from k2)).trans ?_
      show (rd m .gl 144 + 1) % 2 ^ 64 = _
      rw [K.gl 144 (by decide)]; exact Nat.mod_eq_of_lt (by unfold lastName at small; omega)
    · exact k3.trans (K.gl 35 (by decide))
    · exact k4.trans (K.gl 146 (by decide))
    · exact k1.trans (K.gl 36 (by decide))
  refine wp_mono (header_ok (by rw [set_ne (by decide), h40]; decide)) ?_
  rintro m2 l2 ⟨h, H, q1, q2, ⟨q3, q4, v, q5, q6⟩, q7, q8⟩
  have z : set l 2 ((Exp.mul (.load .cu (c 0)) (c 5)).eval m l) 40 = 0 := (set_ne (by decide)).trans h40
  rw [z] at q1 q2
  exact ⟨_, ⟨fun _ => ⟨P, T, h, H, rfl, q3, q4, v, (K.gl 147 (by decide)).symm.trans q5, q6⟩, fun e => absurd rfl e⟩, q1, by omega, q7,
    fun y h1 h2 => (q8 y h2).trans (set_ne h1)⟩

theorem wp_all {α : Sort _} {Q : α → Mem → Loc → Prop} {s : Stmt} (h : ∀ x, Ends Pr n s (Q x) m l) :
    Ends Pr n s (fun m' l' => ∀ x, Q x m' l') m l := by
  unfold Ends wp at *
  cases e : s.exec Pr n m l with
  | go m' l' => intro x; have := h x; rwa [e] at this
  | stop | none => trivial

theorem wp_apart {cs : List Col} {gs : List Nat} {Q : Mem → Loc → Prop} {s : Stmt} {S : List Fn} (h : Ends Pr n s Q m l) (hS : Spares Pr S cs gs)
    (h1 : s.spares cs gs = true) (h2 : ∀ g ∈ s.calls, g ∈ S) : Ends Pr n s (fun m' l' => Q m' l' ∧ Apart cs gs m m') m l := by
  have a := spares_exec hS n s h1 h2 m l
  unfold Ends wp at *
  cases e : s.exec Pr n m l with
  | go m' l' => rw [e] at h a; exact ⟨h, a m' rfl⟩
  | stop | none => trivial

structure RunLeft (M m : Mem) (a : Nat) (m' : Mem) (τ : State) : Prop where
  cols : ∀ c, c ∉ .tx :: .wm :: written → c ≠ .gl → ∀ i, rd m' c i = rd m c i
  gl : ∀ i < 2 ^ 32, i ∉ runGls → rd m' .gl i = rd m .gl i
  none : rd m' .gl 160 = 0 ∧ rd m' .gl 161 = 0
  placed : Placed M (pointAt M a).decl (pointAt M (a + 1)).decl
  proofs : ∃ w, (∀ k < (pointAt M (a + 1)).decl, ∀ v, Cites M (rowAt M k) v → τ.terms[v]? = some (w v)) ∧
    ProofsIn M m (pointAt M a).decl (pointAt M (a + 1)).decl w m'

theorem cp_like (L : Like M m) (hm : ∀ c, c ∉ [Col.cp, .ci, .pr] → ∀ i, rd m' c i = rd m c i) : Like M m' :=
  L.trans' (fun c hc => hm c (by revert c; decide)) (fun i _ => hm _ (by decide) i)
    fun i _ => ⟨hm _ (by decide) i, hm _ (by decide) i⟩

theorem RunRead.other {s : List Char} {σ : State} (R : RunRead M p q s σ τ m) (hm : ∀ c, c ∉ [Col.cp, .ci, .pr] → ∀ i, rd m' c i = rd m c i) :
    RunRead M p q s σ τ m' :=
  ⟨R.cut, R.read, R.agree, cp_like R.like hm, fun e h1 h2 h3 => by
    rw [hm _ (by decide)] at h1 h3
    obtain ⟨t, h⟩ := R.rest e h1 h2 h3; exact ⟨t, h.other hm⟩, fun j h => by
    rw [hm _ (by decide)] at h ⊢
    exact R.rows j h, fun v h1 h2 => by
    obtain ⟨t, h, o⟩ := R.own v h1 h2
    refine ⟨t, h, ?_, ?_⟩
    · rw [hm _ (by decide)]; exact o.held.other hm
    · rw [hm _ (by decide)]; exact o.id⟩

def partCols : List Col := [.nd, .mk, .wt, .jw, .rn, .dg, .tx, .wm, .gl]

def saved (p : Point) (m : Mem) : Loc := fun y => if y = 30 then p.node else if y = 31 then rd m .wm 0 else if y = 32 then rd m .wm 1 else
  if y = 33 then rd m .wm 2 else if y = 26 then rd m .wm 3 else rd m .wm 4

structure Midway (M m : Mem) (a o : Nat) (s : List Char) (σ τ : State) (m' : Mem) : Prop where
  cut : ∀ t, lines (s ++ t) = lines s ++ lines t
  read : ReadsBy (cells M) σ (lines s) τ
  good : ∃ m0, Good M m0 (pointAt M a).node (pointAt M a).frozen τ m' (saved (pointAt M a) m')
  place : rd m' .wm 5 = o
  count : rd m' .gl 37 = 2 ^ 30 + ((pointAt M (a + 1)).node - (pointAt M a).node)
  cols : ∀ c, c ∉ partCols → ∀ i, rd m' c i = rd m c i
  gl : ∀ i < 2 ^ 32, i ∉ runGls → rd m' .gl i = rd m .gl i
  none : rd m' .gl 160 = 0 ∧ rd m' .gl 161 = 0

theorem keep_ok {j y : Nat} (hj : j < 2 ^ 32) :
    Ends Pr n (keep j y) (fun m' l' => l = l' ∧ rd m' .wm j = l y ∧ (∀ i < 2 ^ 32, i ≠ j → rd m' .wm i = rd m .wm i) ∧ ∀ c, c ≠ .wm → ∀ i, rd m' c i = rd m c i) m l :=
  wp_seq (wp_store (wp_need fun h => ⟨rfl, h, fun i hi hn => by
    rw [rd_wr, ite_eq_right]; rintro ⟨-, e⟩; exact hn (by simpa only [c, Exp.eval, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using e),
    fun _ hc _ => rd_wr_col hc ..⟩))

theorem save_ok {p : Point} (h30 : l 30 = p.node) : Ends Pr n save (fun m' l' => l = l' ∧ (∀ y ∈ [30, 31, 32, 33, 26, 25], saved p m' y = l y) ∧ rd m' .wm 5 = l 40 ∧
    ∀ c, c ≠ .wm → ∀ i, rd m' c i = rd m c i) m l := by
  refine wp_seq (wp_mono (keep_ok (by decide)) ?_); rintro m1 _ ⟨rfl, a0, b0, c0⟩
  refine wp_seq (wp_mono (keep_ok (by decide)) ?_); rintro m2 _ ⟨rfl, a1, b1, c1⟩
  refine wp_seq (wp_mono (keep_ok (by decide)) ?_); rintro m3 _ ⟨rfl, a2, b2, c2⟩
  refine wp_seq (wp_mono (keep_ok (by decide)) ?_); rintro m4 _ ⟨rfl, a3, b3, c3⟩
  refine wp_seq (wp_mono (keep_ok (by decide)) ?_); rintro m5 _ ⟨rfl, a4, b4, c4⟩
  refine wp_mono (keep_ok (by decide)) ?_; rintro m6 _ ⟨rfl, a5, b5, c5⟩
  refine ⟨rfl, ?_, a5, fun c h i => (c5 c h i).trans <| (c4 c h i).trans ((c3 c h i).trans ((c2 c h i).trans ((c1 c h i).trans (c0 c h i))))⟩
  have e0 : rd m6 .wm 0 = l 31 := by rw [b5 0 (by decide) (by decide), b4 0 (by decide) (by decide), b3 0 (by decide) (by decide), b2 0 (by decide) (by decide), b1 0 (by decide) (by decide), a0]
  have e1 : rd m6 .wm 1 = l 32 := by rw [b5 1 (by decide) (by decide), b4 1 (by decide) (by decide), b3 1 (by decide) (by decide), b2 1 (by decide) (by decide), a1]
  have e2 : rd m6 .wm 2 = l 33 := by rw [b5 2 (by decide) (by decide), b4 2 (by decide) (by decide), b3 2 (by decide) (by decide), a2]
  have e3 : rd m6 .wm 3 = l 26 := by rw [b5 3 (by decide) (by decide), b4 3 (by decide) (by decide), a3]
  have e4 : rd m6 .wm 4 = l 25 := by rw [b5 4 (by decide) (by decide), a4]
  simp [saved, h30, e0, e1, e2, e3, e4]

theorem load_ok {p : Point} (h30 : l 30 = p.node) : Ends Pr n load (fun m' l' => m = m' ∧ (∀ y ∈ [30, 31, 32, 33, 26, 25], l' y = saved p m y) ∧ l' 40 = rd m .wm 5 ∧
    ∀ y, y ∉ [31, 32, 33, 26, 25, 40] → l' y = l y) m l := by
  iterate 5 refine wp_seq (wp_set ?_)
  refine wp_set ⟨rfl, by simp [saved, R.set, c, Exp.eval, h30], set_same, fun y hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  simp [R.set, hy]

variable {m₁ : Mem} {s : List Char} {σ : State}

theorem Midway.enter [Procs Pr] {o : Nat} (H : Midway M m a o s σ τ m₁) (hT : ∀ c, c ≠ .tx → ∀ i, rd m' c i = rd m₁ c i) (hp : ∀ i, rd m .pt i = rd M .pt i) (h0 : l 0 = a) (ha : a < 2 ^ 32)
    {t : Stmt} {Q : Mem → Loc → Prop} (k : ∀ m2 l2 m0, Good M m0 (pointAt M a).node (pointAt M a).frozen τ m2 l2 → (∀ c i, c ≠ .gl ∨ i < 2 ^ 32 → rd m2 c i = rd m' c i) → l2 40 = o → l2 34 = l 1 → l 1 ≤ high → l2 0 = a →
      l2 28 = (pointAt M (a + 1)).node ∧ l2 29 = (pointAt M (a + 1)).frozen ∧ l2 27 = (pointAt M (a + 1)).name ∧ l2 24 = (pointAt M (a + 1)).level ∧ l2 23 = (pointAt M (a + 1)).decl →
      Ends Pr n t Q m2 l2) : Ends Pr n (enter ;; load ;; t) Q m' l := by
  obtain ⟨m0, G⟩ := H.good
  have L : Like M m' := (G.nodes.like.trans G.like).trans' (fun c hc => hT c (by rintro rfl; revert hc; decide)) (fun i _ => hT _ (by decide) i)
    fun i _ => ⟨hT _ (by decide) i, hT _ (by decide) i⟩
  refine wp_seq (wp_mono (enter_ok L (fun i => (hT _ (by decide) i).trans ((H.cols _ (by decide) i).trans (hp i))) h0 ha) ?_)
  rintro m1 l1 ⟨S1, -, ⟨-, a2, a3⟩, E⟩
  refine wp_seq (wp_mono (load_ok S1.first.1) ?_)
  rintro _ l2 ⟨rfl, b1, b40, b2⟩
  have E' : ∀ c i, c ≠ .gl ∨ i < 2 ^ 32 → rd m1 c i = rd m' c i := fun c i h => by
    by_cases h' : c ≠ .gl ∨ i < 2 ^ 32 ∧ i ≠ 37
    · exact E c i h'
    · obtain ⟨rfl, rfl⟩ : c = .gl ∧ i = 37 := by
        simp only [not_or, not_and, Classical.not_not] at h'
        exact ⟨h'.1, h'.2 (h.resolve_left fun h => h h'.1)⟩
      exact S1.count.trans (H.count.symm.trans (hT _ (by decide) 37).symm)
  have all : ∀ c i, rd m1 c i = rd m' c i := fun c i => by
    have := E' c (i % 2 ^ 32) (.inr (Nat.mod_lt _ (by decide)))
    simpa only [rd, Nat.mod_mod] using this
  refine k m1 l2 _ (G.turn (m' := m1) (l' := l2) (fun c h _ i => (all c i).trans (hT c h i)) fun y hy => (b1 y hy).trans ?_) E' (b40.trans ((all _ 5).trans ((hT _ (by decide) 5).trans H.place))) ((b2 34 (by decide)).trans a2)
    (a2 ▸ S1.size) ((b2 0 (by decide)).trans (a3.trans h0)) ?_
  · have w : ∀ i, rd m1 .wm i = rd m₁ .wm i := fun i => (all _ i).trans (hT _ (by decide) i)
    simp only [saved, w]
  · obtain ⟨c1, c2, c3, c4, c5⟩ := S1.last
    exact ⟨(b2 28 (by decide)).trans c1, (b2 29 (by decide)).trans c2, (b2 27 (by decide)).trans c3, (b2 24 (by decide)).trans c4, (b2 23 (by decide)).trans c5⟩

theorem partP_ok [Procs Pr] {S : List Fn} {o : Nat} (hS : Spares Pr S [.cp, .ci, .pr] []) (hc : ∀ g ∈ readRun.calls, g ∈ S) (H : Midway M m a o s σ τ m₁)
    (hT : ∀ c, c ≠ .tx → ∀ i, rd m' c i = rd m₁ c i) (hp : ∀ i, rd m .pt i = rd M .pt i) (h0 : l 0 = a) (ha : a < 2 ^ 32) :
    Ends Pr n partP (fun m₂ _ => l 1 ≤ high ∧ ∃ s' υ, Has m' o s' ∧ o + (bytes s').length = l 1 ∧ Midway M m a 0 (s ++ s') σ υ m₂) m' l := by
  refine H.enter hT hp h0 ha fun m2 l2 m0 G E a1 a2 a3 _ _ => ?_
  have U : Upto M m0 (l2 40) (pointAt M a).node (pointAt M a).frozen τ [] τ m2 l2 := ⟨trivial, rfl, fun t => by simp [lines], .nil, G⟩
  refine wp_seq (wp_mono (wp_apart (cs := [.cp, .ci, .pr]) (gs := []) (runLines_ok (fun hM => oneLine_ok hM (declLines_ok hM)) freeLine_ok U (a2 ▸ a3)) hS (by decide +kernel) hc) ?_)
  rintro m3 l3 ⟨⟨⟨s', υ, U'⟩, h1, -⟩, ap⟩
  have N := U'.good.nodes
  refine wp_seq (wp_set (wp_mono (save_ok (p := pointAt M a) ((set_ne (by decide)).trans N.first)) ?_))
  rintro m4 l4 ⟨-, b1, b2, b3⟩
  have hs : Has m' (l2 40) s' := at_congr (fun i _ => ((G.nodes.kept .tx (by decide) _).symm.trans (E _ _ (.inl (by decide)))).symm) U'.text
  have hn := U'.pos
  rw [a1] at hs hn
  have k : ∀ c, c ∉ written → c ≠ .wm → ∀ i, rd m4 c i = rd m2 c i := fun c h h' i => (b3 c h' i).trans ((N.kept c h i).trans (G.nodes.kept c h i).symm)
  have g : ∀ i < 2 ^ 32, rd m4 .gl i = rd m₁ .gl i := fun i h => (k _ (by decide) (by decide) i).trans ((E _ _ (.inr h)).trans (hT _ (by decide) i))
  refine ⟨a3, s', υ, hs, by omega, fun t => by rw [List.append_assoc, H.cut, H.cut, U'.cut]; simp, by rw [H.cut]; exact U'.read.append H.read,
    ⟨_, U'.good.turn (fun c _ h => b3 c h) fun y hy => (b1 y hy).trans (set_ne (by rintro rfl; revert hy; decide))⟩, b2.trans set_same, (g 37 (by decide)).trans H.count, fun c h i => ?_,
    fun i h1 h2 => (g i h1).trans (H.gl i h1 h2), (g 160 (by decide)).trans H.none.1, (g 161 (by decide)).trans H.none.2⟩
  have o' : ∀ d ∈ [Col.tx, .wm, .gl], c ≠ d := fun d hd e => h (e ▸ (by decide : ∀ d ∈ [Col.tx, .wm, .gl], d ∈ partCols) d hd)
  have h3 : rd m4 c i = rd m2 c i := by
    by_cases h' : c ∈ [Col.cp, .ci, .pr]
    · exact (b3 c (o' _ (by decide)) i).trans (ap.1 c h' (o' _ (by decide)) i)
    · exact k c (fun hw => ((by decide : ∀ c ∈ written, c ∈ partCols ∨ c ∈ [Col.cp, .ci, .pr]) c hw).elim h h') (o' _ (by decide)) i
  exact h3.trans ((E c i (.inl (o' _ (by decide)))).trans ((hT c (o' _ (by decide)) i).trans (H.cols c h i)))

theorem readP_ok [Procs Pr] {S : List Fn} (hput : Pr .put = partP) (hS : Spares Pr S [.cp, .ci, .pr] []) (hc : ∀ g ∈ readRun.calls, g ∈ S) (L : levelCount m = rd m .gl 157 → Like M m) (hp : ∀ i, rd m .pt i = rd M .pt i)
    (hcu : rd m .cu 0 = rd M .cu 0) (hr : rd M .cu 0 ≤ 16382) (h0 : l 0 = a) (ha : a < 2 ^ 32) :
    Ends Pr n readP (fun m' _ => l 1 ≤ high ∧ ∃ t, Front M a t ∧ Has m 0 t ∧ ∀ σ, Agree M (pointAt M a) σ → ∃ s τ, Has m 0 (t ++ s) ∧
      (bytes (t ++ s)).length = l 1 ∧ Midway M m a 0 s σ τ m') m l := by
  refine wp_seq (wp_need fun q => ?_)
  have L := L q
  refine wp_seq (wp_store (wp_seq (wp_store ?_)))
  generalize e : wr (wr m .gl ((c 160).eval m l) ((c 0).eval m l)) .gl _ _ = m0
  have o : ∀ c i, c ≠ .gl ∨ i < 2 ^ 32 ∧ i ≠ 160 ∧ i ≠ 161 → rd m0 c i = rd m c i := by
    rintro c i h
    rw [← e]; simp only [rd_wr, Reader.c, Exp.eval]
    rw [ite_eq_right, ite_eq_right] <;> rintro ⟨rfl, h'⟩ <;> rcases h with h | h <;> first | exact absurd rfl h | omega
  have z : rd m0 .gl 160 = 0 ∧ rd m0 .gl 161 = 0 := by
    rw [← e]; simp [rd_wr, Reader.c, Exp.eval]
  have L0 : Like M m0 := L.trans' (fun c hc i => o c i (.inl (by rintro rfl; revert hc; decide)))
    (fun i hi => o .gl i (.inr (by revert i; decide))) fun i _ => ⟨o _ _ (.inl (by decide)), o _ _ (.inl (by decide))⟩
  refine wp_seq (wp_mono (enter_ok L0 (fun i => (o _ _ (.inl (by decide))).trans (hp i)) h0 ha) ?_)
  rintro m1 l1 ⟨S1, -, ⟨a1, a2, a3⟩, E⟩
  refine wp_seq (wp_mono (front_ok S1 (a3.trans h0) a1 (fun i => (E _ _ (.inl (by decide))).trans ((o _ _ (.inl (by decide))).trans (hp i)))
    ((E _ _ (.inl (by decide))).trans ((o _ _ (.inl (by decide))).trans hcu)) hr) ?_)
  rintro m2 l2 ⟨t, F, ht, h40, mm, ll⟩
  have S2 := S1.frame mm fun y h1 h2 => ll y (by omega) h2
  have E' : ∀ c, c ≠ .gl → c ≠ .dg → ∀ i, rd m2 c i = rd m c i := fun c h1 h2 i => (mm c i h2).trans ((E c i (.inl h1)).trans (o c i (.inl h1)))
  have ht : Has m 0 t := at_congr (fun i _ => ((E _ _ (.inl (by decide))).trans (o _ _ (.inl (by decide)))).symm) ht
  refine wp_mono (Q' := fun m' _ => ∀ σ, ∀ _ : Agree M (pointAt M a) σ, ∃ s τ, Has m 0 (t ++ s) ∧ (bytes (t ++ s)).length = l 1 ∧ Midway M m a 0 s σ τ m')
    (wp_all fun σ => wp_all fun A => ?_) fun _ _ h => ⟨a2 ▸ S1.size, t, F, ht, h⟩
  refine wp_seq (wp_mono (save_ok (p := pointAt M a) S2.first.1) ?_)
  rintro m3 _ ⟨rfl, b1, b2, b3⟩
  have E3 : ∀ c, c ∉ partCols → ∀ i, rd m3 c i = rd m c i := fun c h i =>
    (b3 c (by rintro rfl; exact h (by decide)) i).trans (E' c (by rintro rfl; exact h (by decide)) (by rintro rfl; exact h (by decide)) i)
  have g : ∀ i < 2 ^ 32, i ≠ 37 → rd m3 .gl i = rd m0 .gl i := fun i h1 h2 => (b3 _ (by decide) i).trans ((mm _ _ (by decide)).trans (E _ _ (.inr ⟨h1, h2⟩)))
  have H : Midway M m a (l2 40) [] σ σ m3 := ⟨fun t => by simp [lines], .nil, ⟨_, (S2.upto A).good.turn (fun c _ h => b3 c h) b1⟩, b2, (b3 _ (by decide) 37).trans S2.count, E3,
    fun i h1 h2 => (g i h1 (by rintro rfl; exact h2 (by decide))).trans (o _ _ (.inr ⟨h1, by rintro rfl; exact h2 (by decide), by rintro rfl; exact h2 (by decide)⟩)),
    (g 160 (by decide) (by decide)).trans z.1, (g 161 (by decide) (by decide)).trans z.2⟩
  refine wp_call fun k _ => ?_
  rw [hput]
  have z0 : args ([x 0, x 34].map (·.eval m3 l2)) 0 = a := (ll 0 (by decide) (by decide)).trans (a3.trans h0)
  have z1 : args ([x 0, x 34].map (·.eval m3 l2)) 1 = l 1 := (ll 34 (by decide) (by decide)).trans a2
  refine wp_mono (partP_ok hS hc H (fun _ _ _ => rfl) hp z0 ha) ?_
  rintro m4 l4 ⟨-, s, τ, hs, hn, H'⟩
  have hn : l2 40 + (bytes s).length = l 1 := hn.trans z1
  have hs : Has m (0 + (bytes t).length) s := at_congr (fun i _ => ((b3 .tx (by decide) _).trans (E' .tx (by decide) (by decide) _)).symm) (by rw [Nat.zero_add, ← h40]; exact hs)
  exact ⟨s, τ, has_append.mpr ⟨ht, hs⟩, by rw [bytes_append, List.length_append]; omega, H'⟩

theorem finP_ok [Procs Pr] {o : Nat} (H : Midway M m a o s σ τ m₁) (A : Agree M (pointAt M a) σ) (hT : ∀ c, c ≠ .tx → ∀ i, rd m' c i = rd m₁ c i) (hp : ∀ i, rd m .pt i = rd M .pt i) (hck : ∀ i, rd m .ck i = rd M .ck i) (h0 : l 0 = a) (ha : a < 2 ^ 32) :
    Ends Pr n finP (fun m₂ _ => RunRead M (pointAt M a) (pointAt M (a + 1)) s σ τ m₂ ∧ RunLeft M m a m₂ τ) m' l := by
  refine H.enter hT hp h0 ha fun m2 l2 m0 G E a1 a2 a3 b0 last => ?_
  refine wp_seq (wp_mono (counts_ok G A H.cut H.read ((E _ _ (.inr (by decide))).trans ((hT _ (by decide) _).trans H.count)) last) ?_)
  rintro _ _ ⟨rfl, rfl, R, top, -⟩
  obtain ⟨w, -, D, T⟩ := R.agree.decls
  have N := G.nodes
  have out : ∀ c, c ∉ partCols → ∀ i, rd m2 c i = rd m c i := fun c h i =>
    (E c i (.inl (by rintro rfl; exact h (by decide)))).trans ((hT c (by rintro rfl; exact h (by decide)) i).trans (H.cols c h i))
  have pc : ∀ c ∈ partCols, c ∈ .gl :: .tx :: .wm :: written := by decide
  refine wp_mono (values_ok N top (R.like.kept .gd (by decide)) (R.like.kept .gc (by decide)) (R.like.gl 145 (by decide)) (fun i => (out _ (by decide) i).trans (hp i))
    (fun i => (out _ (by decide) i).trans (hck i)) b0 ha last.2.2.2.2 (Nat.mod_lt _ (by decide)) D T) ?_
  rintro m4 l4 ⟨⟨V, v3⟩, B⟩
  have gl : ∀ i < 2 ^ 32, rd m4 .gl i = rd m₁ .gl i := fun i h => (v3 .gl (by decide) i).trans ((E _ _ (.inr h)).trans (hT _ (by decide) i))
  refine ⟨R.other v3, ⟨fun c h1 h2 i => ?_, fun i h1 h2 => (gl i h1).trans (H.gl i h1 h2), ⟨(gl 160 (by decide)).trans H.none.1, (gl 161 (by decide)).trans H.none.2⟩, B, w, T, {
      put := V.put, rest := fun r h1 h2 => (V.rest r h1 h2).trans (out _ (by decide) _)
      own := fun j h1 h2 h => ⟨(V.own j h1 h2 h).const, by rw [← out .ct (by decide) _]; exact (V.own j h1 h2 h).type, fun g => by
        rw [← out .cp (by decide) _]; exact (V.own j h1 h2 h).value g⟩
      names := fun a => by rw [← out .ci (by decide) _]; exact V.names a
      proofs := fun i => by rw [← out .pr (by decide) _]; exact V.proofs i }⟩⟩
  exact (v3 c (fun h => h1 ((by decide : ∀ c ∈ [Col.cp, .ci, .pr], c ∈ .tx :: .wm :: written) c h)) i).trans
    (out c (fun h => (List.mem_cons.mp (pc c h)).elim h2 h1) i)

end Soulgem.Reader
