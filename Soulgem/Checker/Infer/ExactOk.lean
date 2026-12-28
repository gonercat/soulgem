module

public import Soulgem.Checker.Infer.RowOk

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Tabs B] {X : Fn → Stmt} {k n I F sp : Nat} {m m' : Mem} {G G' : Ghost}
  {E E' τ τ' : Nat → Nat} {tt : Tree} {t r D : Nat}

/-- What `exact` returns: the node of `tt` in a context, for the type `D` unless this is 0. -/
structure NodeOf (m : Mem) (G : Ghost) (B : Judge Φ) (t : Nat) (tt : Tree) (n : Nat) (E τ : Nat → Nat) (I D r : Nat) : Prop where
  is : Is m r
  kind : kind m r = 14
  term : rd m .va r = t
  inst : rd m .vb r = I
  cells : CellsAt m r tt n E τ (if D = 0 then 1 else 2)
  type : D ≠ 0 → arg m r 1 = D

theorem NodeOf.step (N : NodeOf m G B t tt n E τ I D r) (V : Vals m G) (hr : ∀ i, tt.reads i → i < n) (K : Grow m G m' G') :
    NodeOf m' G' B t tt n E τ I D r := by
  obtain ⟨h1, h2, h3, h4, ⟨a, ⟨b, d⟩, e⟩, h5⟩ := N
  have W := V r h1
  have A := fun j (h : j < cnt m r) => K.argOf h1 W h
  have c0 : (0 : Nat) < if D = 0 then 1 else 2 := by split <;> decide
  have b0 : 0 < cnt m r := by omega
  refine ⟨K.is h1, (K.kind h1).trans h2, (K.va h1).trans h3, (K.vb h1).trans h4, ⟨(K.cnt h1).trans a, ?_, fun i hi => ?_⟩, fun hD => ?_⟩
  · rw [A 0 b0, K.kind (W.args 0 b0).1, K.va (W.args 0 b0).1]; exact ⟨b, d⟩
  · have := varsBelow_lt (hr i hi) hi
    rw [A _ (by omega), A _ (by omega)]; exact e i hi
  · rw [ite_eq_right hD] at a
    rw [A 1 (by omega)]; exact h5 hD

/-- A node and a context with the same cells agree on what is read. -/
theorem CellsAt.agree {c v n' : Nat} (h : CellsAt m v tt n E τ c) (h' : CellsAt m v tt n' E' τ' c) : n' = n ∧ ∀ i, tt.reads i → E i = E' i ∧ τ i = τ' i :=
  ⟨Nat.succ.inj (h'.depth.2.symm.trans h.depth.2), fun i hi => ⟨(h.vars i hi).2.symm.trans (h'.vars i hi).2, (h.vars i hi).1.symm.trans (h'.vars i hi).1⟩⟩

theorem Got.congr {P : Nat → Named B → Tree → Prop} (h : Got m G B n E τ I tt P) (e : ∀ i, tt.reads i → E i = E' i ∧ τ i = τ' i) : Got m G B n E' τ' I tt P :=
  ⟨h.1, fun N hN => (h.2 N hN).congr e⟩

theorem no_fill {W : Named B} {v : Nat} {s : Tree} (h : kind m v = 14) : ¬ Fill m G W v s := fun f => by cases f <;> omega

/-- The type of a term may be kept in its node. -/
theorem NodeOf.typed (N : NodeOf m G B t tt n E τ I 0 r) (hi : (G.inst I).isSome) (ht : G.term t = some tt) {x : Nat}
    (g : Got m G B n E τ I tt fun N => HasTy m G N x) : M4Ok m G B r x := by
  refine ⟨fun W n u f => absurd f (no_fill N.kind), fun _ => ⟨by rw [N.inst]; exact hi, fun tt' n' E' τ' ht' _ => ⟨fun c => ?_, fun c => ?_⟩⟩⟩
  · rw [N.term, ht] at ht'; cases ht'
    obtain ⟨rfl, e⟩ := CellsAt.agree N.cells c
    rw [N.inst]; exact g.congr e
  · rw [N.term, ht] at ht'; cases ht'
    have a := c.size; have b := N.cells.size
    rw [ite_eq_left rfl] at b; omega

theorem NodeOf.checked (N : NodeOf m G B t tt n E τ I D r) (hD : D ≠ 0) (hi : (G.inst I).isSome) (ht : G.term t = some tt) {x : Nat}
    (g : Got m G B n E τ I tt fun N => HasAll N fun W T => Fill m G W D T) : M4Ok m G B r x := by
  refine ⟨fun W n u f => absurd f (no_fill N.kind), fun _ => ⟨by rw [N.inst]; exact hi, fun tt' n' E' τ' ht' _ => ⟨fun c => ?_, fun c => ?_⟩⟩⟩
  · rw [N.term, ht] at ht'; cases ht'
    have a := c.size; have b := N.cells.size
    rw [ite_eq_right hD] at b; omega
  · rw [N.term, ht] at ht'; cases ht'
    have d := N.cells
    rw [ite_eq_right hD] at d
    obtain ⟨rfl, e⟩ := CellsAt.agree d c
    rw [N.inst, N.type hD]; exact g.congr e

/-- What a node keeps holds in its context. -/
theorem NodeOf.get (N : NodeOf m G B t tt n E τ I D r) (R : Rows m G B) (ht : G.term t = some tt) (hr : ∀ i, tt.reads i → i < n)
    (h0 : rd m .m4 r ≠ 0) : Is m (rd m .m4 r) ∧ if D = 0 then Got m G B n E τ I tt fun N => HasTy m G N (rd m .m4 r)
      else Got m G B n E τ I tt fun N => HasAll N fun W T => Fill m G W D T := by
  obtain ⟨a, b⟩ := R.types r N.is h0
  obtain ⟨p, q⟩ := (b.2 N.kind).2 tt n E τ (by rw [N.term]; exact ht) hr
  have d := N.cells
  refine ⟨a, ?_⟩
  split <;> rename_i hD
  · rw [ite_eq_left hD] at d; have := p d; rwa [N.inst] at this
  · rw [ite_eq_right hD] at d; have := q d; rwa [N.inst, N.type hD] at this

/-- The stack above its top: `K` in the first `c` cells, then two cells for each variable read below `p`. -/
def NodeLaid (B : Judge Φ) [Stat B] [Tabs B] (m : Mem) (G : Ghost) (tt : Tree) (E τ K : Nat → Nat) (c : Nat) (l₀ : Loc) (p : Nat) (m' : Mem) (l : Loc) : Prop :=
  (∀ F sp, SI m G B m' G F sp) ∧ (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) ∧
    (∀ y, y ≠ 5 → y ≠ 6 → y ≠ 10 → y ≠ 11 → y ≠ 12 → l y = l₀ y) ∧ l 6 = c + 2 * varsBelow tt p ∧ (∀ j < c, rd m' .st (vsp m + j) = K j) ∧
    ∀ i < p, tt.reads i → rd m' .st (vsp m + (c + 2 * varsBelow tt i)) = τ i ∧ rd m' .st (vsp m + (c + 2 * varsBelow tt i + 1)) = E i

variable {K : Nat → Nat} {c₀ : Nat}

theorem NodeLaid.gap {l₀ : Loc} (p q : Nat) (m' : Mem) (l : Loc) (h : p ≤ q) (hn : ∀ i, p ≤ i → i < q → ¬ tt.reads i)
    (c : NodeLaid B m G tt E τ K c₀ l₀ p m' l) : NodeLaid B m G tt E τ K c₀ l₀ q m' l :=
  ⟨c.1, c.2.1, c.2.2.1, by rw [varsBelow_gap h hn]; exact c.2.2.2.1, c.2.2.2.2.1, fun i hi hr =>
    c.2.2.2.2.2 i (by by_contra h'; exact hn i (by omega) hi hr) hr⟩

theorem NodeLaid.free {l₀ : Loc} (p : Nat) (m' : Mem) (l : Loc) (y v : Nat) (hy : y = 5 ∨ y = 10 ∨ y = 11)
    (c : NodeLaid B m G tt E τ K c₀ l₀ p m' l) : NodeLaid B m G tt E τ K c₀ l₀ p m' (set l y v) :=
  ⟨c.1, c.2.1, fun x h1 h2 h3 h4 h5 => by rw [set, ite_eq_right (by omega)]; exact c.2.2.1 x h1 h2 h3 h4 h5,
    by rw [set, ite_eq_right (by omega)]; exact c.2.2.2.1, c.2.2.2.2⟩

theorem exact_put (hI : Inv m G B) (c : CtxOk m G n E τ I) (hr : ∀ i, tt.reads i → i < n) (h2 : c₀ ≤ 2) {l₀ l : Loc} (h1 : l₀ 1 = n + 1)
    (h7 : l₀ 7 = vsp m) {e : Exp} {i : Nat} (he : ∀ m' l', l' 5 = l 5 → l' 11 = l 11 → e.eval m' l' = i) (hi : tt.reads i)
    (h : NodeLaid B m G tt E τ K c₀ l₀ i m' l) : wp (IP X) (fun _ => True) k (exactP.put e) (fun m₂ l₂ => NodeLaid B m G tt E τ K c₀ l₀ (i + 1) m₂ l₂ ∧
      l₂ 5 = l 5 ∧ l₂ 11 = l 11 ∧ l₂ 10 = l 10) m' l := by
  obtain ⟨S, q, hl, h6, hK, hst⟩ := h
  have hn := hr i hi
  have hF := c.lt
  unfold border at hF
  have hv := hI.vsp
  have pc := varsBelow_le tt i
  have is := c.is i hn
  have l1 : l 1 = n + 1 := (hl 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
  have l7 : l 7 = vsp m := (hl 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7
  have ec : ((n + 1 + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - i) % 2 ^ 64 = n - i := by omega
  have a1 : (vsp m + (c₀ + 2 * varsBelow tt i)) % 2 ^ 64 = vsp m + (c₀ + 2 * varsBelow tt i) := by omega
  have a2 : (vsp m + (c₀ + 2 * varsBelow tt i) + 1) % 2 ^ 64 = vsp m + (c₀ + 2 * varsBelow tt i + 1) := by omega
  have a3 : (c₀ + 2 * varsBelow tt i + 2) % 2 ^ 64 = c₀ + 2 * varsBelow tt (i + 1) := by rw [(varsBelow_succ tt i).1 hi]; omega
  have t32 := Nat.lt_trans (hI.is_lt is.2) (by decide : 2 ^ 31 < Col.size .st)
  have e32 := Nat.lt_trans (hI.is_lt is.1) (by decide : 2 ^ 31 < Col.size .st)
  refine wp_seq (wp_set (wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))))
  evloc [he _ l rfl rfl, l1, l7, h6, ec, a1, a2, a3]
  rw [q .tc (by decide), c.ty i hn, show rd (wr m' .st _ _) .cx (n - i) = rd m' .cx (n - i) from rd_wr_col (by decide) .., q .cx (by decide), c.val i hn]
  have w1 := fun F sp => st_SI (F := F) (sp := sp) (S 0 0).step.inv (p := vsp m + (c₀ + 2 * varsBelow tt i)) (x := τ i) (by rw [(S 0 0).step.vsp]; omega) (by omega)
  have w2 := fun F sp => st_SI (F := F) (sp := sp) (w1 0 0).step.inv (p := vsp m + (c₀ + 2 * varsBelow tt i + 1)) (x := E i)
    (by rw [(w1 0 0).step.vsp, (S 0 0).step.vsp]; omega) (by omega)
  refine ⟨⟨fun F sp => ((S F sp).trans (w1 F sp) (Nat.le_refl _) (Nat.le_refl _)).trans (w2 F sp) (Nat.le_refl _) (Nat.le_refl _),
    fun x hx j => ((rd_wr_col hx ..).trans (rd_wr_col hx ..)).trans (q x hx j), fun y h1 h2 h3 h4 h5 => by simp only [set, h2, h5, ite_false]; exact hl y h1 h2 h3 h4 h5,
    by simp only [set, ite_true], fun j hj => ?_, fun j hj hjr => ?_⟩, by simp [set], by simp [set], by simp [set]⟩
  · rw [rd_wr_ne _ _ _ (by omega), rd_wr_ne _ _ _ (by omega)]; exact hK j hj
  · by_cases ej : j = i
    · subst ej
      refine ⟨?_, ?_⟩
      · rw [rd_wr_ne _ _ _ (by omega), rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt t32
      · rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt e32
    · have := varsBelow_lt (show j < i by omega) hjr
      have := hst j (by omega) hjr
      rw [rd_wr_ne _ _ _ (by omega), rd_wr_ne _ _ _ (by omega), rd_wr_ne _ _ _ (by omega), rd_wr_ne _ _ _ (by omega)]; exact this

variable (O : Outs0 B X)
include O

theorem exact_ok (hI : Inv m G B) (hme : rd m .gl 9 = I) (ht : G.term t = some tt) (hr : ∀ i, tt.reads i → i < n) (c : CtxOk m G n E τ I)
    (hD : D = 0 ∨ Is m D) : Runs (IP X) k .exact [t, n + 1, D] m fun m' r => ∃ G', (∀ F sp, SI m G B m' G' F sp) ∧ NodeOf m' G' B t tt n E τ I D r := by
  have T := hI.terms t tt ht
  have le := Nat.le_refl
  have hF := c.lt
  unfold border at hF
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (call_eq (fun j _ => ((O.inside j).intern m G (14 * 2 ^ 28) (n + 1) 0 0 0 hI (by decide) (by decide)
    (by decide) (by omega) (by decide) (by decide) (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun _ _ _ a1 _ _ _ _ _ => .key a1)).apart O.spares)
    (by evloc) ?_)))))
  rintro m₁ d ⟨⟨G₁, S₁', d1, d2, -, d3, -, -, -⟩, a₁⟩
  have S₁ : ∀ F sp, SI m G B m₁ G₁ F sp := fun F sp => .all S₁' a₁
  have I₁ := (S₁ 0 0).step.inv
  have v₁ : vsp m₁ = vsp m := (S₁ 0 0).step.vsp
  have hv := hI.vsp
  have K₁ := (S₁ 0 0).step.grow
  have d32 := Nat.lt_trans (I₁.is_lt d1) (by decide : 2 ^ 31 < Col.size .st)
  let c₀ := if D = 0 then 1 else 2
  let K : Nat → Nat := fun j => if j = 0 then d else D
  have c2 : c₀ ≤ 2 := by show (if D = 0 then 1 else 2) ≤ 2; split <;> decide
  have c1 : 1 ≤ c₀ := by show 1 ≤ (if D = 0 then 1 else 2); split <;> decide
  refine wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₂ l => (∀ F sp, SI m₁ G₁ B m₂ G₁ F sp) ∧ (∀ c, c ≠ .st → ∀ i, rd m₂ c i = rd m₁ c i) ∧
    l 0 = t ∧ l 1 = n + 1 ∧ l 4 = rd m .mk t ∧ l 6 = c₀ ∧ l 7 = vsp m ∧ ∀ j < c₀, rd m₂ .st (vsp m + j) = K j) ?_ ?_)))))
  · have w1 := fun F sp => st_SI (F := F) (sp := sp) I₁ (p := vsp m) (x := d) (Nat.le_of_eq v₁) (by omega)
    evloc
    refine wp_when (fun h => ?_) fun h => ?_ <;> evloc at h
    · have hD := hD.resolve_left h
      have e1 : (vsp m + 1) % 2 ^ 64 = vsp m + 1 := by omega
      have w2 := fun F sp => st_SI (F := F) (sp := sp) (w1 0 0).step.inv (p := vsp m + 1) (x := D) (by rw [(w1 0 0).step.vsp, v₁]; omega) (by omega)
      refine wp_seq (wp_store (wp_set ?_))
      evloc [e1]
      refine ⟨fun F sp => (w1 F sp).trans (w2 F sp) (le _) (le _), fun x hx j => (rd_wr_col hx ..).trans (rd_wr_col hx ..), trivial, trivial, trivial,
        (ite_eq_right h).symm, trivial, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_of_lt_of_le hj c2) with hj | rfl
      · obtain rfl : j = 0 := by omega
        rw [rd_wr_ne _ _ _ (by omega), rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt d32
      · rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt (Nat.lt_trans (hI.is_lt hD) (by decide))
    · have h : D = 0 := Classical.not_not.mp h
      refine ⟨w1, fun x hx j => rd_wr_col hx .., rfl, rfl, rfl, (ite_eq_left h).symm, rfl, fun j hj => ?_⟩
      have : c₀ = 1 := ite_eq_left h
      obtain rfl : j = 0 := by omega
      rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt d32
  rintro m₂ l ⟨S₂, q₂, l0, l1, l4, l6, l7, hK⟩
  have I₂ := (S₂ 0 0).step.inv
  have v₂ : vsp m₂ = vsp m := (S₂ 0 0).step.vsp.trans v₁
  have T₂ : ∀ F sp, SI m G B m₂ G₁ F sp := fun F sp => (S₁ F sp).trans (S₂ F sp) (le _) (le _)
  have K₂ := (T₂ 0 0).step.grow
  have ht₂ : G₁.term t = some tt := K₁.ghost.term ▸ ht
  have c₂ := c.step (T₂ (n + 1) 0) (le _)
  have emk : ∀ {i}, rd m₂ .mk i = rd m .mk i := K₂.fixed .mk (by simp) _
  have dv : Is m₂ d := (S₂ 0 0).step.grow.is d1
  refine wp_seq (wp_mono (Q' := fun m₃ l' => ∃ m₀ l₀ p, (∀ F sp, SI m₂ G₁ B m₀ G₁ F sp) ∧ NodeLaid B m₀ G₁ tt E τ K c₀ l₀ p m₃ l' ∧ (∀ i, tt.reads i → i < p) ∧
    l₀ 0 = t ∧ l₀ 7 = vsp m) ?_ ?_)
  · refine wp_ite (fun hw => ?_) fun hw => ?_ <;> evloc [wideE, l4] at hw
    · have hw := wide_iff.mp hw
      refine wp_seq (call_eq (fun j _ => Runs.apart (wset_ok (X := inferX X) m₂ G₁ t tt I₂ ht₂) O.spares) (by evloc [l0]) ?_)
      rintro m₃ a ⟨⟨I₃, Q₃, hp⟩, ap⟩
      have S₃ : ∀ F sp, SI m₂ G₁ B m₃ G₁ F sp := fun F sp => .all (fun F => Q₃.step I₂ I₃ F) ap
      have emk₃ : rd m₃ .mk t = rd m .mk t := (Q₃.same .mk (by decide) _).trans emk
      have v₃ : vsp m₃ = vsp m := (S₃ 0 0).step.vsp.trans v₂
      have hs := fun j (hj : j < setLen m₃ t) => (hp (by rw [emk₃]; exact hw)).word hj
      have hfr := (hp (by rw [emk₃]; exact hw)).1
      have ff := setEnd_lt m₃
      refine wp_seq (wp_set ?_)
      generalize hl₁ : set (set l 8 a) 9 _ = l₁
      have h9 : l₁ 9 = setLen m₃ t := by
        subst hl₁; simp only [set, ite_true]
        exact lenE_eval (by evloc [l4, emk₃]) (by rw [emk₃]; exact hw)
      have h8 : l₁ 8 = a := by subst hl₁; rfl
      have hy : ∀ y < 8, l₁ y = l y := fun y h => by subst hl₁; simp only [set, show y ≠ 8 ∧ y ≠ 9 by omega, ite_false]
      refine wp_words (tt := tt) (X := inferX X) (J := NodeLaid B m₃ G₁ tt E τ K c₀ l₁) (A := a) (N := setLen m₃ t) (by decide) (by omega)
        (setLen_le t) (fun p m' l' c => ⟨(c.2.2.1 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8,
          (c.2.2.1 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9, fun i hi => by
            rw [wordAt_congr (c.2.1 .xw (by decide))]; exact hs i hi⟩) NodeLaid.gap
        (fun p m' l' v c => ⟨c.free _ _ _ _ _ (.inl rfl), c.free _ _ _ _ _ (.inr (.inr rfl)), c.free _ _ _ _ _ (.inr (.inl rfl))⟩)
        (fun k _ y c m' l' h1 h2 h3 h4 h5 h6 h7 => ?_) ?_ fun m' l' c => ?_
      · have := setLen_le (m := m₃) t
        exact exact_put I₃ (c₂.step (S₃ (n + 1) 0) (le _)) hr c2 ((hy 1 (by decide)).trans l1) (((hy 7 (by decide)).trans l7).trans v₃.symm)
          (fun m l e1 e2 => by evloc [e1, e2, h2, h4]; omega) h6 h7
      · refine ⟨.refl I₃, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, ((hy 6 (by decide)).trans l6).trans (by simp [varsBelow]), fun j hj => ?_,
          fun i h => absurd h (Nat.not_lt_zero _)⟩
        rw [v₃, ← hK j hj]; exact Q₃.same .st (by decide) _
      · refine ⟨m₃, l₁, _, S₃, c, fun i hi => ?_, (hy 0 (by decide)).trans l0, (hy 7 (by decide)).trans l7⟩
        have := (T.wide hw i hi).1
        have : setLen m₃ t = rng m t / 64 + 1 := by unfold setLen rng; rw [emk₃]
        omega
    · have hm := T.mask (by simpa using mt wide_iff.mpr hw)
      refine wp_seq (wp_set (wp_bits (V := tt.reads) (X := inferX X) (J := NodeLaid B m₂ G₁ tt E τ K c₀ l) (b := 0) (W := rd m .mk t % 2 ^ 30)
        ⟨by omega, fun i _ => ?_⟩ NodeLaid.gap (fun p m' l' v c => c.free _ _ _ _ _ (.inl rfl))
        (fun k _ c m' l' h1 h2 h3 h4 h5 => ?_) (NodeLaid.free _ _ _ _ _ (.inl rfl) ⟨.refl I₂, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
          l6.trans (by simp [varsBelow]), fun j hj => by rw [v₂]; exact hK j hj, fun i h => absurd h (Nat.not_lt_zero _)⟩) ?_ fun m' l' c => ?_))
      · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff, Nat.zero_add, hm]
      · exact wp_mono (exact_put I₂ c₂ hr c2 l1 (l7.trans v₂.symm) (fun m l e1 e2 => by evloc [e1, h2, Nat.zero_add]) h4 h5)
          fun _ _ h => ⟨h.1, h.2.1⟩
      · evloc [l4]
      · exact ⟨m₂, l, _, .refl I₂, c, fun i hr => by have := ((hm i).mp hr).1; omega, l0, l7⟩
  rintro m₄ l' ⟨m₀, l₀, p, S₀, ⟨S₄, -, hl, h6, hK', hst⟩, hp, z0, z7⟩
  have T₄ : ∀ F sp, SI m G B m₄ G₁ F sp := fun F sp => ((T₂ F sp).trans (S₀ F sp) (le _) (le _)).trans (S₄ F sp) (le _) (le _)
  have I₄ := (S₄ 0 0).step.inv
  have K₄ := (T₄ 0 0).step.grow
  have K₀₄ := (S₀ 0 0).step.grow.trans (S₄ 0 0).step.grow
  have v₀ : vsp m₀ = vsp m := (S₀ 0 0).step.vsp.trans v₂
  rw [v₀] at hK' hst
  have e6 : l' 6 = c₀ + 2 * varsBelow tt n := by
    rw [h6]; congr 2
    rcases Nat.le_total p n with h | h
    · exact (varsBelow_gap h fun i a _ hi => absurd (hp i hi) (by omega)).symm
    · exact varsBelow_gap h fun i a _ hi => absurd (hr i hi) (by omega)
  have g0 := (hl 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans z0
  have g7 := (hl 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans z7
  refine wp_seq (wp_need fun h => ?_)
  evloc at h
  have hh : (14 * 2 ^ 28 + l' 6 * 2 ^ 16 % 2 ^ 64) % 2 ^ 64 = 14 * 2 ^ 28 + l' 6 * 2 ^ 16 := by omega
  have hk : (14 * 2 ^ 28 + l' 6 * 2 ^ 16) / 2 ^ 28 = 14 := by omega
  refine call_eq (fun j _ => ((O.inside j).intern m₄ G₁ (14 * 2 ^ 28 + l' 6 * 2 ^ 16) t I (vsp m) (l' 6) I₄ (by omega) (by omega)
    (by omega) (Nat.lt_trans T.id (by decide)) c.lt32 hv (fun j hj => ?_) (fun _ _ _ a1 _ _ _ _ _ => .key (a1.trans hk))).apart O.spares)
    (by simp only [me]; evloc [g0, g7, hh]; rw [(T₄ 0 0).me, hme]) ?_
  · by_cases hj' : j < c₀
    · rw [hK' j hj']
      show Is m₄ (if j = 0 then d else D)
      split
      · exact K₀₄.is dv
      · next h0 =>
        refine K₄.is (hD.resolve_left fun h => ?_)
        have : c₀ = 1 := ite_eq_left h
        omega
    · obtain ⟨i, h1, h2, h3⟩ := varsBelow_onto tt (p := n) (j := (j - c₀) / 2) (by omega)
      have := hst i (hp i h2) h2
      have cs := c.is i h1
      rw [h3] at this
      rcases Nat.mod_two_eq_zero_or_one (j - c₀) with hm | hm
      · rw [show j = c₀ + 2 * ((j - c₀) / 2) by omega, this.1]; exact K₄.is cs.2
      · rw [show j = c₀ + 2 * ((j - c₀) / 2) + 1 by omega, this.2]; exact K₄.is cs.1
  rintro m₅ r ⟨⟨G₅, S₅', i₅, b1, b2, b3, b4, b5, -⟩, a₅⟩
  have K₅ := (S₅' 0).grow
  refine ⟨G₅, fun F sp => (T₄ F sp).trans (.all S₅' a₅) (le _) (le _), (?_ : NodeOf m₅ G₅ B t tt n E τ I D r)⟩
  refine ⟨i₅, b1.trans hk, b3, b4, ⟨b2.trans e6, ?_, fun i hi => ?_⟩, fun h => ?_⟩
  · have e : arg m₅ r 0 = d := (b5 0 (by omega)).trans (hK' 0 c1)
    have k := (K₀₄.trans K₅)
    rw [e, k.kind dv, k.va dv, (S₂ 0 0).step.grow.kind d1, (S₂ 0 0).step.grow.va d1]
    exact ⟨d2, d3⟩
  · have := varsBelow_lt (hr i hi) hi
    obtain ⟨x, y⟩ := hst i (hp i hi) hi
    exact ⟨(b5 _ (by omega)).trans x, (b5 _ (by omega)).trans y⟩
  · have : c₀ = 2 := ite_eq_right h
    exact (b5 1 (by omega)).trans (hK' 1 (by omega))

theorem seekS_wp {De : Exp} {b a r : Nat} {l : Loc} {Q : Mem → Loc → Prop} (hI : Inv m G B) (hme : rd m .gl 9 = I) (ht : G.term t = some tt)
    (hr : ∀ i, tt.reads i → i < n) (c : CtxOk m G n E τ I) (hD : D = 0 ∨ Is m D) (l0 : l 0 = t) (l1 : l 1 = n + 1)
    (e : ∀ m', De.eval m' (set (set l a 0) r 0) = D) (d : 0 ≠ a ∧ 0 ≠ r ∧ 1 ≠ a ∧ 1 ≠ r ∧ a ≠ r)
    (hQ : ∀ m' G' x y, (∀ F sp, SI m G B m' G' F sp) → (x ≠ 0 → NodeOf m' G' B t tt n E τ I D x) → (y ≠ 0 → x ≠ 0 ∧ y = rd m' .m4 x) →
      Q m' (set (set l a x) r y)) : wp (IP X) (fun _ => True) k (seekS b De a r) Q m l := by
  have none : ∀ m', (∀ F sp, SI m G B m' G F sp) → Q m' (set (set l a 0) r 0) := fun m' S =>
    hQ m' G 0 0 S (fun h => absurd rfl h) fun h => absurd rfl h
  refine wp_seq (wp_set (wp_seq (wp_set (wp_when (fun _ => wp_seq (wp_store ?_)) fun _ => none m (.refl hI)))))
  have S₁ : ∀ F sp, SI m G B (wr m .sl missed ((L .sl #missed ⊞ #1).eval m (set (set l a 0) r 0))) G F sp := fun F sp =>
    .of (sl_step hI _ _ F) (apart_wr (fun _ => by decide) fun h => by cases h) fun i _ _ => rd_wr_col (by decide) ..
  refine wp_when (fun _ => ?_) fun _ => none _ S₁
  refine wp_seq (call_eq (fun j _ => exact_ok O (S₁ 0 0).step.inv ((S₁ 0 0).me.trans hme) ht hr (c.step (S₁ (n + 1) 0) (Nat.le_refl _))
    (hD.imp id (S₁ 0 0).step.grow.is) (k := j)) (by
      simp only [List.map_cons, List.map_nil, e, Exp.eval, set, d.1, d.2.1, d.2.2.1, d.2.2.2.1, ite_false, l0, l1]) ?_)
  rintro m₂ x ⟨G₂, S₂, N⟩
  refine wp_set ?_
  have := hQ m₂ G₂ x (rd m₂ .m4 x) (fun F sp => (S₁ F sp).trans (S₂ F sp) (Nat.le_refl _) (Nat.le_refl _)) (fun _ => N) fun _ =>
    ⟨Nat.pos_iff_ne_zero.mp N.is.1, rfl⟩
  convert this using 1
  funext z
  simp only [set, Exp.eval, ite_true]
  split <;> [rfl; split <;> rfl]

theorem m4_SI {v x : Nat} (hI : Inv m G B) (N : NodeOf m G B t tt n E τ I D v) (ix : Is m x) (h : M4Ok m G B v x) : SI m G B (wr m .m4 v x) G F sp :=
  .of (m4_step O.hosts hI N.is (by rintro rfl; have := N.kind; have := hI.blank.2.1; omega) ix h) (apart_wr (fun _ => by decide) fun h => by cases h)
    fun i _ _ => rd_wr_col (by decide) ..

end Soulgem.R
