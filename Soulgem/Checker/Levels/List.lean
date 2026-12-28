module

public import Soulgem.Checker.Levels.File

/-! Lists of levels. Equal lists have one entry; an entry is a count and the levels. -/

@[expose] public section

namespace Soulgem.R

def Col.isList (c : Col) : Bool := c.isLev || c ∈ [Col.li, .lx, .lk, .lr, .ip, .il, .lj]

namespace Levels

variable {n : Nat} {m m' m'' : Mem} {I l r : Nat}

section
variable (m : Mem)

abbrev next : Nat := rd m .gl 33
abbrev ninst : Nat := rd m .gl 34
abbrev nfile : Nat := rd m .gl 35

def Made (r : Nat) : Prop := r = 0 ∨ ∃ i, rd m .lx i = r

def Reads (I l r : Nat) : Prop := rd m .li r = rd m .dw l ∧
  (∀ j < rd m .dw l, ∀ i, (flev m (rd m .dw (l + (j + 1)))).Occ i → Has m I i) ∧ ∀ ν μ, Env m I ν μ → ∀ j < rd m .dw l,
  (lev m (rd m .li (r + (j + 1)))).val ν = (flev m (rd m .dw (l + (j + 1)))).val μ

def Entry (k r : Nat) : Prop := r + rd m .li r < k ∧ ∀ j < rd m .li r, rd m .li (r + (j + 1)) < count m

def Row (w r : Nat) : Prop := Made m r ∧ w % 2 ^ 32 < ninst m ∧ Reads m (w % 2 ^ 32) (w / 2 ^ 32) r

structure Lists : Prop where
  lev : LInv m
  file : FileOk m (nfile m)
  room : 0 < next m ∧ next m ≤ maxRoom
  few : 1 < ninst m ∧ ninst m ≤ 2 ^ 32
  one : icount m 1 = 0
  slot : ∀ i, rd m .lj i < ninst m
  nil : rd m .li 0 = 0
  made : ∀ r, Made m r → Entry m (next m) r
  inst : ∀ I < ninst m, Made m (rd m .il I) ∧ rd m .li (rd m .il I) = icount m I
  memo : ∀ i, rd m .lk i ≠ 0 → Row m (rd m .lk i) (rd m .lr i)

structure Ext (m m' : Mem) : Prop where
  count : count m ≤ count m'
  lev : ∀ c < Levels.count m, lev m' c = lev m c
  next : next m ≤ next m'
  made : ∀ r, Made m r → Made m' r
  cell : ∀ i < Levels.next m, rd m' .li i = rd m .li i
  few : ninst m ≤ ninst m'
  row : ∀ I < Levels.ninst m, rd m' .ip I = rd m .ip I ∧ rd m' .il I = rd m .il I
  other : ∀ c i, c.isList = false → (c = .gl → i % 2 ^ 32 < 32 ∨ 34 < i % 2 ^ 32) → rd m' c i = rd m c i

end

theorem Ext.refl (m : Mem) : Ext m m :=
  ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ => id, fun _ _ => rfl, Nat.le_refl _,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩

theorem Ext.trans (h : Ext m m') (h' : Ext m' m'') : Ext m m'' where
  count := Nat.le_trans h.count h'.count
  lev c hc := (h'.lev c (Nat.lt_of_lt_of_le hc h.count)).trans (h.lev c hc)
  next := Nat.le_trans h.next h'.next
  made r hr := h'.made r (h.made r hr)
  cell i hi := (h'.cell i (Nat.lt_of_lt_of_le hi h.next)).trans (h.cell i hi)
  few := Nat.le_trans h.few h'.few
  row I hI := by
    obtain ⟨a, b⟩ := h.row I hI
    obtain ⟨c, d⟩ := h'.row I (Nat.lt_of_lt_of_le hI h.few)
    exact ⟨c.trans a, d.trans b⟩
  other c i h1 h2 := (h'.other c i h1 h2).trans (h.other c i h1 h2)

theorem LStep.ext (S : LStep m m') : Ext m m' where
  count := S.count
  lev := S.lev
  next := Nat.le_of_eq (S.other .gl 33 rfl (by decide)).symm
  made r hr := hr.imp id fun ⟨i, h⟩ => ⟨i, (S.other .lx i rfl (by simp)).trans h⟩
  cell i _ := S.other .li i rfl (by simp)
  few := Nat.le_of_eq (S.other .gl 34 rfl (by decide)).symm
  row I _ := ⟨S.other .ip I rfl (by simp), S.other .il I rfl (by simp)⟩
  other c i h1 h2 := S.other c i (by revert h1; cases c <;> decide) fun h => by have := h2 h; omega

namespace Ext
variable (e : Ext m m')
include e

theorem dw (i : Nat) : rd m' .dw i = rd m .dw i := e.other _ _ rfl (by simp)
theorem rl (i : Nat) : rd m' .rl i = rd m .rl i := e.other _ _ rfl (by simp)
theorem nfile : nfile m' = Levels.nfile m := e.other _ _ rfl (by simp)
theorem flev (c : Nat) : flev m' c = Levels.flev m c := tr_congr fun i _ => e.rl i

theorem has (hI : I < Levels.ninst m) {i : Nat} : Has m' I i ↔ Has m I i := by
  simp only [Has, icount, iname, e.dw, (e.row I hI).1]

theorem entry {r : Nat} (h : Entry m (Levels.next m) r) : rd m' .li r = rd m .li r ∧
    (∀ j < rd m .li r, rd m' .li (r + (j + 1)) = rd m .li (r + (j + 1)) ∧
      Levels.lev m' (rd m .li (r + (j + 1))) = Levels.lev m (rd m .li (r + (j + 1)))) ∧
    Entry m' (Levels.next m') r := by
  obtain ⟨h1, h2⟩ := h
  have e1 : rd m' .li r = rd m .li r := e.cell _ (by omega)
  have e2 : ∀ j < rd m .li r, rd m' .li (r + (j + 1)) = rd m .li (r + (j + 1)) := fun j hj => e.cell _ (by omega)
  refine ⟨e1, fun j hj => ⟨e2 j hj, e.lev _ (h2 j hj)⟩, ?_, fun j hj => ?_⟩
  · rw [e1]; exact Nat.lt_of_lt_of_le h1 e.next
  · rw [e1] at hj; rw [e2 j hj]; exact Nat.lt_of_lt_of_le (h2 j hj) e.count

theorem env (h : Lists m) (hI : I < Levels.ninst m) {ν μ : Nat → Nat} : Env m' I ν μ ↔ Env m I ν μ := by
  obtain ⟨h1, h2⟩ := h.inst I hI
  obtain ⟨-, h3, -⟩ := e.entry (h.made _ h1)
  have : ∀ j, 0 < j → j ≤ icount m I → Levels.lev m' (ilev m' I j) = Levels.lev m (ilev m I j) := fun j hj hj' => by
    obtain ⟨h4, h5⟩ := h3 (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at h4 h5
    simp only [ilev, (e.row I hI).2]; rw [h4, h5]
  unfold Env
  simp only [iname, icount, e.dw, (e.row I hI).1]
  exact forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hj' => by rw [this j hj hj']

theorem moved (h : Lists m) (hI : I < Levels.ninst m) {a b k : Nat} (hn : Entry m k a) (h' : Reads m I l a)
    (hc : ∀ j ≤ rd m .li a, rd m' .li (b + j) = rd m .li (a + j)) : Reads m' I l b := by
  obtain ⟨h1, h0, h2⟩ := h'
  refine ⟨by rw [e.dw, ← h1]; exact hc 0 (Nat.zero_le _), by simpa only [e.dw, e.flev, e.has hI] using h0,
    fun ν μ hE j hj => ?_⟩
  rw [e.dw] at hj
  rw [hc (j + 1) (by omega), e.lev _ (hn.2 j (by omega)), e.dw, e.flev]; exact h2 ν μ ((e.env h hI).mp hE) j hj

theorem reads (h : Lists m) (hI : I < Levels.ninst m) (hr : Entry m (Levels.next m) r) (h' : Reads m I l r) :
    Reads m' I l r :=
  e.moved h hI hr h' fun j hj => e.cell _ (by have := hr.1; omega)

theorem lists (h : Lists m) (hi : LInv m') (hr : Levels.next m' ≤ maxRoom) (hf : Levels.ninst m' ≤ 2 ^ 32)
    (hj : ∀ i, rd m' .lj i < Levels.ninst m')
    (hn : ∀ I < Levels.ninst m', I < Levels.ninst m ∨ Made m' (rd m' .il I) ∧ rd m' .li (rd m' .il I) = icount m' I)
    (hm : ∀ i, rd m' .lx i = rd m .lx i ∨ Entry m' (Levels.next m') (rd m' .lx i))
    (hk : ∀ i, rd m' .lk i = rd m .lk i ∧ rd m' .lr i = rd m .lr i ∨ Row m' (rd m' .lk i) (rd m' .lr i)) :
    Lists m' where
  lev := hi
  file c hc h0 := by rw [e.nfile] at hc; simp only [e.rl]; exact h.file c hc h0
  room := ⟨Nat.lt_of_lt_of_le h.room.1 e.next, hr⟩
  few := ⟨Nat.lt_of_lt_of_le h.few.1 e.few, hf⟩
  one := by rw [icount, e.dw, (e.row 1 h.few.1).1]; exact h.one
  slot := hj
  nil := (e.cell 0 h.room.1).trans h.nil
  made r hr := by
    rcases hr with rfl | ⟨i, rfl⟩
    · exact (e.entry (h.made 0 (.inl rfl))).2.2
    · refine (hm i).elim (fun e' => ?_) id
      rw [e']; exact (e.entry (h.made _ (.inr ⟨i, rfl⟩))).2.2
  inst I hI := (hn I hI).elim (fun hI => by
    obtain ⟨h1, h2⟩ := h.inst I hI
    simp only [icount, (e.row I hI).1, (e.row I hI).2, e.dw]
    exact ⟨e.made _ h1, (e.entry (h.made _ h1)).1.trans h2⟩) id
  memo i hi := (hk i).elim (fun ⟨e1, e2⟩ => by
    rw [e1] at hi
    obtain ⟨h1, h2, h3⟩ := h.memo i hi
    rw [e1, e2]
    exact ⟨e.made _ h1, Nat.lt_of_lt_of_le h2 e.few, e.reads h h2 (h.made _ h1) h3⟩) id

theorem lists' (h : Lists m) (hi : LInv m') (hr : Levels.next m' ≤ maxRoom)
    (hf : Levels.ninst m' = Levels.ninst m) (hj : ∀ i, rd m' .lj i = rd m .lj i)
    (hm : ∀ i, rd m' .lx i = rd m .lx i ∨ Entry m' (Levels.next m') (rd m' .lx i))
    (hk : ∀ i, rd m' .lk i = rd m .lk i ∧ rd m' .lr i = rd m .lr i ∨ Row m' (rd m' .lk i) (rd m' .lr i)) :
    Lists m' :=
  e.lists h hi hr (hf ▸ h.few.2) (fun i => by rw [hf, hj]; exact h.slot i) (fun _ hI => .inl (hf ▸ hI)) hm hk

end Ext

theorem Lists.instOk (h : Lists m) (hI : I < ninst m) : InstOk m I := fun j h1 h2 => by
  obtain ⟨h3, h4⟩ := h.inst I hI
  have := (h.made _ h3).2 (j - 1) (by omega)
  rwa [show j - 1 + 1 = j by omega] at this

theorem LStep.lists (S : LStep m m') (h : Lists m) : Lists m' :=
  S.ext.lists' h S.inv (Nat.le_trans (Nat.le_of_eq (S.other .gl 33 rfl (by decide))) h.room.2)
    (S.other .gl 34 rfl (by decide)) (fun i => S.other _ _ rfl (by simp)) (fun i => .inl (S.other _ _ rfl (by simp)))
    fun i => .inl ⟨S.other _ _ rfl (by simp), S.other _ _ rfl (by simp)⟩

theorem LInv.of_eq (h : LInv m) (hc : ∀ c i, c.isLev = true → rd m' c i = rd m c i) (g : count m' = count m) :
    LInv m' ∧ ∀ i, lev m' i = lev m i := by
  have l : ∀ i, lev m' i = lev m i := fun i => tr_congr fun j _ => hc .ln j rfl
  refine ⟨⟨g ▸ h.pos, fun i hi => ?_, fun i => ?_, fun i hi => ?_⟩, l⟩
  · exact (h.good i (g ▸ hi)).of_eq (fun _ _ => hc _ _ rfl) (hc _ _ rfl) (hc _ _ rfl)
  · rw [hc .lo _ rfl, g]; exact h.slot i
  · rw [hc .lm _ rfl] at hi ⊢; rw [hc .ov _ rfl]
    exact (h.memo i hi).of_step (Nat.le_of_eq g.symm) fun i _ => l i

theorem Lists.marked (h : Lists m) (i v : Nat) : Ext m (wr m .lz i v) ∧ Lists (wr m .lz i v) := by
  have q : ∀ c j, c ≠ .lz → rd (wr m .lz i v) c j = rd m c j := fun c j hc => rd_wr_col hc _ _ _ _
  have l : ∀ c, Levels.lev (wr m .lz i v) c = Levels.lev m c := fun c => tr_congr fun j _ => q .ln j (by decide)
  have g : Levels.count (wr m .lz i v) = Levels.count m := q _ _ (by decide)
  have S : LStep m (wr m .lz i v) := ⟨⟨g ▸ h.lev.pos, fun c hc => (h.lev.good c (g ▸ hc)).of_eq (fun _ _ => q _ _ (by decide)) (q _ _ (by decide)) (q _ _ (by decide)),
    fun j => by rw [q _ _ (by decide), g]; exact h.lev.slot j, fun j hj => by
      rw [q _ _ (by decide)] at hj ⊢; rw [q _ _ (by decide)]
      exact (h.lev.memo j hj).of_step (Nat.le_of_eq g.symm) fun c _ => l c⟩, Nat.le_of_eq g.symm, fun c _ => l c, fun c j hc _ => q c j (by rintro rfl; cases hc)⟩
  exact ⟨S.ext, S.lists h⟩

theorem Lists.write (h : Lists m) {i v : Nat} (h1 : next m ≤ i) (h2 : i < 2 ^ 32) :
    Ext m (wr m .li i v) ∧ Lists (wr m .li i v) := by
  have q : ∀ c j, c ≠ .li → rd (wr m .li i v) c j = rd m c j := fun c j hc => rd_wr_col hc _ _ _ _
  obtain ⟨hl, l⟩ := h.lev.of_eq (m' := wr m .li i v) (fun c j hc => q c j (by rintro rfl; cases hc)) (q _ _ (by decide))
  have e : Ext m (wr m .li i v) := {
    count := Nat.le_of_eq (q _ _ (by decide)).symm
    lev := fun c _ => l c
    next := Nat.le_of_eq (q _ _ (by decide)).symm
    made := fun r hr => hr.imp id fun ⟨j, h⟩ => ⟨j, (q _ _ (by decide)).trans h⟩
    cell := fun j hj => rd_wr_ne _ _ _ (by omega)
    few := Nat.le_of_eq (q _ _ (by decide)).symm
    row := fun _ _ => ⟨q _ _ (by decide), q _ _ (by decide)⟩
    other := fun c j hc _ => q c j (by rintro rfl; cases hc) }
  exact ⟨e, e.lists' h hl (by rw [next, q _ _ (by decide)]; exact h.room.2) (q _ _ (by decide))
    (fun j => q _ _ (by decide)) (fun j => .inl (q _ _ (by decide)))
    fun j => .inl ⟨q _ _ (by decide), q _ _ (by decide)⟩⟩

theorem Lists.insert (h : Lists m) {s k : Nat} (hs : rd m .lx s = 0) (hk : next m < k ∧ k ≤ maxRoom)
    (hn : Entry m k (next m)) : let m' := wr (wr m .lx s (next m)) .gl 33 k
    Ext m m' ∧ Lists m' ∧ Made m' (next m) := by
  intro m'
  have hr := h.room
  simp only [maxRoom] at hr hk
  have q : ∀ c j, c ≠ .lx → c ≠ .gl → rd m' c j = rd m c j := fun c j h1 h2 => by simp [m', rd_wr, h1, h2]
  have g : ∀ j, j % 2 ^ 32 ≠ 33 → rd m' .gl j = rd m .gl j := fun j h1 => by
    simp only [m', rd_wr, true_and, reduceCtorEq, false_and, ite_false]; rw [ite_eq_right (by omega)]
  have gn : next m' = k := by simp [m', rd_wr, Col.size, next]; omega
  have x : ∀ j, rd m' .lx j = if j % 2 ^ 32 = s % 2 ^ 32 then next m else rd m .lx j := fun j => by
    simp only [m', rd_wr, reduceCtorEq, false_and, ite_false, true_and, Col.size]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rfl
  obtain ⟨hl, l⟩ := h.lev.of_eq (m' := m') (fun c j hc => q c j (by rintro rfl; cases hc) (by rintro rfl; cases hc))
    (g _ (by decide))
  have e : Ext m m' := {
    count := Nat.le_of_eq (g 32 (by decide)).symm
    lev := fun c _ => l c
    next := by rw [gn]; omega
    made := fun r hr => by
      rcases hr with h' | ⟨j, h'⟩
      · exact .inl h'
      by_cases hj : j % 2 ^ 32 = s % 2 ^ 32
      · have : rd m .lx j = rd m .lx s := by unfold rd; rw [hj]
        exact .inl (h'.symm.trans (this.trans hs))
      · exact .inr ⟨j, by rw [x, ite_eq_right hj]; exact h'⟩
    cell := fun j _ => q _ _ (by decide) (by decide)
    few := Nat.le_of_eq (g 34 (by decide)).symm
    row := fun _ _ => ⟨q _ _ (by decide) (by decide), q _ _ (by decide) (by decide)⟩
    other := fun c j hc hg => by
      by_cases h : c = .gl
      · subst h; exact g j (by have := hg rfl; omega)
      · exact q c j (by rintro rfl; cases hc) h }
  refine ⟨e, e.lists' h hl (by rw [gn]; exact hk.2) (g 34 (by decide)) (fun j => q _ _ (by decide) (by decide)) (fun j => ?_)
    fun j => .inl ⟨q _ _ (by decide) (by decide), q _ _ (by decide) (by decide)⟩, .inr ⟨s, by rw [x, ite_eq_left rfl]⟩⟩
  rw [x]; split
  · refine .inr ?_
    unfold Entry at hn ⊢
    simp only [gn, q .li _ (by decide) (by decide), g 32 (by decide)]; exact hn
  · exact .inl rfl

theorem Lists.remember (h : Lists m) {s w r : Nat} (hw : w < 2 ^ 64) (hr : r < 2 ^ 32) (hn : Row m w r) :
    let m' := wr (wr m .lk s w) .lr s r
    Ext m m' ∧ Lists m' := by
  intro m'
  have q : ∀ c j, c ≠ .lk → c ≠ .lr → rd m' c j = rd m c j := fun c j h1 h2 => by simp [m', rd_wr, h1, h2]
  obtain ⟨hl, l⟩ := h.lev.of_eq (m' := m') (fun c j hc => q c j (by rintro rfl; cases hc) (by rintro rfl; cases hc))
    (q _ _ (by decide) (by decide))
  have e : Ext m m' := {
    count := Nat.le_of_eq (q _ _ (by decide) (by decide)).symm
    lev := fun c _ => l c
    next := Nat.le_of_eq (q _ _ (by decide) (by decide)).symm
    made := fun r hr => hr.imp id fun ⟨j, h⟩ => ⟨j, (q _ _ (by decide) (by decide)).trans h⟩
    cell := fun j _ => q _ _ (by decide) (by decide)
    few := Nat.le_of_eq (q _ _ (by decide) (by decide)).symm
    row := fun _ _ => ⟨q _ _ (by decide) (by decide), q _ _ (by decide) (by decide)⟩
    other := fun c j hc _ => q c j (by rintro rfl; cases hc) (by rintro rfl; cases hc) }
  refine ⟨e, e.lists' h hl (by rw [next, q _ _ (by decide) (by decide)]; exact h.room.2)
    (q _ _ (by decide) (by decide)) (fun j => q _ _ (by decide) (by decide))
    (fun j => .inl (q _ _ (by decide) (by decide))) fun j => ?_⟩
  by_cases hj : j % 2 ^ 32 = s % 2 ^ 32
  · refine .inr ?_
    have e1 : rd m' .lk j = w := by
      simp only [m', rd_wr, true_and, reduceCtorEq, false_and, ite_false, Col.size]; rw [ite_eq_left hj]; exact Nat.mod_eq_of_lt hw
    have e2 : rd m' .lr j = r := by
      simp only [m', rd_wr, true_and, reduceCtorEq, false_and, ite_false, Col.size]; rw [ite_eq_left hj]; exact Nat.mod_eq_of_lt hr
    rw [e1, e2]
    exact ⟨e.made _ hn.1, Nat.lt_of_lt_of_le hn.2.1 e.few, e.reads h hn.2.1 (h.made _ hn.1) hn.2.2⟩
  · exact .inl (by constructor <;> simp only [m', rd_wr, true_and, reduceCtorEq, false_and, ite_false] <;> rw [ite_eq_right hj])

structure Given (m : Mem) (d : Nat) (Q : Nat → Lv → Prop) (r : Nat) : Prop where
  count : rd m .li r = d
  lev : ∀ j < d, rd m .li (r + (j + 1)) < Levels.count m ∧ Q j (Levels.lev m (rd m .li (r + (j + 1))))

theorem fill_ok {Q : Nat → Lv → Prop} {body : Stmt} {d : Nat} (h : Lists m) (hr : next m + d < maxRoom) {v : Loc}
    (v4 : v 4 = d) (v5 : v 5 = next m)
    (hb : ∀ k ≤ n, ∀ m₁ w, Ext m m₁ → Lists m₁ → (∀ i ≤ 5, w i = v i) → 0 < w 6 → w 6 ≤ d →
      wp prog (fun _ => True) k body (fun m₂ w' => LStep m₁ m₂ ∧ w' 8 < count m₂ ∧ Q (w 6 - 1) (lev m₂ (w' 8)) ∧
        ∀ i ≤ 6, w' i = w i) m₁ w) :
    wp prog (fun _ => True) n (fill body) (fun m' v' => (∀ i ≤ 5, v' i = v i) ∧ Ext m m' ∧ Lists m' ∧
      next m' = next m ∧ Given m' d Q (next m)) m v := by
  simp only [maxRoom] at hr
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' v' => (∀ i ≤ 5, v' i = v i) ∧ Ext m m' ∧ Lists m' ∧
    next m' = next m ∧ v' 6 ≤ d ∧ ∀ j < v' 6, rd m' .li (next m + (j + 1)) < count m' ∧
      Q j (lev m' (rd m' .li (next m + (j + 1))))) ?_ ?_ ?_)))))
  · refine ⟨fun i hi => ?_, .refl m, h, rfl, ?_, fun j hj => ?_⟩
    · simp only [set]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp [set, Exp.eval]
    · simp [set, Exp.eval] at hj
  · rintro k hk m₁ w ⟨k5, e, h₁, hn, k6, kj⟩ hc
    have w4 := (k5 4 (by decide)).trans v4
    evloc [w4] at hc
    refine wp_seq (wp_set (wp_seq ?_))
    have a6 : (w 6 + 1) % 2 ^ 64 = w 6 + 1 := by omega
    evloc [a6]
    refine wp_mono (hb k hk m₁ _ e h₁ (fun i hi => ?_) ?_ ?_) ?_
    · simp only [set]; rw [ite_eq_right (by omega)]; exact k5 i hi
    · simp only [set, ite_true]; omega
    · simp only [set, ite_true]; omega
    rintro m₂ x ⟨S, hr₂, hq, x6⟩
    have h₂ := S.lists h₁
    have n₂ : next m₂ = next m := (S.other .gl 33 rfl (by decide)).trans hn
    have y6 : x 6 = w 6 + 1 := by rw [x6 6 (by decide)]; simp only [set, ite_true]
    have y5 : ∀ i ≤ 5, x i = v i := fun i hi => by
      rw [x6 i (by omega)]; simp only [set]; rw [ite_eq_right (by omega)]; exact k5 i hi
    simp only [set, ite_true, Nat.add_sub_cancel] at hq
    refine wp_seq (wp_store (wp_seq (wp_set (wp_set ?_))))
    locals
    rw [y5 5 (by decide), v5, y6, show (next m + (w 6 + 1)) % 2 ^ 64 = next m + (w 6 + 1) by omega]
    generalize hx : x 8 = r at hr₂ hq ⊢
    have hr32 : r < 2 ^ 32 := by have := h₂.lev.pos; omega
    obtain ⟨e₃, h₃⟩ := h₂.write (i := next m + (w 6 + 1)) (v := r) (by omega) (by omega)
    generalize hm : wr m₂ .li _ r = m₃ at e₃ h₃ ⊢
    have cl : ∀ j, rd m₃ .li j = if j % 2 ^ 32 = (next m + (w 6 + 1)) % 2 ^ 32 then r else rd m₂ .li j := fun j => by
      subst hm; simp only [rd_wr, true_and, Col.size, Nat.mod_eq_of_lt hr32]
    refine ⟨fun i hi => ?_, e.trans (S.ext.trans e₃), h₃, by subst hm; rw [next, rd_wr_col (by decide)]; exact n₂,
      by omega, fun j hj => ?_⟩
    · simp only [show i ≠ 7 by omega, ite_false]; exact y5 i hi
    · rw [cl]
      by_cases hj' : j = w 6
      · subst hj'
        rw [ite_eq_left rfl, e₃.lev _ hr₂]
        exact ⟨Nat.lt_of_lt_of_le hr₂ e₃.count, hq⟩
      · rw [ite_eq_right (by omega), S.other .li _ rfl (by simp)]
        obtain ⟨h5, h6⟩ := kj j (by omega)
        rw [e₃.lev _ (Nat.lt_of_lt_of_le h5 S.count), S.lev _ h5]
        exact ⟨Nat.lt_of_lt_of_le h5 (Nat.le_trans S.count e₃.count), h6⟩
  · rintro m₁ w ⟨k5, e, h₁, hn, k6, kj⟩ hc
    have w4 := (k5 4 (by decide)).trans v4
    have w5 := (k5 5 (by decide)).trans v5
    evloc [w4] at hc
    refine wp_store ?_
    evloc [w4, w5]
    obtain ⟨e₃, h₃⟩ := h₁.write (i := next m) (v := d) (by omega) (by omega)
    generalize hm : wr m₁ .li _ _ = m₃ at e₃ h₃ ⊢
    have c0 : rd m₃ .li (next m) = d := by
      subst hm; rw [rd_wr_same]; exact Nat.mod_eq_of_lt (show d < 2 ^ 32 by omega)
    refine ⟨k5, e.trans e₃, h₃, by subst hm; rw [next, rd_wr_col (by decide)]; exact hn, c0, fun j hj => ?_⟩
    have : rd m₃ .li (next m + (j + 1)) = rd m₁ .li (next m + (j + 1)) := by subst hm; exact rd_wr_ne _ _ _ (by omega)
    obtain ⟨h5, h6⟩ := kj j (by omega)
    rw [this, e₃.lev _ h5]; exact ⟨Nat.lt_of_lt_of_le h5 e₃.count, h6⟩

theorem Reads.cut (h : Reads m I l r) : Reads m I (l % 2 ^ 32) r := by
  have c : ∀ j, rd m .dw (l % 2 ^ 32 + j) = rd m .dw (l + j) := fun j => by unfold rd; congr 2; omega
  have c0 := c 0
  unfold Reads
  simp only [c, Nat.add_zero] at c0 ⊢
  rw [c0]; exact h

theorem seek_ok (h : Lists m) {Q : Nat → Lv → Prop} {d : Nat} (hr : next m + d < maxRoom)
    (hn : Given m d Q (next m)) {v : Loc} (v4 : v 4 = d) (v5 : v 5 = next m) (v10 : v 10 = 0) :
    wp prog (fun _ => True) n seek (fun m' v' => (∀ i ≤ 5, v' i = v i) ∧ Ext m m' ∧ Lists m' ∧ Made m' (v' 10) ∧
      Given m' d Q (v' 10)) m v := by
  have hp := h.room.1
  simp only [maxRoom] at hr
  refine wp_loop (fun m' v' => (∀ i ≤ 5, v' i = v i) ∧ (v' 10 = 0 ∧ m' = m ∨ v' 10 ≠ 0 ∧ Ext m m' ∧ Lists m' ∧
    Made m' (v' 10) ∧ Given m' d Q (v' 10))) ⟨fun _ _ => rfl, .inl ⟨v10, rfl⟩⟩ ?_ ?_
  · rintro j - m₁ w ⟨k5, h10⟩ hc
    evloc at hc
    obtain ⟨-, rfl⟩ := h10.resolve_right fun h => h.1 hc
    have w4 := (k5 4 (by decide)).trans v4
    have w5 := (k5 5 (by decide)).trans v5
    refine wp_seq (wp_set (wp_ite (fun h1 => wp_seq (wp_stow fun z => wp_seq (wp_store (wp_set ?_))))
      fun h1 => wp_seq (wp_set (wp_seq ?_))))
    · locals
      rw [w4, w5, show ((next m₁ + d) % 2 ^ 64 + 1) % 2 ^ 64 = next m₁ + d + 1 by omega]
      obtain ⟨e₀, h₀⟩ := h.marked z 1
      have p : ∀ c i, c ≠ .lz → rd (wr m₁ .lz z 1) c i = rd m₁ c i := fun c i hc => rd_wr_col hc _ _ _ _
      have pn : next (wr m₁ .lz z 1) = next m₁ := p _ _ (by decide)
      have hn : Given (wr m₁ .lz z 1) d Q (next m₁) := ⟨(p _ _ (by decide)).trans hn.count, fun j hj => by
        obtain ⟨b1, b2⟩ := hn.lev j hj
        rw [p _ _ (by decide), e₀.lev _ b1]; exact ⟨Nat.lt_of_lt_of_le b1 e₀.count, b2⟩⟩
      obtain ⟨a1, a2, a3⟩ := h₀.insert (k := next m₁ + d + 1) ((p _ _ (by decide)).trans h1) ⟨by omega, by simp only [maxRoom]; omega⟩
        (pn.symm ▸ ⟨by rw [hn.count]; omega, fun j hj => (hn.lev j (hn.count ▸ hj)).1⟩)
      rw [pn] at a1 a2 a3
      refine ⟨fun i hi => ?_, .inr ⟨by omega, e₀.trans a1, a2, a3, ?_⟩⟩
      · simp only [show i ≠ 10 by omega, show i ≠ 11 by omega, ite_false]; exact k5 i hi
      · generalize hm : wr (wr (wr m₁ .lz z 1) .lx _ _) .gl 33 _ = m' at a1 a2 a3 ⊢
        have q : ∀ i, rd m' .li i = rd (wr m₁ .lz z 1) .li i := fun i => by subst hm; simp [rd_wr]
        refine ⟨(q _).trans hn.count, fun j hj => ?_⟩
        obtain ⟨b1, b2⟩ := hn.lev j hj
        rw [q, a1.lev _ b1]; exact ⟨Nat.lt_of_lt_of_le b1 a1.count, b2⟩
    · refine wp_loop (fun m' v' => m' = m₁ ∧ (∀ i ≤ 5, v' i = v i) ∧ v' 10 = 0 ∧ v' 11 = rd m₁ .lx (w 9) ∧ v' 6 ≤ d + 1 ∧
        ∀ j < v' 6, rd m₁ .li (rd m₁ .lx (w 9) + j) = rd m₁ .li (next m₁ + j)) ?_ ?_ ?_
      · locals
        exact ⟨trivial, fun i hi => by simp only [show i ≠ 6 by omega, show i ≠ 11 by omega, ite_false]; exact k5 i hi,
          hc, trivial, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · rintro j - m₂ x ⟨rfl, x5, x10, x11, x6, xj⟩ ⟨c1, c2⟩
        have y4 := (x5 4 (by decide)).trans v4
        have y5 := (x5 5 (by decide)).trans v5
        have hx : rd m₂ .lx (w 9) < 2 ^ 32 := rd_lt m₂ .lx _
        evloc [y4, y5, x11] at c1 c2
        refine wp_set ?_
        locals
        rw [Nat.mod_eq_of_lt (show x 6 + 1 < 2 ^ 64 by omega)]
        refine ⟨trivial, fun i hi => ?_, x10, x11, by omega, fun j hj => ?_⟩
        · simp only [show i ≠ 6 by omega, ite_false]; exact x5 i hi
        · by_cases hj' : j = x 6
          · subst hj'
            rwa [Nat.mod_eq_of_lt (show rd m₂ .lx (w 9) + x 6 < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show next m₂ + x 6 < 2 ^ 64 by omega)] at c2
          · exact xj j (by omega)
      · rintro m₂ x ⟨rfl, x5, x10, x11, x6, xj⟩ -
        have y4 := (x5 4 (by decide)).trans v4
        refine wp_ite (fun h2 => wp_set ?_) fun h2 => wp_set ?_ <;> locals
        · rw [y4] at h2
          refine ⟨fun i hi => ?_, .inr ⟨x11 ▸ h1, .refl _, h, x11 ▸ .inr ⟨_, rfl⟩, ?_⟩⟩
          · simp only [show i ≠ 10 by omega, ite_false]; exact x5 i hi
          · rw [x11]
            exact ⟨(xj 0 (by omega)).trans hn.count, fun j hj => by rw [xj (j + 1) (by omega)]; exact hn.lev j hj⟩
        · refine ⟨fun i hi => ?_, .inl ⟨x10, trivial⟩⟩
          simp only [show i ≠ 9 by omega, ite_false]; exact x5 i hi
  · rintro m₁ w ⟨k5, h10⟩ hc
    evloc at hc
    exact ⟨k5, (h10.resolve_left fun h => hc h.1).2⟩

theorem put_ok {Q : Nat → Lv → Prop} {body : Stmt} {d : Nat} (h : Lists m) {v : Loc} (v4 : v 4 = d) (hd : d < 2 ^ 32)
    (hb : ∀ k ≤ n, ∀ m₁ w, Ext m m₁ → Lists m₁ → (∀ i ≤ 4, w i = v i) → 0 < w 6 → w 6 ≤ d →
      wp prog (fun _ => True) k body (fun m₂ w' => LStep m₁ m₂ ∧ w' 8 < count m₂ ∧ Q (w 6 - 1) (lev m₂ (w' 8)) ∧
        ∀ i ≤ 6, w' i = w i) m₁ w) :
    wp prog (fun _ => True) n (put body) (fun m' v' => (∀ i ≤ 4, v' i = v i) ∧ Ext m m' ∧ Lists m' ∧
      Made m' (v' 10) ∧ Given m' d Q (v' 10)) m v := by
  have hr := h.room.2
  simp only [maxRoom] at hr
  refine wp_seq (wp_set (wp_seq (wp_need fun h1 => wp_seq ?_)))
  evloc [v4] at h1 ⊢
  rw [Nat.mod_eq_of_lt (show next m + d < 2 ^ 64 by omega)] at h1
  have s4 : ∀ i ≤ 4, set v 5 (rd m .gl 33) i = v i := fun i hi => by simp only [set]; rw [ite_eq_right (by omega)]
  refine wp_mono (fill_ok (d := d) (Q := Q) h h1 ((s4 4 (by decide)).trans v4) (by simp only [set, ite_true])
    fun k hk m₁ w e h₁ k5 => hb k hk m₁ w e h₁ fun i hi => (k5 i (by omega)).trans (s4 i hi)) ?_
  rintro m₁ w ⟨k5, e, h₁, hn, H⟩
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  refine wp_mono (seek_ok (d := d) (Q := Q) h₁ (hn ▸ h1) (hn ▸ H) ?_ ?_ ?_) ?_
  · simp only [set, Nat.reduceEqDiff, ite_false]; exact (k5 4 (by decide)).trans ((s4 4 (by decide)).trans v4)
  · simp only [set, Nat.reduceEqDiff, ite_false]
    exact (k5 5 (by decide)).trans (by simp only [set, ite_true]; exact hn.symm)
  · evloc
  rintro m₂ x ⟨x5, e₂, h₂, x1, x2⟩
  refine ⟨fun i hi => ?_, e.trans e₂, h₂, x1, x2⟩
  rw [x5 i (by omega)]; simp only [set]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact (k5 i (by omega)).trans (s4 i hi)

theorem lrow_ok {c : Nat} (h : Lists m) (hc : c < 2 ^ 32) :
    Runs n .lrow [c] m fun m' r => Ext m m' ∧ Lists m' ∧ Made m' r := by
  refine wp_seq (wp_set (wp_seq (wp_mono (put_ok (Q := fun _ _ => True) (d := c) h ?_ hc fun k _ m₁ w _ h₁ _ _ _ => ?_) ?_)))
  · rfl
  · refine wp_seq (wp_set (wp_need fun h2 => ?_))
    evloc at h2 ⊢
    exact ⟨.refl h₁.lev, h2, trivial, fun i hi => ite_eq_right (by omega)⟩
  · rintro m₁ w ⟨-, e, h₁, hr, -⟩
    refine wp_set ⟨e, h₁, ?_⟩
    evloc; exact hr

end Levels

end Soulgem.R
