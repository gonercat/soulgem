module

public import Soulgem.Checker.Infer.Frame
public import Soulgem.Checker.Infer.Forms
public import Soulgem.Checker.Evaluate.Reset
public import Soulgem.Checker.Levels.Prog
public import Soulgem.Checker.Infer.Prog

/-! Holds at every moment of a run, also after a refusal: no table holds a scope number that is still to be given, and the
level hash tables are empty beyond their size and wherever no write is marked. -/

@[expose] public section

namespace Soulgem.R

def stampCols : List Col := [.sp, .fk, .xk, .gt]
def numCols : List Col := .ik :: stampCols
def levTables : List (Col × Nat) := [(.lo, 16), (.lm, 14), (.lx, 19), (.lk, 12), (.lj, 18)]
def markCols : List Col := .lz :: levTables.map (·.1)

def Marked (m : Mem) : Prop := ∀ p ∈ levTables, ∀ i, rd m p.1 i ≠ 0 → i % 2 ^ 32 < 2 ^ p.2 ∧ rd m .lz (i % 2 ^ 32 / 2 ^ 7) ≠ 0

structure Sure (m : Mem) : Prop where
  last : ser m < 2 ^ 32
  first : epoch m ≤ ser m
  old : ∀ c ∈ numCols, ∀ i, rd m c i ≤ ser m
  rows : rd m .gl 64 ≤ ser m ∧ rd m .gl 99 ≤ ser m
  slots : 2 ≤ rd m .gl 5 * 7 / 8 ∧ rd m .gl 5 < 2 ^ 31
  tables : Marked m

theorem Marked.congr {m m' : Mem} (h : Marked m) (e : ∀ c ∈ markCols, ∀ i, rd m' c i = rd m c i) : Marked m' := fun p hp i => by
  rw [e _ (.tail _ (List.mem_map_of_mem hp)), e _ (.head _)]; exact h p hp i

theorem Sure.congr {m m' : Mem} (h : Sure m) (e : ∀ c, c = .gl ∨ c ∈ numCols ∨ c ∈ markCols → ∀ i, rd m' c i = rd m c i) : Sure m' := by
  have s : ser m' = ser m := e .gl (.inl rfl) 2
  have g := e .gl (.inl rfl)
  exact ⟨s ▸ h.last, by rw [s, show epoch m' = epoch m from g 4]; exact h.first, fun c hc i => by rw [s, e c (.inr (.inl hc))]; exact h.old c hc i,
    by rw [s, g, g]; exact h.rows, by rw [g]; exact h.slots, h.tables.congr fun c hc => e c (.inr (.inr hc))⟩

def isLast : Exp → Bool
  | .load .gl (.lit k) => k == 2 || k == 4
  | _ => false

def sureStore (c : Col) (i e : Exp) : Bool :=
  if c = .gl then
    match i with
    | .lit k => k < 2 ^ 32 && !([2, 4, 5].contains k) && (!([64, 99].contains k) || isLast e || e = .lit 0)
    | _ => false
  else if c ∈ numCols then isLast e
  else !markCols.contains c

def Stmt.sure (F : List Stmt) : Stmt → Bool := all (fun
  | store c i e => sureStore c i e
  | _ => true) F.contains

variable {m m' : Mem} {P : Fn → Stmt} {n : Nat} {l : Loc}

theorem Sure.of (h : Sure m) (hs : ser m ≤ ser m' ∧ ser m' < 2 ^ 32) (he : epoch m' ≤ ser m')
    (ho : ∀ c ∈ numCols, ∀ i, rd m' c i = rd m c i ∨ rd m' c i ≤ ser m')
    (hr : ∀ i, i = 64 ∨ i = 99 → rd m' .gl i = rd m .gl i ∨ rd m' .gl i ≤ ser m') (h5 : rd m' .gl 5 = rd m .gl 5)
    (ht : Marked m') : Sure m' where
  last := hs.2
  first := he
  old c hc i := (ho c hc i).elim (fun e => e ▸ Nat.le_trans (h.old c hc i) hs.1) id
  rows := ⟨(hr 64 (.inl rfl)).elim (fun e => e ▸ Nat.le_trans h.rows.1 hs.1) id,
    (hr 99 (.inr rfl)).elim (fun e => e ▸ Nat.le_trans h.rows.2 hs.1) id⟩
  slots := h5 ▸ h.slots
  tables := ht

theorem mark_ne {c : Col} (hc : c ∈ markCols) : c ≠ .gl ∧ c ∉ numCols := by revert c; decide

theorem isLast_le (h : Sure m) {e : Exp} (he : isLast e = true) : e.eval m l ≤ ser m := by
  unfold isLast at he
  split at he
  · next k =>
    simp only [Bool.or_eq_true, beq_iff_eq] at he
    rcases he with rfl | rfl
    · exact Nat.le_refl _
    · exact h.first
  · cases he

theorem sure_store (h : Sure m) {c : Col} {i e : Exp} (hs : sureStore c i e = true) :
    Sure (wr m c (i.eval m l) (e.eval m l)) := by
  unfold sureStore at hs
  split at hs
  · next hc =>
    subst hc
    split at hs
    · next k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, List.contains_eq_mem,
        decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hs
      have q : ∀ j < 2 ^ 32, j ≠ k → rd (wr m .gl ((Exp.lit k).eval m l) (e.eval m l)) .gl j = rd m .gl j := fun j hj hn =>
        rd_wr_ne _ _ _ (by show j % _ ≠ k % _; omega)
      have qc : ∀ c, c ≠ .gl → ∀ j, rd (wr m .gl ((Exp.lit k).eval m l) (e.eval m l)) c j = rd m c j := fun c hc j => rd_wr_col hc ..
      have s : ser (wr m .gl ((Exp.lit k).eval m l) (e.eval m l)) = ser m := q 2 (by decide) (Ne.symm h2)
      refine h.of ⟨Nat.le_of_eq s.symm, s ▸ h.last⟩ (by rw [s, epoch, q 4 (by decide) (Ne.symm h3)]; exact h.first)
        (fun c hc i => .inl (qc c (by rintro rfl; revert hc; decide) i)) (fun j hj => ?_) (q 5 (by decide) (Ne.symm h4))
        (h.tables.congr fun c hc => qc c (mark_ne hc).1)
      by_cases e' : j = k
      · subst e'
        refine .inr ?_
        rw [s]
        have : rd (wr m .gl ((Exp.lit j).eval m l) (e.eval m l)) .gl j = e.eval m l % Col.size .gl := rd_wr_same ..
        rw [this]
        refine Nat.le_trans (Nat.mod_le _ _) ?_
        rcases h5 with (h5 | h5) | h5
        · exact absurd hj (by omega)
        · exact isLast_le h h5
        · subst h5; exact Nat.zero_le _
      · exact .inl (q j (by rcases hj with rfl | rfl <;> decide) e')
    · cases hs
  · next hc =>
    have g : ∀ j, rd (wr m c (i.eval m l) (e.eval m l)) .gl j = rd m .gl j := fun j => rd_wr_col (Ne.symm hc) ..
    have s : ser (wr m c (i.eval m l) (e.eval m l)) = ser m := g 2
    have mk := h.of (m' := wr m c (i.eval m l) (e.eval m l)) ⟨Nat.le_of_eq s.symm, s ▸ h.last⟩ (by rw [s, epoch, g]; exact h.first)
    split at hs
    · next hc' =>
      refine mk (fun d hd j => ?_) (fun j _ => .inl (g j)) (g 5) (h.tables.congr fun d hd i => rd_wr_col (by rintro rfl; exact (mark_ne hd).2 hc') ..)
      by_cases e' : d = c ∧ j % 2 ^ 32 = i.eval m l % 2 ^ 32
      · rw [rd_wr, ite_eq_left e', s]
        exact .inr (Nat.le_trans (Nat.mod_le _ _) (isLast_le h hs))
      · rw [rd_wr, ite_eq_right e']; exact .inl rfl
    · next hc' =>
      refine mk (fun d hd j => .inl (rd_wr_col (by rintro rfl; exact hc' hd) ..)) (fun j _ => .inl (g j)) (g 5) (h.tables.congr fun d hd j => rd_wr_col ?_ ..)
      rintro rfl; simp [hd] at hs

def AllSure (P : Fn → Stmt) (S : List Fn) (F : List Stmt) : Prop := ∀ f ∈ S, (P f).sure F = true ∧ ∀ g ∈ (P f).calls, g ∈ S

def KeepsSure (P : Fn → Stmt) (s : Stmt) : Prop := ∀ n m l, Sure m → wp P Sure n s (fun m' _ => Sure m') m l

theorem sure_exec {S : List Fn} {F : List Stmt} (hS : AllSure P S F) (hF : ∀ s ∈ F, KeepsSure P s) (n : Nat) (s : Stmt)
    (h1 : s.sure F = true) (h2 : ∀ g ∈ s.calls, g ∈ S) (m : Mem) (l : Loc) (hm : Sure m) : ∀ m' ∈ (s.exec P n m l).mem, Sure m' :=
  wp_mem.1 (wp_calls hS (fun h j => sure_store j h) id h1 h2 hm fun t ht k _ _ => hF t (List.contains_iff_mem.1 ht) k _ _)

theorem ser_wr {c : Col} {i v : Nat} (h : c ≠ .gl) : ser (wr m c i v) = ser m := rd_wr_col (Ne.symm h) ..

theorem Sure.plain (h : Sure m) {c : Col} {i v : Nat} (hc : (c ≠ .gl ∧ c ∉ numCols) ∧ c ∉ markCols := by decide) : Sure (wr m c i v) := by
  have g : ∀ j, rd (wr m c i v) .gl j = rd m .gl j := fun j => rd_wr_col (Ne.symm hc.1.1) ..
  have s := ser_wr (m := m) (i := i) (v := v) hc.1.1
  exact h.of ⟨Nat.le_of_eq s.symm, s ▸ h.last⟩ (by rw [s, epoch, g]; exact h.first)
    (fun d hd j => .inl (rd_wr_col (by rintro rfl; exact hc.1.2 hd) ..)) (fun j _ => .inl (g j)) (g 5) (h.tables.congr fun d hd j => rd_wr_col (by rintro rfl; exact hc.2 hd) ..)

theorem Sure.num (h : Sure m) {c : Col} {i v : Nat} (hv : v ≤ ser m) (hc : c ∈ numCols := by decide) : Sure (wr m c i v) := by
  have n : c ≠ .gl := by rintro rfl; revert hc; decide
  have g : ∀ j, rd (wr m c i v) .gl j = rd m .gl j := fun j => rd_wr_col (Ne.symm n) ..
  have s := ser_wr (m := m) (i := i) (v := v) n
  refine h.of ⟨Nat.le_of_eq s.symm, s ▸ h.last⟩ (by rw [s, epoch, g]; exact h.first)
    (fun d hd j => ?_) (fun j _ => .inl (g j)) (g 5) (h.tables.congr fun d hd j => rd_wr_col (by rintro rfl; exact (mark_ne hd).2 hc) ..)
  rw [rd_wr, s]
  split
  · exact .inr (Nat.le_trans (Nat.mod_le _ _) hv)
  · exact .inl rfl

theorem Sure.gl (h : Sure m) {k v : Nat} (hk : k < 2 ^ 32) (h2 : k = 2 → ser m ≤ v ∧ v < 2 ^ 32 := by omega) (h4 : k = 4 ∨ k = 64 ∨ k = 99 → v ≤ ser m := by omega)
    (h5 : k = 5 → 2 ≤ v * 7 / 8 ∧ v < 2 ^ 31 := by omega) : Sure (wr m .gl k v) := by
  have q : ∀ j < 2 ^ 32, rd (wr m .gl k v) .gl j = if j = k then v % 2 ^ 64 else rd m .gl j := fun j hj => by
    rw [rd_wr, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]; simp [Col.size]
  have c : ∀ c, c ≠ .gl → ∀ j, rd (wr m .gl k v) c j = rd m c j := fun c hc j => rd_wr_col hc ..
  have s : ser m ≤ ser (wr m .gl k v) ∧ ser (wr m .gl k v) < 2 ^ 32 := by
    unfold ser; rw [q 2 (by decide)]
    split
    · next e => have := h2 e.symm; rw [Nat.mod_eq_of_lt (by omega)]; exact this
    · exact ⟨Nat.le_refl _, h.last⟩
  have low : ∀ j < 2 ^ 32, (j = 4 ∨ j = 64 ∨ j = 99) → rd m .gl j ≤ ser m → rd (wr m .gl k v) .gl j ≤ ser (wr m .gl k v) := fun j hj a b => by
    rw [q j hj]
    split
    · next e => exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (h4 (e ▸ a)) s.1)
    · exact Nat.le_trans b s.1
  exact {
    last := s.2
    first := low 4 (by decide) (.inl rfl) h.first
    old := fun d hd j => by rw [c d (by rintro rfl; revert hd; decide)]; exact Nat.le_trans (h.old d hd j) s.1
    rows := ⟨low 64 (by decide) (.inr (.inl rfl)) h.rows.1, low 99 (by decide) (.inr (.inr rfl)) h.rows.2⟩
    slots := by
      rw [q 5 (by decide)]; split
      · next e => have := h5 e.symm; rw [Nat.mod_eq_of_lt (by omega)]; exact this
      · exact h.slots
    tables := h.tables.congr fun d hd => c d (mark_ne hd).1 }

theorem ser_gl {v : Nat} (h : v < 2 ^ 32) : ser (wr m .gl 2 v) = v := (rd_wr_same ..).trans (Nat.mod_eq_of_lt (Nat.lt_trans h (by decide)))
theorem ser_gl_ne {k v : Nat} (hk : k < 2 ^ 32) (h : k ≠ 2) : ser (wr m .gl k v) = ser m := rd_wr_ne _ _ _ (by show 2 % _ ≠ k % _; omega)

theorem wp_needSure {c : Cnd} {Q : Mem → Loc → Prop} (hm : Sure m) (h : c.holds m l → Q m l) : wp P Sure n (need c) Q m l :=
  wp_ite (fun h' => wp_skip (h h')) fun _ => wp_refuse hm

theorem last_next (h : Sure m) : ((C 2).add (.lit 1)).eval m l = ser m + 1 := by
  have := h.last
  exact Nat.mod_eq_of_lt (show ser m + 1 < 2 ^ 64 by omega)

theorem keeps_seen {s : Stmt} (h : s.sure [] = true) (h' : s.calls = []) : KeepsSure P s := fun n m l hm =>
  wp_mem.2 (sure_exec (S := []) (F := []) nofun nofun n s h (by rw [h']; nofun) m l hm)

theorem keeps_remember (r : Nat) : KeepsSure P (remember r) := fun n m l hm => by
  refine wp_seq (wp_needSure hm fun h => ?_)
  have h : l 1 ≤ ser m := Nat.le_of_not_lt h
  refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))))
  exact (hm.plain.num (by rw [ser_wr (by decide)]; exact h)).plain

theorem keeps_row (r t k v : Nat) : KeepsSure P (keepRow r t k v) := fun n m l hm => by
  refine wp_seq (wp_needSure hm fun h => ?_)
  have h : l k ≤ ser m := Nat.le_of_not_lt h
  refine wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))
  exact (hm.plain.num (by rw [ser_wr (by decide)]; exact h)).plain

theorem keeps_scope : KeepsSure P scopeP.add := fun n m l hm => by
  refine wp_seq (wp_set (wp_seq (wp_needSure hm fun h => ?_)))
  replace h : ((C 2).add (.lit 1)).eval m l < 2 ^ 32 ∧ l 0 < ((C 2).add (.lit 1)).eval m l := h
  rw [last_next hm] at h ⊢
  have h1 : ser m + 1 < 2 ^ 32 := h.1
  have h2 : l 0 < ser m + 1 := h.2
  refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))))))
  have a : Sure (wr m .gl 2 (ser m + 1)) := hm.gl (by decide) (fun _ => ⟨Nat.le_succ _, h1⟩)
  exact ((a.num (c := .sp) (by rw [ser_gl h1]; exact Nat.le_of_lt h2)).plain).plain

theorem keeps_instkey : KeepsSure P Levels.instkeyP.add := fun n m l hm => by
  refine wp_seq (wp_set (wp_seq (wp_needSure hm fun h => ?_)))
  have e : (Exp.add (C 2) (.lit 1)).eval m l = ser m + 1 := last_next hm
  have h1 : (Exp.add (C 2) (.lit 1)).eval m l < 2 ^ 32 := h
  rw [e] at h1 ⊢
  refine wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))
  have a : Sure (wr m .gl 2 (ser m + 1)) := hm.gl (by decide) (fun _ => ⟨Nat.le_succ _, h1⟩)
  exact a.num (c := .ik) (by rw [ser_gl h1]; exact Nat.le_refl _)

theorem keeps_enter : KeepsSure P enterP.numbers := fun n m l hm => by
  have go : ∀ l' : Loc, l' 5 < 2 ^ 63 → wp P Sure n (4 ≔ C 2 ⊞ #1 ;; need (&4 ⊞ &5 ≺ #(2 ^ 32)) ;; .store .gl #2 (C 2 ⊞ &5) ;; .store .vm &0 &4)
      (fun m' _ => Sure m') m l' := fun l' h5 => by
    refine wp_seq (wp_set (wp_seq (wp_needSure hm fun h => wp_seq (wp_store (wp_store ?_)))))
    have h1 : (((C 2).add (.lit 1)).eval m l' + l' 5) % 2 ^ 64 < 2 ^ 32 := h
    rw [last_next hm] at h1 ⊢
    have hs := hm.last
    have e : (Exp.add (C 2) (.var 5)).eval m (set l' 4 (ser m + 1)) = ser m + l' 5 := by
      show (ser m + l' 5) % 2 ^ 64 = _; omega
    rw [e]
    exact (hm.gl (k := 2) (by decide) (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).plain
  refine wp_ite (fun _ => wp_skip hm) fun _ => wp_seq (wp_set (wp_seq (wp_ite (fun _ => wp_set ?_) fun _ => wp_skip ?_)))
  · refine go _ ?_
    simp only [set, ite_true, Exp.eval, rangeE]
    omega
  · exact go _ (by show 32 < _; decide)

theorem keeps_anew : KeepsSure P resetP.anew := fun n m l hm => by
  refine wp_seq (wp_set (wp_seq (wp_needSure hm fun h => ?_)))
  have h1 : ((C 2).add (.lit 1)).eval m l < 2 ^ 32 := h
  rw [last_next hm] at h1 ⊢
  refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))))))))
  have a0 : Sure (wr m .gl 0 2) := hm.gl (by decide)
  have a1 : Sure (wr (wr m .gl 0 2) .gl 1 0) := a0.gl (by decide)
  have s : ser (wr (wr m .gl 0 2) .gl 1 0) = ser m := (ser_gl_ne (by decide) (by decide)).trans (ser_gl_ne (by decide) (by decide))
  have a2 := a1.gl (k := 2) (v := ser m + 1) (by decide) (fun _ => ⟨by omega, h1⟩)
  have a3 := a2.gl (k := 3) (v := 0) (by decide)
  have a4 := a3.gl (k := 4) (v := ser m + 1) (by decide) (by omega)
    (fun _ => by rw [ser_gl_ne (by decide) (by decide), ser_gl h1])
  exact a4.gl (k := 8) (v := 0) (by decide)

theorem keeps_fewer : KeepsSure P resetP.fewer := fun n m l hm =>
  wp_ite (fun _ => wp_store (hm.gl (k := 5) (by decide) (by omega) (by omega) fun _ => ⟨(by decide : 2 ≤ (2 ^ 16 - 1) * 7 / 8), (by decide : 2 ^ 16 - 1 < 2 ^ 31)⟩)) fun _ => wp_skip hm

theorem keeps_resize : KeepsSure P resizeP := fun n m l hm => by
  have hs := hm.slots
  refine wp_resize fun l hl hb => wp_seq (wp_ite (fun h => wp_skip ?_) fun _ => wp_seq (wp_store (wp_refuse (hm.gl (k := 256) (v := 2) (by decide)))))
  refine wp_seq (wp_needSure hm fun _ => wp_seq (wp_store (keeps_seen (by decide) rfl _ _ _ ?_)))
  have h1 : l 0 < l 1 := h
  have h2 := hb hs.2
  exact hm.gl (k := 5) (by decide) (by omega) (by omega) fun _ => ⟨by show _ ≤ l 0 * 7 / 8; omega, by show l 0 < _; omega⟩

theorem Sure.slot (h : Sure m) {c : Col} {i k v : Nat} (hi : i < 2 ^ k) (hc : (c, k) ∈ levTables) : Sure (wr (wr m .lz (i / 2 ^ 7) 1) c i v) := by
  have hk : k < 32 ∧ c ≠ .lz ∧ ∀ q ∈ levTables, q.1 = c → q.2 = k :=
    (by decide : ∀ p ∈ levTables, p.2 < 32 ∧ p.1 ≠ .lz ∧ ∀ q ∈ levTables, q.1 = p.1 → q.2 = p.2) _ hc
  have hx : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk.1
  have hm : c ∈ markCols := .tail _ (List.mem_map_of_mem (f := (·.1)) hc)
  have o : ∀ d, d ∉ markCols → ∀ j, rd (wr (wr m .lz (i / 2 ^ 7) 1) c i v) d j = rd m d j := fun d hd j =>
    (rd_wr_col (by rintro rfl; exact hd hm) ..).trans (rd_wr_col (by rintro rfl; exact hd (.head _)) ..)
  have g := o .gl (by decide)
  have s : ser (wr (wr m .lz (i / 2 ^ 7) 1) c i v) = ser m := g 2
  refine h.of ⟨Nat.le_of_eq s.symm, s ▸ h.last⟩ (by rw [s, epoch, g]; exact h.first)
    (fun d hd j => .inl (o d (fun e => (mark_ne e).2 hd) j)) (fun j _ => .inl (g j)) (g 5) fun p hp j hj => ?_
  rw [rd_wr_col (Ne.symm hk.2.1)]
  by_cases e : p.1 = c ∧ j % 2 ^ 32 = i
  · rw [hk.2.2 p hp e.1, e.2, rd_wr_same]; exact ⟨hi, by decide⟩
  · have old : rd m p.1 j ≠ 0 := by
      rw [rd_wr, ite_eq_right (by rw [Nat.mod_eq_of_lt (Nat.lt_trans hi hx)]; exact e),
        rd_wr_col (by intro e; exact absurd e ((by decide : ∀ p ∈ levTables, p.1 ≠ .lz) p hp))] at hj
      exact hj
    obtain ⟨h1, h2⟩ := h.tables p hp j old
    refine ⟨h1, ?_⟩
    rw [rd_wr]; split <;> [decide; exact h2]

theorem keeps_stow {c : Col} {k x : Nat} {e : Exp} (hc : (c, k) ∈ levTables := by decide) : KeepsSure P (Levels.stow c k x e) := fun n m l hm =>
  wp_seq (wp_needSure hm fun h => wp_seq (wp_store (wp_store (hm.slot h hc))))

/-- A cell that is 0 is not written, so its page stays shared. -/
def clear (c : Col) (e : Exp) : Stmt := .ite (.eq (.load c e) #0) .skip (.store c e #0)

def block : List (Col × Nat) → Stmt
  | [] => .skip
  | p :: ts => clear p.1 (.low p.2 &1) ;; block ts

def emptyP : Stmt := 0 ≔ #0 ;; .loop (&0 ≺ #(2 ^ 12)) (
  .ite (L .lz &0 ≐ #0) .skip (.store .lz &0 #0 ;; 1 ≔ .shl 7 &0 ;; 2 ≔ &1 ⊞ #(2 ^ 7) ;; .loop (&1 ≺ &2) (block levTables ;; 1 ≔ &1 ⊞ #1)) ;;
  0 ≔ &0 ⊞ #1)

def slotOne : Nat := 443707
def firstList : Stmt := Levels.noteAt #slotOne ;; .store .lx #slotOne #1

section
variable {I : Mem → Prop} {Q : Mem → Loc → Prop}

theorem wp_clear {c : Col} {e : Exp} (h : ∀ m', (∀ d j, rd m' d j = rd (wr m c (e.eval m l) 0) d j) → Q m' l) : wp P I n (clear c e) Q m l := by
  refine wp_ite (fun h0 => wp_skip (h m fun d j => ?_)) fun _ => wp_store (h _ fun _ _ => rfl)
  have h0 : rd m c (e.eval m l) = 0 := h0
  rw [rd_wr]; split
  · next q => rw [q.1, Nat.zero_mod, ← h0, rd, rd, q.2]
  · rfl

theorem wp_block {ts : List (Col × Nat)} (h : ∀ m', (∀ c i, rd m' c i = rd m c i ∨ c ∈ ts.map (·.1) ∧ rd m' c i = 0) →
    (∀ p ∈ ts, rd m' p.1 (l 1 % 2 ^ p.2) = 0) → Q m' l) : wp P I n (block ts) Q m l := by
  induction ts generalizing m with
  | nil => exact wp_skip (h m (fun _ _ => .inl rfl) nofun)
  | cons p ts ih =>
    refine wp_seq (wp_clear fun m₁ w => ih fun m₂ a b => h m₂ (fun c i => ?_) fun q hq => ?_)
    · refine (a c i).elim (fun e => ?_) fun e => .inr ⟨.tail _ e.1, e.2⟩
      rw [e, w, rd_wr]; split
      · next q => exact .inr ⟨q.1 ▸ .head _, Nat.zero_mod _⟩
      · exact .inl rfl
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact (a _ _).elim (fun e => (e.trans (w ..)).trans ((rd_wr_same ..).trans (Nat.zero_mod _))) (·.2)
      · exact b q hq

theorem wp_empty (hm : Marked m) (h : ∀ m' l', (∀ p ∈ levTables, ∀ i, rd m' p.1 i = 0) → (∀ c, c ∉ markCols → ∀ i, rd m' c i = rd m c i) → Q m' l') :
    wp P I n emptyP Q m l := by
  have big : ∀ p ∈ levTables, p.2 ≤ 19 := by decide
  have ne : ∀ p ∈ levTables, p.1 ≠ .lz := by decide
  refine wp_seq (wp_set (wp_loop (fun m' l' => l' 0 ≤ 2 ^ 12 ∧ (∀ c, c ∉ markCols → ∀ i, rd m' c i = rd m c i) ∧ Marked m' ∧
    ∀ j < l' 0, rd m' .lz j = 0) ⟨Nat.zero_le _, fun _ _ _ => rfl, hm, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ ?_ ?_))
  · rintro k _ m₁ l₁ ⟨a, o, t, z⟩ hc
    have hc : l₁ 0 < 2 ^ 12 := hc
    have next : ∀ m₂ l₂, l₂ 0 = l₁ 0 → (∀ c, c ∉ markCols → ∀ i, rd m₂ c i = rd m c i) → Marked m₂ → (∀ j < l₁ 0 + 1, rd m₂ .lz j = 0) →
        wp P I k (0 ≔ &0 ⊞ #1) (fun m' l' => l' 0 ≤ 2 ^ 12 ∧ (∀ c, c ∉ markCols → ∀ i, rd m' c i = rd m c i) ∧ Marked m' ∧ ∀ j < l' 0, rd m' .lz j = 0) m₂ l₂ :=
      fun m₂ l₂ e o t z => wp_set (by
        have : (&0 ⊞ #1 : Exp).eval m₂ l₂ = l₁ 0 + 1 := by show (l₂ 0 + 1) % 2 ^ 64 = _; omega
        rw [this]; exact ⟨by show l₁ 0 + 1 ≤ _; omega, o, t, z⟩)
    refine wp_seq (wp_ite (fun h0 => wp_skip (next m₁ l₁ rfl o t fun j hj => ?_)) fun _ => ?_)
    · by_cases e : j = l₁ 0
      · exact e ▸ h0
      · exact z j (by omega)
    refine wp_seq (wp_store (wp_seq (wp_set (wp_seq (wp_set ?_)))))
    have e1 : (Exp.shl 7 &0).eval (wr m₁ .lz (l₁ 0) 0) l₁ = 2 ^ 7 * l₁ 0 := by show (l₁ 0 * 2 ^ 7) % 2 ^ 64 = _; omega
    show wp P I k _ _ (wr m₁ .lz (l₁ 0) 0) _
    generalize hl : R.set (R.set l₁ 1 _) 2 _ = l₂
    have y0 : l₂ 0 = l₁ 0 := by subst hl; rfl
    have y1 : l₂ 1 = 2 ^ 7 * l₁ 0 := by subst hl; exact e1
    have y2 : l₂ 2 = 2 ^ 7 * l₁ 0 + 2 ^ 7 := by
      subst hl; show ((Exp.shl 7 &0).eval (wr m₁ .lz (l₁ 0) 0) l₁ + 2 ^ 7) % 2 ^ 64 = _; rw [e1]; omega
    clear hl
    refine wp_loop (fun m' l' => l' 0 = l₁ 0 ∧ l' 2 = 2 ^ 7 * l₁ 0 + 2 ^ 7 ∧ 2 ^ 7 * l₁ 0 ≤ l' 1 ∧ l' 1 ≤ 2 ^ 7 * l₁ 0 + 2 ^ 7 ∧
      (∀ c, c ∉ markCols → ∀ i, rd m' c i = rd m c i) ∧ (∀ j < l₁ 0 + 1, rd m' .lz j = 0) ∧
      ∀ p ∈ levTables, ∀ i, rd m' p.1 i ≠ 0 → i % 2 ^ 32 < 2 ^ p.2 ∧ (rd m' .lz (i % 2 ^ 32 / 2 ^ 7) ≠ 0 ∨ l' 1 ≤ i % 2 ^ 32 ∧ i % 2 ^ 32 / 2 ^ 7 = l₁ 0))
      ⟨y0, y2, by omega, by omega, fun c hc i => (rd_wr_col (by rintro rfl; exact hc (.head _)) ..).trans (o c hc i), fun j hj => ?_, fun p hp i hi => ?_⟩ ?_ ?_
    · rw [rd_wr]; split
      · rfl
      · next q => exact z j (by simp only [true_and] at q; omega)
    · rw [rd_wr_col (ne p hp)] at hi
      obtain ⟨h1, h2⟩ := t p hp i hi
      refine ⟨h1, ?_⟩
      by_cases e : i % 2 ^ 32 / 2 ^ 7 = l₁ 0
      · exact .inr ⟨by omega, e⟩
      · exact .inl (by rwa [rd_wr_ne _ _ _ (by omega)])
    · rintro j _ m₂ x ⟨x0, x2, x3, x4, o₂, z₂, t₂⟩ hx
      have hx : x 1 < x 2 := hx
      refine wp_seq (wp_block fun m₃ a₃ b₃ => wp_set ?_)
      have e : (&1 ⊞ #1 : Exp).eval m₃ x = x 1 + 1 := by show (x 1 + 1) % 2 ^ 64 = _; omega
      have lz : ∀ i, rd m₃ .lz i = rd m₂ .lz i := fun i => (a₃ _ i).resolve_right fun q => absurd q.1 (by decide)
      rw [e]
      refine ⟨x0, x2, by show _ ≤ x 1 + 1; omega, by show x 1 + 1 ≤ _; omega, fun c hc i => ((a₃ c i).resolve_right fun q => hc (.tail _ q.1)).trans (o₂ c hc i),
        fun j hj => (lz j).trans (z₂ j hj), fun p hp i hi => ?_⟩
      have hi' : rd m₂ p.1 i ≠ 0 := (a₃ p.1 i).elim (fun q => q ▸ hi) fun q => absurd q.2 hi
      obtain ⟨h1, h2⟩ := t₂ p hp i hi'
      refine ⟨h1, h2.imp (fun h => by rwa [lz]) fun ⟨h3, h4⟩ => ⟨?_, h4⟩⟩
      show x 1 + 1 ≤ _
      by_cases q : i % 2 ^ 32 = x 1
      · refine absurd ?_ hi
        rw [show rd m₃ p.1 i = rd m₃ p.1 (x 1 % 2 ^ p.2) by rw [Nat.mod_eq_of_lt (a := x 1) (q ▸ h1), ← q]; unfold rd; rw [Nat.mod_mod]]
        exact b₃ p hp
      · omega
    · rintro m₂ x ⟨x0, x2, x3, x4, o₂, z₂, t₂⟩ hx
      have hx : ¬ x 1 < x 2 := hx
      exact next m₂ x x0 o₂ (fun p hp i hi => ⟨(t₂ p hp i hi).1, (t₂ p hp i hi).2.resolve_right fun q => by omega⟩) z₂
  · rintro m' l' ⟨a, o, t, z⟩ hc
    have hc : ¬ l' 0 < 2 ^ 12 := hc
    refine h m' l' (fun p hp i => Decidable.byContradiction fun hi => ?_) o
    obtain ⟨h1, h2⟩ := t p hp i hi
    have : 2 ^ p.2 ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (big p hp)
    exact h2 (z _ (by omega))

end

theorem keeps_empty : KeepsSure P emptyP := fun n m l hm => wp_empty hm.tables fun m' _ z o => by
  have g := o .gl (by decide)
  have s : ser m' = ser m := g 2
  exact hm.of ⟨Nat.le_of_eq s.symm, s ▸ hm.last⟩ (by rw [s, epoch, g]; exact hm.first)
    (fun d hd j => .inl (o d (fun e => (mark_ne e).2 hd) j)) (fun j _ => .inl (g j)) (g 5) fun p hp i hi => absurd (z p hp i) hi

theorem keeps_first : KeepsSure P firstList := fun n m l hm => wp_seq (wp_store (wp_store (hm.slot (i := slotOne) (k := 19) (by decide) (by decide))))

def givers : List Stmt := [remember 7, remember 15, scopeP.add, enterP.numbers, resetP.fewer, resetP.anew, resizeP, keepRow 4 0 3 9, keepRow 8 7 6 9, keepRow 10 13 5 12, Levels.instkeyP.add,
  Levels.stow .lo 16 10 &9, Levels.stow .lm 14 4 &3, Levels.stow .lx 19 9 &5, Levels.stow .lk 12 3 &2, Levels.stow .lj 18 2 &3, emptyP, firstList]

theorem givers_sure : ∀ s ∈ givers, KeepsSure P s := by
  simp only [givers, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [keeps_remember 7, keeps_remember 15, keeps_scope, keeps_enter, keeps_fewer, keeps_anew, keeps_resize, keeps_row _ _ _ _, keeps_row _ _ _ _, keeps_row _ _ _ _, keeps_instkey,
    keeps_stow, keeps_stow, keeps_stow, keeps_stow, keeps_stow, keeps_empty, keeps_first]

end Soulgem.R
