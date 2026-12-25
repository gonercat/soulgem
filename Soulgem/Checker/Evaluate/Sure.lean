module

public import Soulgem.Checker.Infer.Frame
public import Soulgem.Checker.Infer.Forms
public import Soulgem.Checker.Evaluate.Reset
public import Soulgem.Checker.Levels.Prog
public import Soulgem.Checker.Infer.Prog

/-! Holds at every moment of a run, also after a refusal: no table holds a scope number that is still to be given, and the
level hash tables are empty beyond their size. -/

@[expose] public section

namespace Soulgem.R

deriving instance DecidableEq for Exp, Cnd, Stmt

def stampCols : List Col := [.sp, .fk, .xk, .gt]
def numCols : List Col := .ik :: stampCols
def levTables : List (Col × Nat) := [(.lo, 16), (.lm, 14), (.lx, 19), (.lk, 12), (.lj, 18)]

structure Sure (m : Mem) : Prop where
  last : ser m < 2 ^ 32
  first : epoch m ≤ ser m
  old : ∀ c ∈ numCols, ∀ i, rd m c i ≤ ser m
  rows : rd m .gl 64 ≤ ser m ∧ rd m .gl 99 ≤ ser m
  slots : 2 ≤ rd m .gl 5 / 2 ∧ rd m .gl 5 < 2 ^ 32
  tables : ∀ p ∈ levTables, ∀ i, 2 ^ p.2 ≤ i % 2 ^ 32 → rd m p.1 i = 0

theorem Sure.congr {m m' : Mem} (h : Sure m) (e : ∀ c, c = .gl ∨ c ∈ numCols ∨ c ∈ levTables.map (·.1) → ∀ i, rd m' c i = rd m c i) : Sure m' := by
  have s : ser m' = ser m := e .gl (.inl rfl) 2
  have g := e .gl (.inl rfl)
  exact ⟨s ▸ h.last, by rw [s, show epoch m' = epoch m from g 4]; exact h.first, fun c hc i => by rw [s, e c (.inr (.inl hc))]; exact h.old c hc i,
    by rw [s, g, g]; exact h.rows, by rw [g]; exact h.slots, fun p hp i hi => by rw [e _ (.inr (.inr (List.mem_map_of_mem hp)))]; exact h.tables p hp i hi⟩

def isLast : Exp → Bool
  | .load .gl (.lit k) => k == 2 || k == 4
  | _ => false

def sureStore (c : Col) (i e : Exp) : Bool :=
  if c = .gl then
    match i with
    | .lit k => k < 2 ^ 32 && !([2, 4, 5].contains k) && (!([64, 99].contains k) || isLast e || e = .lit 0)
    | _ => false
  else if c ∈ numCols then isLast e
  else match levTables.lookup c with
    | some w => match i with
      | .low k _ => k ≤ w
      | _ => false
    | none => true

def Stmt.sure (F : List Stmt) (s : Stmt) : Bool := (match s with
  | store c i e => sureStore c i e
  | seq s t | ite _ s t => s.sure F && t.sure F
  | loop _ s => s.sure F
  | _ => true) || F.contains s

variable {m m' : Mem} {P : Fn → Stmt} {n : Nat} {l : Loc}

theorem Sure.of (h : Sure m) (hs : ser m ≤ ser m' ∧ ser m' < 2 ^ 32) (he : epoch m' ≤ ser m')
    (ho : ∀ c ∈ numCols, ∀ i, rd m' c i = rd m c i ∨ rd m' c i ≤ ser m')
    (hr : ∀ i, i = 64 ∨ i = 99 → rd m' .gl i = rd m .gl i ∨ rd m' .gl i ≤ ser m') (h5 : rd m' .gl 5 = rd m .gl 5)
    (ht : ∀ p ∈ levTables, ∀ i, 2 ^ p.2 ≤ i % 2 ^ 32 → rd m' p.1 i = rd m p.1 i) : Sure m' where
  last := hs.2
  first := he
  old c hc i := (ho c hc i).elim (fun e => e ▸ Nat.le_trans (h.old c hc i) hs.1) id
  rows := ⟨(hr 64 (.inl rfl)).elim (fun e => e ▸ Nat.le_trans h.rows.1 hs.1) id,
    (hr 99 (.inr rfl)).elim (fun e => e ▸ Nat.le_trans h.rows.2 hs.1) id⟩
  slots := h5 ▸ h.slots
  tables p hp i hi := (ht p hp i hi).trans (h.tables p hp i hi)

theorem tab_ne {p : Col × Nat} (hp : p ∈ levTables) : p.1 ≠ .gl ∧ p.1 ∉ numCols := by revert p; decide
theorem tab_size {p : Col × Nat} (hp : p ∈ levTables) : levTables.lookup p.1 = some p.2 := by revert p; decide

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
        fun p hp i _ => qc _ (tab_ne hp).1 i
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
      refine mk (fun d hd j => ?_) (fun j _ => .inl (g j)) (g 5) fun p hp i _ => rd_wr_col (fun e => (tab_ne hp).2 (by rw [e]; exact hc')) ..
      by_cases e' : d = c ∧ j % 2 ^ 32 = i.eval m l % 2 ^ 32
      · rw [rd_wr, ite_eq_left e', s]
        exact .inr (Nat.le_trans (Nat.mod_le _ _) (isLast_le h hs))
      · rw [rd_wr, ite_eq_right e']; exact .inl rfl
    · next hc' =>
      refine mk (fun d hd j => .inl (rd_wr_col (by rintro rfl; exact hc' hd) ..)) (fun j _ => .inl (g j)) (g 5) fun p hp j hj => ?_
      split at hs
      · next w hw =>
        split at hs
        · next k a =>
          have hs := of_decide_eq_true hs
          rw [rd_wr, ite_eq_right]
          rintro ⟨rfl, e'⟩
          have hw : w = p.2 := Option.some.inj (hw.symm.trans (tab_size hp))
          subst hw
          have h1 : a.eval m l % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have h2 : 2 ^ k ≤ 2 ^ p.2 := Nat.pow_le_pow_right (by decide) hs
          have h3 : a.eval m l % 2 ^ k % 2 ^ 32 ≤ a.eval m l % 2 ^ k := Nat.mod_le _ _
          have e' : j % 2 ^ 32 = a.eval m l % 2 ^ k % 2 ^ 32 := e'
          omega
        · cases hs
      · next hw =>
        refine rd_wr_col (fun e => ?_) ..
        rw [← e, tab_size hp] at hw; cases hw

def AllSure (P : Fn → Stmt) (S : List Fn) (F : List Stmt) : Prop := ∀ f ∈ S, (P f).sure F = true ∧ ∀ g ∈ (P f).calls, g ∈ S

def KeepsSure (P : Fn → Stmt) (s : Stmt) : Prop := ∀ n m l, Sure m → wp P Sure n s (fun m' _ => Sure m') m l

theorem KeepsSure.mem {s : Stmt} (h : KeepsSure P s) (hm : Sure m) : ∀ m' ∈ (s.exec P n m l).mem, Sure m' := by
  have := h n m l hm
  unfold wp at this
  cases e : s.exec P n m l with
  | go | stop => rw [e] at this; rintro _ ⟨⟩; exact this
  | none => simp [Out.mem]

theorem sure_exec {S : List Fn} {F : List Stmt} (hS : AllSure P S F) (hF : ∀ s ∈ F, KeepsSure P s) (n : Nat) (s : Stmt)
    (h1 : s.sure F = true) (h2 : ∀ g ∈ s.calls, g ∈ S) (m : Mem) (l : Loc) (hm : Sure m) : ∀ m' ∈ (s.exec P n m l).mem, Sure m' := by
  induction n generalizing s m l with
  | zero => simp [Stmt.exec, Out.mem]
  | succ n ih =>
    induction s generalizing m l with
    | skip | refuse | set => rintro _ ⟨⟩; exact hm
    | store c i e =>
      rw [Stmt.sure, Bool.or_comm, Bool.or_eq_true] at h1
      refine h1.elim (fun h => (hF _ (by simpa using h)).mem hm) fun h1 => ?_
      rintro _ ⟨⟩; exact sure_store hm h1
    | seq s t hs ht =>
      rw [Stmt.sure, Bool.or_comm, Bool.or_eq_true] at h1
      refine h1.elim (fun h => (hF _ (by simpa using h)).mem hm) fun h1 => ?_
      simp only [Bool.and_eq_true, Stmt.calls, List.mem_append] at h1 h2
      have hs := hs h1.1 (fun g hg => h2 g (.inl hg)) m l hm
      simp only [Stmt.exec, Stmt.step] at hs ⊢
      cases e : s.step P (Stmt.exec P n) m l with
      | go m₁ l₁ => rw [e] at hs; exact ht h1.2 (fun g hg => h2 g (.inr hg)) m₁ l₁ (hs m₁ rfl)
      | stop m₁ => rwa [e] at hs
      | none => simp [Out.mem]
    | ite c s t hs ht =>
      rw [Stmt.sure, Bool.or_comm, Bool.or_eq_true] at h1
      refine h1.elim (fun h => (hF _ (by simpa using h)).mem hm) fun h1 => ?_
      simp only [Bool.and_eq_true, Stmt.calls, List.mem_append] at h1 h2
      simp only [Stmt.exec, Stmt.step]
      split
      · exact hs h1.1 (fun g hg => h2 g (.inl hg)) m l hm
      · exact ht h1.2 (fun g hg => h2 g (.inr hg)) m l hm
    | loop c s hs =>
      have h0 := h1
      rw [Stmt.sure, Bool.or_comm, Bool.or_eq_true] at h1
      refine h1.elim (fun h => (hF _ (by simpa using h)).mem hm) fun h1 => ?_
      have hs := hs h1 h2 m l hm
      simp only [Stmt.exec, Stmt.step] at hs ⊢
      split
      · cases e : s.step P (Stmt.exec P n) m l with
        | go m₁ l₁ => rw [e] at hs; exact ih (.loop c s) h0 h2 m₁ l₁ (hs m₁ rfl)
        | stop m₁ => rwa [e] at hs
        | none => simp [Out.mem]
      · rintro _ ⟨⟩; exact hm
    | call x f as =>
      have hf := hS f (h2 f (by simp [Stmt.calls]))
      have := ih (P f) hf.1 hf.2 m (args (as.map (·.eval m l))) hm
      simp only [Stmt.exec, Stmt.step]
      cases e : (P f).exec P n m (args (as.map (·.eval m l))) with
      | go m₁ l₁ => rw [e] at this; exact this
      | stop m₁ => rwa [e] at this
      | none => simp [Out.mem]

def Stmt.late (cs : List Col) (gs : List Nat) (s : Stmt) : Bool := s.spares cs gs || match s with
  | seq s t => s.spares cs gs && t.late cs gs
  | store .. => true
  | _ => false

theorem late_stop {cs : List Col} {gs : List Nat} {N : List Fn} (hN : Spares P N cs gs) {s : Stmt} (h : s.late cs gs = true)
    (hc : ∀ g ∈ s.calls, g ∈ N) (e : s.exec P n m l = .stop m') : Apart cs gs m m' := by
  have base : ∀ {s : Stmt} {n m l m'}, s.spares cs gs = true → (∀ g ∈ s.calls, g ∈ N) → s.exec P n m l = .stop m' → Apart cs gs m m' :=
    fun h hc e => spares_exec hN _ _ h hc _ _ _ (by rw [e]; rfl)
  cases n with
  | zero => cases e
  | succ n =>
    induction s generalizing m l with
    | seq s t _ ht =>
      rw [Stmt.late, Bool.or_eq_true] at h
      refine h.elim (fun h => base h hc e) fun h => ?_
      simp only [Bool.and_eq_true, Stmt.calls, List.mem_append] at h hc
      cases e' : s.exec P (n + 1) m l with
      | go m₁ l₁ =>
        have a := spares_exec hN _ _ h.1 (fun g hg => hc g (.inl hg)) m l m₁ (by rw [e']; rfl)
        simp only [Stmt.exec, Stmt.step] at e e'
        rw [e'] at e
        exact a.trans (ht h.2 (fun g hg => hc g (.inr hg)) e)
      | stop m₁ =>
        have a := spares_exec hN _ _ h.1 (fun g hg => hc g (.inl hg)) m l m₁ (by rw [e']; rfl)
        simp only [Stmt.exec, Stmt.step] at e e'
        rw [e'] at e
        cases e; exact a
      | none => simp only [Stmt.exec, Stmt.step] at e e'; rw [e'] at e; cases e
    | store => cases e
    | _ => simp only [Stmt.late, Bool.or_false] at h; exact base h hc e

theorem ser_wr {c : Col} {i v : Nat} (h : c ≠ .gl) : ser (wr m c i v) = ser m := rd_wr_col (Ne.symm h) ..

theorem Sure.plain (h : Sure m) {c : Col} {i v : Nat} (hc : (c ≠ .gl ∧ c ∉ numCols) ∧ ∀ p ∈ levTables, p.1 ≠ c := by decide) : Sure (wr m c i v) := by
  have g : ∀ j, rd (wr m c i v) .gl j = rd m .gl j := fun j => rd_wr_col (Ne.symm hc.1.1) ..
  have s := ser_wr (m := m) (i := i) (v := v) hc.1.1
  exact h.of ⟨Nat.le_of_eq s.symm, s ▸ h.last⟩ (by rw [s, epoch, g]; exact h.first)
    (fun d hd j => .inl (rd_wr_col (by rintro rfl; exact hc.1.2 hd) ..)) (fun j _ => .inl (g j)) (g 5) fun p hp j _ => rd_wr_col (hc.2 p hp) ..

theorem Sure.num (h : Sure m) {c : Col} {i v : Nat} (hv : v ≤ ser m) (hc : c ∈ numCols := by decide) : Sure (wr m c i v) := by
  have n : c ≠ .gl := by rintro rfl; revert hc; decide
  have g : ∀ j, rd (wr m c i v) .gl j = rd m .gl j := fun j => rd_wr_col (Ne.symm n) ..
  have s := ser_wr (m := m) (i := i) (v := v) n
  refine h.of ⟨Nat.le_of_eq s.symm, s ▸ h.last⟩ (by rw [s, epoch, g]; exact h.first)
    (fun d hd j => ?_) (fun j _ => .inl (g j)) (g 5) fun p hp j _ => rd_wr_col (fun e => (tab_ne hp).2 (by rw [e]; exact hc)) ..
  rw [rd_wr, s]
  split
  · exact .inr (Nat.le_trans (Nat.mod_le _ _) hv)
  · exact .inl rfl

theorem Sure.gl (h : Sure m) {k v : Nat} (hk : k < 2 ^ 32) (h2 : k = 2 → ser m ≤ v ∧ v < 2 ^ 32 := by omega) (h4 : k = 4 ∨ k = 64 ∨ k = 99 → v ≤ ser m := by omega)
    (h5 : k = 5 → 2 ≤ v / 2 ∧ v < 2 ^ 32 := by omega) : Sure (wr m .gl k v) := by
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
    tables := fun p hp j hj => by rw [c _ (tab_ne hp).1]; exact h.tables p hp j hj }

theorem ser_gl {v : Nat} (h : v < 2 ^ 32) : ser (wr m .gl 2 v) = v := (rd_wr_same ..).trans (Nat.mod_eq_of_lt (Nat.lt_trans h (by decide)))
theorem ser_gl_ne {k v : Nat} (hk : k < 2 ^ 32) (h : k ≠ 2) : ser (wr m .gl k v) = ser m := rd_wr_ne _ _ _ (by show 2 % _ ≠ k % _; omega)

theorem wp_needSure {c : Cnd} {Q : Mem → Loc → Prop} (hm : Sure m) (h : c.holds m l → Q m l) : wp P Sure n (need c) Q m l :=
  wp_ite (fun h' => wp_skip (h h')) fun _ => wp_refuse hm

theorem last_next (h : Sure m) : ((C 2).add (.lit 1)).eval m l = ser m + 1 := by
  have := h.last
  exact Nat.mod_eq_of_lt (show ser m + 1 < 2 ^ 64 by omega)

theorem keeps_seen {s : Stmt} (h : s.sure [] = true) (h' : s.calls = []) : KeepsSure P s := fun n m l hm => by
  have := sure_exec (P := P) (S := []) (F := []) nofun nofun n s h (by rw [h']; nofun) m l hm
  unfold wp
  split <;> rename_i e <;> rw [e] at this <;> first | exact this _ rfl | trivial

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

theorem keeps_resize : KeepsSure P resizeP := fun n m l hm => by
  refine wp_seq (wp_set (wp_seq (wp_needSure hm fun h => wp_seq (wp_store (keeps_seen (by decide) rfl _ _ _ ?_)))))
  have hs := hm.slots
  have e : (C 5 ⊞ C 5 ⊞ #1).eval m l = 2 * rd m .gl 5 + 1 := by
    show ((rd m .gl 5 + rd m .gl 5) % 2 ^ 64 + 1) % 2 ^ 64 = _; omega
  have h1 : (C 5 ⊞ C 5 ⊞ #1).eval m l < 2 ^ 27 := h.1
  rw [e] at h1 ⊢
  exact hm.gl (k := 5) (by decide) (by omega) (by omega) fun _ => ⟨by show _ ≤ (2 * _ + 1) / 2; omega, by show 2 * _ + 1 < _; omega⟩

theorem keeps_stow {c : Col} {k x : Nat} {e : Exp} (hk : (c ≠ .gl ∧ c ∉ numCols ∧ k < 32) ∧ ∀ p ∈ levTables, p.1 = c → p.2 = k := by decide) :
    KeepsSure P (Levels.stow c k x e) := fun n m l hm => by
  refine wp_seq (wp_needSure hm fun h => wp_store ?_)
  have h : l x < 2 ^ k := h
  have hx : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk.1.2.2
  show Sure (wr m c (l x) (e.eval m l))
  have g : ∀ j, rd (wr m c (l x) (e.eval m l)) .gl j = rd m .gl j := fun j => rd_wr_col (Ne.symm hk.1.1) ..
  have s := ser_wr (m := m) (i := l x) (v := e.eval m l) hk.1.1
  refine hm.of ⟨Nat.le_of_eq s.symm, s ▸ hm.last⟩ (by rw [s, epoch, g]; exact hm.first)
    (fun d hd j => .inl (rd_wr_col (by rintro rfl; exact hk.1.2.1 hd) ..)) (fun j _ => .inl (g j)) (g 5) fun p hp j hj => ?_
  by_cases hc : p.1 = c
  · rw [hk.2 p hp hc] at hj
    rw [hc]; exact rd_wr_ne _ _ _ (by show j % _ ≠ l x % _; omega)
  · exact rd_wr_col hc ..

def givers : List Stmt := [remember 7, remember 15, scopeP.add, enterP.numbers, resetP.anew, resizeP, keepRow 4 0 3 9, keepRow 8 7 6 9, keepRow 10 13 5 12, Levels.instkeyP.add,
  Levels.stow .lo 16 10 &9, Levels.stow .lm 14 4 &3, Levels.stow .lx 19 9 &5, Levels.stow .lk 12 3 &2, Levels.stow .lj 18 2 &3]

theorem givers_sure : ∀ s ∈ givers, KeepsSure P s := by
  simp only [givers, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [keeps_remember 7, keeps_remember 15, keeps_scope, keeps_enter, keeps_anew, keeps_resize, keeps_row _ _ _ _, keeps_row _ _ _ _, keeps_row _ _ _ _, keeps_instkey,
    keeps_stow, keeps_stow, keeps_stow, keeps_stow, keeps_stow]

end Soulgem.R
