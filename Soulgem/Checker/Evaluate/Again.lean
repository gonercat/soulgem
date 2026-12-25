module

public import Soulgem.Checker.Evaluate.Sure
public import Soulgem.Checker.Levels.Op
public import Soulgem.Checker.Evaluate.Mods
public import Soulgem.Checker.Read.Meaning

/-! After a refusal: empties the level tables and takes back what is known of proofs, so nothing half-written remains,
then resets the store. -/

@[expose] public section

namespace Soulgem.R

/-- A cell that is 0 is not written, so its page stays shared. -/
def clear (c : Col) (e : Exp) : Stmt := .ite (.eq (.load c e) #0) .skip (.store c e #0)

def emptyTab (c : Col) (k : Nat) : Stmt := 0 ≔ #0 ;; .loop (&0 ≺ #(2 ^ k)) (clear c (.low k &0) ;; 0 ≔ &0 ⊞ #1)

def slotOne : Nat := 443707

def againP : Stmt :=
  emptyTab .lo 16 ;; emptyTab .lm 14 ;; emptyTab .lx 19 ;; emptyTab .lk 12 ;; emptyTab .lj 18 ;; cells ;;
  0 ≔ #0 ;; .loop (.not (C 145 ≺ &0)) (clear .pr &0 ;; 0 ≔ &0 ⊞ #1) ;; .call 0 .reset []
where
  cells : Stmt :=
    .store .gl #lastReason (C reason) ;; .store .gl #reason #0 ;;
    .store .la #0 #0 ;; .store .lh #0 #0 ;; .store .li #0 #0 ;; .store .li #1 #1 ;; .store .li #2 #0 ;;
    .store .lx (.low 19 #slotOne) #1 ;; .store .ip #0 #0 ;; .store .ip #1 #0 ;; .store .il #0 #0 ;; .store .il #1 #0 ;;
    .store .gl #32 #1 ;; .store .gl #33 #3 ;; .store .gl #34 #2 ;;
    .store .vh #0 #0 ;; .store .vh #1 #(12 * 2 ^ 28) ;; .store .m4 #1 #0 ;; .store .gl #160 #0 ;; .store .gl #161 #0

open Metalean

variable {Φ : Table}

structure Rest (C : Fixed Φ) (m : Mem) : Prop where
  two : nv m = 2 ∧ nav m ≤ 15 * 2 ^ 28 ∧ vsp m = 0
  ser : 0 < epoch m ∧ ser m = epoch m ∧ ser m < 2 ^ 32
  slots : 2 ≤ rd m .gl 5 / 2 ∧ rd m .gl 5 < 2 ^ 32
  blank : kind m 0 = 0 ∧ kind m 1 = 12 ∧ cnt m 1 = 0 ∧ rd m .m4 1 = 0
  old : (∀ c ∈ stampCols, ∀ i, rd m c i < epoch m) ∧ rd m .gl 64 < epoch m ∧ rd m .gl 99 < epoch m
  lists : Levels.Lists m
  key : ∀ I < 2 ^ 32, rd m .ik I ≤ epoch m
  proofs : ∀ a ≤ lastName m, rd m .pr (rd m .ci a) ≠ 0 → ∀ j, marked m a j →
    ∀ (w : World C.B) vs us, w.Good ((Tree.const (nameOf m a) vs).apps us) → ∀ h : j < us.length, w.IsProof us[j]
  marks : ∀ r c, C.record r = some c → rd m .cm r ≠ 0 → Mark C.B C.rank C.out c (C.pf c)

variable {C : Fixed Φ} {m m' : Mem} {P : Fn → Stmt} {n : Nat} {l : Loc} {Q : Mem → Loc → Prop}

structure Anew (m : Mem) : Prop where
  none : rd m .gl 160 = 0 ∧ rd m .gl 161 = 0
  one : Levels.Made m 1 ∧ rd m .li 1 = 1 ∧ rd m .li 2 = 0

structure Bare (m : Mem) : Prop where
  empty : ∀ c ∈ ([.lo, .lm, .lk, .lj] : List Col), ∀ i, rd m c i = 0
  lists : (∀ i, rd m .lx i = 0 ∨ rd m .lx i = 1) ∧ rd m .lx slotOne = 1
  cells : rd m .la 0 = 0 ∧ rd m .lh 0 = 0 ∧ rd m .li 0 = 0 ∧ rd m .li 1 = 1 ∧ rd m .li 2 = 0 ∧
    rd m .ip 0 = 0 ∧ rd m .ip 1 = 0 ∧ rd m .il 0 = 0 ∧ rd m .il 1 = 0
  counts : rd m .gl 32 = 1 ∧ rd m .gl 33 = 3 ∧ rd m .gl 34 = 2
  none : rd m .gl 160 = 0 ∧ rd m .gl 161 = 0

open Levels in
theorem Bare.levels (h : Bare m) (hf : FileOk m (nfile m)) (h0 : rd m .dw 0 = 0) : Lists m := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := h.cells
  have g1 : count m = 1 := h.counts.1
  have g2 : next m = 3 := h.counts.2.1
  have g3 : ninst m = 2 := h.counts.2.2
  have e := h.empty
  have e1 := e .lo (by decide); have e2 := e .lm (by decide); have e3 := e .lk (by decide); have e4 := e .lj (by decide)
  have mk : ∀ r, Made m r → r = 0 ∨ r = 1 := fun r hr => hr.elim .inl fun ⟨i, hi⟩ => hi ▸ h.lists.1 i
  refine {
    lev := {
      pos := by omega
      good := fun c hc => by
        obtain rfl : c = 0 := by omega
        refine ⟨fun h => absurd rfl h, fun i hi => ?_, fun _ => c1, ?_⟩
        · rw [lev, tr_zero] at hi; exact hi.elim
        · rw [c2, lev, tr_zero]; rfl
      slot := fun i => by rw [e1]; omega
      memo := fun i hi => absurd (e2 i) hi }
    file := hf
    room := by rw [g2]; decide
    few := by rw [g3]; decide
    one := by rw [icount, c7]; exact h0
    slot := fun i => by rw [e4, g3]; decide
    nil := c3
    made := fun r hr => ?_
    inst := fun I hI => ?_
    memo := fun i hi => absurd (e3 i) hi }
  · rcases mk r hr with rfl | rfl
    · refine ⟨by rw [c3, g2]; decide, fun j hj => ?_⟩
      rw [c3] at hj; omega
    · refine ⟨by rw [c4, g2]; decide, fun j hj => ?_⟩
      rw [c4] at hj
      obtain rfl : j = 0 := by omega
      rw [c5, g1]; decide
  · have : I = 0 ∨ I = 1 := by omega
    rcases this with rfl | rfl
    · rw [c8, icount, c6, c3]; exact ⟨.inl rfl, h0.symm⟩
    · rw [c9, icount, c7, c3]; exact ⟨.inl rfl, h0.symm⟩

structure OfFile (m : Mem) : Prop where
  levels : Levels.FileOk m (Levels.nfile m)
  none : rd m .dw 0 = 0
  rows : rd m .gl 145 < 2 ^ 32
  name : ∀ a ≤ lastName m, rd m .ci a ≤ rd m .gl 145

theorem wp_clear {c : Col} {e : Exp} (h : ∀ m', (∀ d j, rd m' d j = rd (wr m c (e.eval m l) 0) d j) → Q m' l) : wp P (fun _ => True) n (clear c e) Q m l := by
  refine wp_ite (fun h0 => wp_skip (h m fun d j => ?_)) fun _ => wp_store (h _ fun _ _ => rfl)
  have h0 : rd m c (e.eval m l) = 0 := h0
  rw [rd_wr]; split
  · next q => rw [q.1, Nat.zero_mod, ← h0, rd, rd, q.2]
  · rfl

theorem wp_empty {c : Col} {k : Nat} (hk : k < 32) {s : Stmt} (h : ∀ m' l', (∀ i, i % 2 ^ 32 < 2 ^ k → rd m' c i = 0) →
    (∀ i, 2 ^ k ≤ i % 2 ^ 32 → rd m' c i = rd m c i) → (∀ d, d ≠ c → ∀ i, rd m' d i = rd m d i) → wp P (fun _ => True) n s Q m' l') :
    wp P (fun _ => True) n (.seq (emptyTab c k) s) Q m l := by
  have h2 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk
  have e2 : ((2 : Nat) ^ k) % 2 ^ 64 = 2 ^ k := Nat.mod_eq_of_lt (by omega)
  refine wp_seq (wp_seq (wp_set (wp_loop (fun m' l' => l' 0 ≤ 2 ^ k ∧ (∀ i, i % 2 ^ 32 < l' 0 → rd m' c i = 0) ∧
    (∀ i, 2 ^ k ≤ i % 2 ^ 32 → rd m' c i = rd m c i) ∧ ∀ d, d ≠ c → ∀ i, rd m' d i = rd m d i) ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ _ => rfl⟩ ?_ ?_)))
  · rintro j _ m' l' ⟨a, b, c', d⟩ hc
    have hc : l' 0 < 2 ^ k := hc
    refine wp_seq (wp_clear fun m'' w => wp_set ?_)
    have e : ∀ m'', (&0 ⊞ #1 : Exp).eval m'' l' = l' 0 + 1 := fun _ => by show (l' 0 + 1) % 2 ^ 64 = _; omega
    have ei : (Exp.low k (.var 0)).eval m' l' = l' 0 := Nat.mod_eq_of_lt hc
    rw [ei] at w; rw [e]
    refine ⟨by show l' 0 + 1 ≤ _; omega, fun i hi => (w ..).trans ?_, fun i hi => (w ..).trans ?_, fun d' hd i => ((w ..).trans (rd_wr_col hd ..)).trans (d d' hd i)⟩
    · have hi : i % 2 ^ 32 < l' 0 + 1 := hi
      by_cases h : i % 2 ^ 32 = l' 0 % 2 ^ 32
      · rw [rd_wr, ite_eq_left ⟨rfl, h⟩]; exact Nat.zero_mod _
      · rw [rd_wr_ne _ _ _ h]; exact b i (by omega)
    · rw [rd_wr_ne _ _ _ (by omega)]; exact c' i hi
  · rintro m' l' ⟨a, b, c', d⟩ hc
    have hc : ¬ l' 0 < 2 ^ k := hc
    exact h m' l' (fun i hi => b i (by omega)) c' d

theorem again_rest (G : Ghost) (hP : P .reset = resetP) (S : Sure m) (F : OfFile m)
    (marks : ∀ r c, C.record r = some c → rd m .cm r ≠ 0 → Mark C.B C.rank C.out c (C.pf c)) :
    wp P (fun _ => True) n againP (fun m' _ => Rest C m' ∧ Anew m') m l := by
  refine wp_empty (by decide) fun m₁ l₁ a₁ b₁ c₁ => ?_
  refine wp_empty (by decide) fun m₂ l₂ a₂ b₂ c₂ => ?_
  refine wp_empty (by decide) fun m₃ l₃ a₃ b₃ c₃ => ?_
  refine wp_empty (by decide) fun m₄ l₄ a₄ b₄ c₄ => ?_
  refine wp_empty (by decide) fun m₅ l₅ a₅ b₅ c₅ => ?_
  have o : ∀ d, d ∉ ([.lo, .lm, .lx, .lk, .lj] : List Col) → ∀ i, rd m₅ d i = rd m d i := fun d hd i => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    rw [c₅ d hd.2.2.2.2, c₄ d hd.2.2.2.1, c₃ d hd.2.2.1, c₂ d hd.2.1, c₁ d hd.1]
  have z : ∀ d ∈ ([.lo, .lm, .lx, .lk, .lj] : List Col), ∀ i, rd m₅ d i = 0 := by
    have t := S.tables
    simp only [levTables, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at t ⊢
    obtain ⟨t1, t2, t3, t4, t5⟩ := t
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [c₅ _ (by decide), c₄ _ (by decide), c₃ _ (by decide), c₂ _ (by decide)]
      exact (Nat.lt_or_ge (i % 2 ^ 32) (2 ^ 16)).elim (a₁ i) fun h => (b₁ i h).trans (t1 i h)
    · rw [c₅ _ (by decide), c₄ _ (by decide), c₃ _ (by decide)]
      exact (Nat.lt_or_ge (i % 2 ^ 32) (2 ^ 14)).elim (a₂ i) fun h => (b₂ i h).trans ((c₁ _ (by decide) i).trans (t2 i h))
    · rw [c₅ _ (by decide), c₄ _ (by decide)]
      exact (Nat.lt_or_ge (i % 2 ^ 32) (2 ^ 19)).elim (a₃ i) fun h => (b₃ i h).trans ((c₂ _ (by decide) i).trans ((c₁ _ (by decide) i).trans (t3 i h)))
    · rw [c₅ _ (by decide)]
      exact (Nat.lt_or_ge (i % 2 ^ 32) (2 ^ 12)).elim (a₄ i) fun h =>
        (b₄ i h).trans ((c₃ _ (by decide) i).trans ((c₂ _ (by decide) i).trans ((c₁ _ (by decide) i).trans (t4 i h))))
    · exact (Nat.lt_or_ge (i % 2 ^ 32) (2 ^ 18)).elim (a₅ i) fun h =>
        (b₅ i h).trans ((c₄ _ (by decide) i).trans ((c₃ _ (by decide) i).trans ((c₂ _ (by decide) i).trans ((c₁ _ (by decide) i).trans (t5 i h)))))
  clear a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅
  refine wp_seq ?_
  unfold againP.cells
  repeat first | refine wp_seq (wp_store ?_) | refine wp_store ?_
  generalize hm₆ : wr _ .gl _ _ = m₆
  simp only [Exp.eval] at hm₆
  have B₆ : Bare m₆ := by
    subst hm₆
    refine ⟨fun c hc i => ?_, ⟨fun i => ?_, ?_⟩, ?_, ?_, ?_⟩
    · have := z c (by revert c; decide) i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simpa [rd_wr] using this
    · have := z .lx (by decide) i
      simp only [rd_wr, reduceCtorEq, false_and, ite_false, true_and]
      split
      · exact .inr rfl
      · exact .inl this
    · simp [rd_wr, slotOne, Col.size]
    · simp [rd_wr, Col.size]
    · simp [rd_wr, Col.size]
    · simp [rd_wr, Col.size]
  have V₆ : rd m₆ .vh 0 = 0 ∧ rd m₆ .vh 1 = 12 * 2 ^ 28 ∧ rd m₆ .m4 1 = 0 := by subst hm₆; simp [rd_wr, Col.size]
  have o₆ : ∀ c, c ∉ ([.lo, .lm, .lx, .lk, .lj, .la, .lh, .li, .ip, .il, .gl, .vh, .m4] : List Col) → ∀ i, rd m₆ c i = rd m c i := fun c hc i => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    refine .trans ?_ (o c (by simp [hc]) i)
    subst hm₆; simp [rd_wr, hc]
  have g₆ : ∀ i < 2 ^ 32, i ∉ ([32, 33, 34, 160, 161, 256, 257] : List Nat) → rd m₆ .gl i = rd m .gl i := fun i hi hn => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    refine .trans ?_ (o .gl (by decide) i)
    subst hm₆; simp [rd_wr, reason, lastReason, Nat.mod_eq_of_lt hi, hn]
  clear hm₆ z o
  refine wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => l' 0 ≤ rd m .gl 145 + 1 ∧ (∀ i < l' 0, rd m' .pr i = 0) ∧
    ∀ c, c ≠ .pr → ∀ i, rd m' c i = rd m₆ c i) ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ ?_ ?_)))
  · rintro j _ m' l' ⟨a, b, c⟩ hc
    have e145 : rd m' .gl 145 = rd m .gl 145 := (c _ (by decide) _).trans (g₆ _ (by decide) (by decide))
    have hc : ¬ rd m' .gl 145 < l' 0 := hc
    have hr := F.rows
    refine wp_seq (wp_clear fun m'' w => wp_set ?_)
    have e : ∀ m'', (&0 ⊞ #1 : Exp).eval m'' l' = l' 0 + 1 := fun _ => by show (l' 0 + 1) % 2 ^ 64 = _; omega
    rw [e]
    refine ⟨by show l' 0 + 1 ≤ _; omega, fun i hi => (w ..).trans ?_, fun c' hc' i => ((w ..).trans (rd_wr_col hc' ..)).trans (c c' hc' i)⟩
    have hi : i < l' 0 + 1 := hi
    show rd (wr m' .pr (l' 0) 0) .pr i = 0
    by_cases h : i = l' 0
    · subst h; exact rd_wr_same ..
    · rw [rd_wr_ne _ _ _ (by omega)]; exact b i (by omega)
  · rintro m₇ l₇ ⟨-, b, c⟩ hc
    have e145 : rd m₇ .gl 145 = rd m .gl 145 := (c _ (by decide) _).trans (g₆ _ (by decide) (by decide))
    have hc : rd m₇ .gl 145 < l₇ 0 := Decidable.not_not.mp hc
    have g₇ : ∀ i < 2 ^ 32, i ∉ ([32, 33, 34, 160, 161, 256, 257] : List Nat) → rd m₇ .gl i = rd m .gl i := fun i h1 h2 => (c _ (by decide) _).trans (g₆ i h1 h2)
    have s₇ : ser m₇ = ser m := g₇ 2 (by decide) (by decide)
    refine wp_call fun k _ => ?_
    rw [hP]
    refine wp_mono (reset_drop G (s₇ ▸ S.last)) fun m₈ l₈ ⟨D, h1, h2⟩ => ?_
    have q : ∀ c', c' ∉ ([.sl, .gl, .pr] : List Col) → ∀ i, rd m₈ c' i = rd m₆ c' i := fun c' h i => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      exact (D.same c' h.1 h.2.1 i).trans (c c' h.2.2 i)
    have q' : ∀ c', c' ∉ ([.lo, .lm, .lx, .lk, .lj, .la, .lh, .li, .ip, .il, .gl, .vh, .m4, .sl, .pr] : List Col) → ∀ i, rd m₈ c' i = rd m c' i := fun c' h i =>
      (q c' (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; simp [h]) i).trans
        (o₆ c' (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; simp [h]) i)
    have g : ∀ i < 2 ^ 32, 5 ≤ i → i ∉ ([8, 32, 33, 34, 160, 161, 256, 257] : List Nat) → rd m₈ .gl i = rd m .gl i := fun i h1 h2 h3 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h3
      exact (D.gl i h2 h1 h3.1).trans (g₇ i h1 (by simp [h3]))
    have gc : ∀ i < 2 ^ 32, 5 ≤ i → i ≠ 8 → rd m₈ .gl i = rd m₆ .gl i := fun i h1 h2 h3 => (D.gl i h2 h1 h3).trans (c _ (by decide) i)
    have e1 : R.ser m < R.ser m₈ := s₇ ▸ D.next
    have e2 : epoch m₈ = R.ser m₈ := D.start
    have B₈ : Bare m₈ := {
      empty := fun c' h i => (q c' (by revert c'; decide) i).trans (B₆.empty c' h i)
      lists := by simp only [q .lx (by decide)]; exact B₆.lists
      cells := by simp only [q .la (by decide), q .lh (by decide), q .li (by decide), q .ip (by decide), q .il (by decide)]; exact B₆.cells
      counts := by rw [gc 32 (by decide) (by decide) (by decide), gc 33 (by decide) (by decide) (by decide), gc 34 (by decide) (by decide) (by decide)]; exact B₆.counts
      none := by rw [gc 160 (by decide) (by decide) (by decide), gc 161 (by decide) (by decide) (by decide)]; exact B₆.none }
    refine ⟨{
      two := ⟨D.two, h2, D.empty⟩
      ser := ⟨by omega, e2.symm, h1⟩
      slots := by rw [g 5 (by decide) (by decide) (by decide)]; exact S.slots
      blank := by
        obtain ⟨v1, v2, v3⟩ := V₆
        rw [kind, kind, cnt, q .vh (by decide), q .vh (by decide), q .m4 (by decide), v1, v2, v3]; exact ⟨rfl, rfl, rfl, rfl⟩
      old := ⟨fun c' h i => by
          have := S.old c' (.tail _ h) i
          rw [q' c' ((by decide : ∀ c ∈ stampCols, c ∉ ([.lo, .lm, .lx, .lk, .lj, .la, .lh, .li, .ip, .il, .gl, .vh, .m4, .sl, .pr] : List Col)) c' h)]; omega,
        by have := S.rows.1; rw [g 64 (by decide) (by decide) (by decide)]; omega,
        by have := S.rows.2; rw [g 99 (by decide) (by decide) (by decide)]; omega⟩
      lists := B₈.levels (by
          unfold Levels.FileOk; simp only [Levels.nfile, g 35 (by decide) (by decide) (by decide), q' .rl (by decide)]; exact F.levels)
        ((q' .dw (by decide) 0).trans F.none)
      key := fun I _ => by have := S.old .ik (by decide) I; rw [q' .ik (by decide)]; omega
      proofs := fun a ha h => by
        rw [lastName, g 144 (by decide) (by decide) (by decide)] at ha
        rw [q' .ci (by decide), D.same .pr (by decide) (by decide), b _ (by have := F.name a ha; omega)] at h
        exact absurd rfl h
      marks := fun r c' h hm => marks r c' h (by rwa [q' .cm (by decide)] at hm) }, ⟨B₈.none, .inr ⟨slotOne, B₈.lists.2⟩, B₈.cells.2.2.2.1, B₈.cells.2.2.2.2.1⟩⟩

end Soulgem.R
