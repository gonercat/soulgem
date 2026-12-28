module

public import Soulgem.Checker.Report.Covered
public import Soulgem.Checker.Report.Applied
public import Soulgem.Whole.Accepts
public import Soulgem.Theory.Gate.Derived

/-! The report names what the file leaves unproved, and its sentences are types of theorems of the file. -/

@[expose] public section

namespace Soulgem

open R
open Report (T Owns Spelled Procs Adds Keeps Src Stage CUT written sp Uses Env Tells wp_say' wp_num rd_rp)

variable {Φ : Table} {f : File}

abbrev Low (m : Mem) (i : Nat) : Prop := rd m .gc (16 * i + 6) < 2 ^ 31

/-- `record`, `E` and `S` give the entry of a row and its type; row `i` of `gc` is row `i + 1` of the records. -/
structure Arrays (record : Nat → Option Name) (out : Name → Bool) (m : Mem) (f : File) (b : Bytes)
    (E : Nat → Name) (S : Nat → Tree) : Prop where
  own : Owns m f.Usual
  outside : ∀ r c, record r = some c → (rd m .co r ≠ 0 ↔ out c = true)
  stated : ∀ i < rd m .gl 145, rd m .ck (i + 1) = 1 → Low m i → ∃ c v l, .thm c v l ∈ f.decls ∧ record (i + 1) = some c.name ∧
    S i = c.type ∧ T m (rd m .ct (i + 1)) (S i)
  entry : ∀ i < rd m .gl 145, Spelled m (rd m .gc (16 * i)) (E i)
  cover : ∀ d ∈ f.decls, ∀ a ∈ d.names, ∃ i < rd m .gl 145, E i = a
  decl : ∀ i < rd m .gl 145, ∃ d ∈ f.decls, E i ∈ d.names ∧
    if d.isSafe then ∃ x ∈ d.consts, record (i + 1) = some (Φ.home x.name) else rd m .co (i + 1) ≠ 0
  length : rd m .gl 137 = b.length

structure Reports (f : File) (ls : List Line) : Prop where
  unproved : ∀ a, f.Unproved a ↔ .unproved a ∈ ls
  line : ∀ l ∈ ls, match l with
    | .unproved _ => True
    | .true φ => ∃ d ∈ f.decls, ∃ t, d.Proves t φ.tree ∧ (∀ c ∈ φ.tree.uses, f.Usual c) ∧ ¬ f.Unproved t
    | .note t => printable t
    | .accept .. => False

variable {m m' M : Mem} {b : Bytes} {E : Nat → Name} {S : Nat → Tree} {record : Nat → Option Name} {rank : Name → Nat}
  {out : Name → Bool} {Ok : Name → Option Tree → Prop}

/-- The lines `ls` after `k` rows were looked at for `UNPROVED`. -/
structure Lines (M : Mem) (U : Name → Prop) (E : Nat → Name) (S : Nat → Tree) (k : Nat) (ls : List Line) : Prop where
  all : ∀ i < k, rd M .co (i + 1) ≠ 0 → .unproved (E i) ∈ ls
  only : ∀ l ∈ ls, (∃ i < rd M .gl 145, rd M .co (i + 1) ≠ 0 ∧ l = .unproved (E i)) ∨ ∃ i φ, i < rd M .gl 145 ∧ rd M .ck (i + 1) = 1 ∧
    rd M .co (i + 1) = 0 ∧ Low M i ∧ S i = Sentence.tree φ ∧ (∀ c ∈ φ.tree.uses, U c) ∧ l = .true φ

theorem printLines_snoc (ls : List Line) (l : Line) : printLines ((ls ++ [l]).map Line.text) =
    printLines (ls.map Line.text) ++ (l.text ++ [lineEnd]) := by simp [printLines]

/-- The text so far is `ls`, unless it was cut. -/
structure Holds (M m : Mem) (ls : List Line) : Prop extends Stage M 0 m where
  text : rd m .rp 0 < CUT → written m (rd m .rp 0) = printLines (ls.map Line.text)

theorem Holds.next {ls ls' : List Line} {c : Bytes} (h : Holds M m ls) (A : Adds 0 m m' c)
    (e : printLines (ls'.map Line.text) = printLines (ls.map Line.text) ++ c) : Holds M m' ls' :=
  ⟨h.toStage.next A.toKeeps, fun g => by rw [e, A.text g, h.text (Nat.lt_of_le_of_lt A.len g)]⟩

theorem Report.Src.rp (h : Src M m) (i v : Nat) : Src M (wr m .rp i v) :=
  ⟨fun c hc j => (rd_wr_col (by rintro rfl; revert hc; decide) ..).trans (h.cols c hc j), fun j a b => (rd_wr_col (by decide) ..).trans (h.gl j a b),
    fun j hj => (rd_wr_col (by decide) ..).trans (h.nd j hj)⟩

theorem written_rp (i v k : Nat) : written (wr m .rp i v) k = written m k := List.map_congr_left fun j _ => by rw [rd_wr_col (by decide)]

section
variable {P : Fn → Stmt} {n : Nat} {l : Loc} {Q : Mem → Loc → Prop} (hP : Procs P) (A : Arrays (Φ := Φ) record out M f b E S)
include hP A

theorem print_ok {ls : List Line} (H : Holds M m ls) (h2 : l 2 = rd m .rp 0) {i : Nat} (h0 : l 0 = i) (hi : i < rd M .gl 145) (hn : rd M .gl 145 < 2 ^ 32)
    (hc : rd M .co (i + 1) = 0) (hk : rd M .ck (i + 1) = 1) (hl : Low M i)
    (hq : ∀ m' l', l' 0 = l 0 → (l' 1 = l 1 ∧ Holds M m' ls ∨
      l' 1 = (l 1 + 1) % 2 ^ 64 ∧ ∃ φ, S i = Sentence.tree φ ∧ (∀ c ∈ φ.tree.uses, f.Usual c) ∧ Holds M m' (ls ++ [.true φ])) → Q m' l') :
    Report.wp P n Report.reportP.print Q m l := by
  refine R.wp_seq (wp_say' hP H.toStage fun m2 l2 g2 A2 => ?_)
  have e0 : l2 0 = i := (g2 0 (by decide)).trans h0
  have H2 := H.toStage.next A2.toKeeps
  obtain ⟨c, v, all, -, -, -, ht⟩ := A.stated i hi hk hl
  have ect : (R.L .ct (.add (.var 0) (.lit 1))).eval m2 l2 = rd M .ct (i + 1) := by
    show rd m2 .ct ((l2 0 + 1) % 2 ^ 64) = _
    rw [H2.cols .ct (by decide), e0, Nat.mod_eq_of_lt (by omega)]
  refine R.wp_seq (R.wp_call fun k hk => ?_)
  rw [hP.tell]
  refine R.wp_mono (Report.tellP_ok (n := k) hP A.own (Δ := []) (t := S i) ⟨H2, trivial, rfl, rfl⟩
    (by show T M ((R.L .ct (.add (.var 0) (.lit 1))).eval m2 l2) (S i); rw [ect]; exact ht)) fun m3 l3 T3 => ?_
  have K3 := A2.toKeeps.trans T3.keeps
  refine R.wp_seq (wp_say' hP (H.toStage.next K3) fun m4 l4 g4 A4 => ?_)
  have K4 := K3.trans A4.toKeeps
  have q : ∀ y < 3, l4 y = l y := fun y hy => ((g4 y (by omega)).trans (ite_eq_right (by omega) : R.set _ 3 _ y = _)).trans (g2 y (by omega))
  refine R.wp_ite (fun c => R.wp_set (hq _ _ (q 0 (by decide)) (.inr ⟨?_, ?_⟩))) fun _ => R.wp_store (hq _ _ (q 0 (by decide)) (.inl ⟨q 1 (by decide), ?_⟩))
  · show (l4 1 + 1) % 2 ^ 64 = _; rw [q 1 (by decide)]
  · have c3 : l3 0 = 1 := (g4 3 (by decide)).symm.trans c.1
    obtain ⟨a, s, t3, e3, u3, A3, -⟩ := T3.says (by rw [c3]; decide)
    cases (c3 ▸ t3).one
    refine ⟨s, e3.symm, fun c hc => u3 c (by rw [← e3]; exact hc), H.next ((A2.trans A3).trans A4) ?_⟩
    rw [printLines_snoc]
    congr 1
    show trueLine s ++ _ = _ ++ sp (s.words false) ++ _
    simp [trueLine, trueText, sp, spaced, word, byte, lineEnd]
    rfl
  · show Holds M (wr m4 .rp 0 (l4 2)) ls
    rw [show l4 2 = rd m .rp 0 from (q 2 (by decide)).trans h2]
    generalize hm' : wr m4 .rp 0 (rd m .rp 0) = m5
    have r5 : ∀ j < 2 ^ 32, rd m5 .rp j = if j = 0 then rd m .rp 0 else rd m4 .rp j := fun j hj => by rw [← hm', rd_rp (rd_lt m .rp 0) (by decide) hj]
    refine ⟨⟨hm' ▸ (H.toStage.next K4).toSrc.rp .., by decide, by rw [r5 1 (by decide)]; exact (H.toStage.next K4).fine⟩, fun g => ?_⟩
    rw [r5 0 (by decide), ite_eq_left rfl] at g ⊢
    rw [← H.text g, ← K4.written, ← hm', written_rp]

def tables : Stmt → Bool
  | .store c _ _ => c == .rp || c == .rs
  | _ => true

set_option maxHeartbeats 400000 in
omit hP A in
theorem isword_tables : Report.iswordP.all tables = true ∧ ∀ g ∈ Report.iswordP.calls, g ∈ [Fn.can, .same, .isword] := by
  let Ok (s : Stmt) := s.all tables = true ∧ ∀ g ∈ s.calls, g ∈ [Fn.can, .same, .isword]
  have code : ∀ (K : List Tree) (t : Tree) (x : Nat) (s : Stmt), Ok s → Ok (t.code K x s) := by
    intro K t
    induction t with
    | app f a hf ha | lam f a hf ha | pi f a hf ha =>
      intro x s h
      have := hf (x + 1) _ (show Ok (x + 1 ≔ argE (L .nd &x) ;; a.code K (x + 1) s) by
        have := ha (x + 1) s h; simp_all [Ok, Stmt.all, Stmt.calls, tables])
      unfold Tree.code; split <;> simp_all [Ok, Stmt.all, Stmt.calls, tables, when]
    | sort l => intro x s h; cases l <;> unfold Tree.code <;> split <;> simp_all [Ok, Stmt.all, Stmt.calls, tables, when]
    | _ => intro x s h; unfold Tree.code; split <;> simp_all [Ok, Stmt.all, Stmt.calls, tables, when]
  have go : ∀ ts i, Ok (Report.iswordP.go i ts) := by
    intro ts
    induction ts with
    | nil => exact fun _ => ⟨rfl, nofun⟩
    | cons t ts ih =>
      intro i
      have h1 := code ((Report.ops.map (·.1)).take i) t 2 (0 ≔ #1) (by simp [Ok, Stmt.all, Stmt.calls, tables])
      have h2 := ih (i + 1)
      exact ⟨by rw [Report.iswordP.go, Stmt.all, h1.1, h2.1]; rfl, fun g h => (List.mem_append.mp h).elim (h1.2 g) (h2.2 g)⟩
  obtain ⟨h1, h2⟩ := go (Report.ops.map (·.1)) 0
  constructor
  · simp only [Report.iswordP, Stmt.all, h1, tables, Bool.true_and, Bool.or_false]
  · simpa only [Report.iswordP, Stmt.calls, List.nil_append] using h2

omit A in
theorem can_ok (m : Mem) (l : Loc) (x : Nat) (es : List Exp) :
    Report.wp P n (.call x .can es) (fun m' l' => (∀ c, c ≠ .rp → c ≠ .rs → ∀ i, rd m' c i = rd m c i) ∧ ∀ y ≠ x, l' y = l y) m l := by
  refine R.wp_call fun k _ => ?_
  refine R.wp_mono (Q' := fun m' _ => ∀ c, c ≠ .rp → c ≠ .rs → ∀ i, rd m' c i = rd m c i) ?_ fun _ _ h => ⟨h, fun y hy => ite_eq_right hy⟩
  refine R.wp_calls (S := [.can, .same, .isword]) (ok := tables) ?_ ?_ (fun _ => trivial) ?_ ?_ fun _ _ _ _ => rfl
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [hP.can]; exact ⟨by decide +kernel, by decide +kernel⟩
    · rw [hP.same]; exact ⟨by decide +kernel, by decide +kernel⟩
    · rw [hP.isword]; exact isword_tables
  · intro c i e m' l h j c' h1 h2 i'
    simp only [tables] at h
    exact (rd_wr_col (by rintro rfl; revert h; simp [h1, h2]) ..).trans (j c' h1 h2 i')
  · rw [hP.can]; decide +kernel
  · rw [hP.can]; decide +kernel

theorem line_ok {ls : List Line} (H : Holds M m ls) {i : Nat} (h0 : l 0 = i) (hi : i < rd M .gl 145) (hn : rd M .gl 145 < 2 ^ 32)
    (hc : rd M .co (i + 1) = 0) (hk : rd M .ck (i + 1) = 1) (hl : Low M i)
    (hq : ∀ m' l', l' 0 = l 0 → (l' 1 = l 1 ∧ Holds M m' ls ∨
      l' 1 = (l 1 + 1) % 2 ^ 64 ∧ ∃ φ, S i = Sentence.tree φ ∧ (∀ c ∈ φ.tree.uses, f.Usual c) ∧ Holds M m' (ls ++ [.true φ])) → Q m' l') :
    Report.wp P n Report.reportP.line Q m l := by
  refine R.wp_seq (R.wp_set (R.wp_seq (R.wp_set (R.wp_seq (R.wp_store (R.wp_seq (R.wp_store (R.wp_seq ?_))))))))
  refine R.wp_mono (can_ok hP _ _ _ _) fun m2 l2 ⟨h2, g2⟩ => R.wp_seq (R.wp_store (R.wp_seq (Report.wp_need fun c3 => ?_)))
  have q : ∀ y < 3, l2 y = R.set l 2 (rd m .rp 0) y := fun y hy => (g2 y (by omega)).trans (ite_eq_right (by omega) : R.set _ 5 _ y = _)
  have h2 : ∀ c, c ≠ .rp → c ≠ .rs → ∀ i, rd m2 c i = rd m c i := fun c h h' i => (h2 c h h' i).trans ((rd_wr_col h ..).trans (rd_wr_col h ..))
  have S2 : Src M m2 := ⟨fun c hc i => (h2 c (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) i).trans (H.cols c hc i),
    fun i a b => (h2 .gl (by decide) (by decide) i).trans (H.gl i a b), fun i hi => (h2 .nd (by decide) (by decide) i).trans (H.nd i hi)⟩
  rw [show (Exp.var 2).eval m2 l2 = rd m .rp 0 from q 2 (by decide)] at c3 ⊢
  have r0 : rd (wr m2 .rp 0 (rd m .rp 0)) .rp 0 = rd m .rp 0 := by rw [rd_rp (rd_lt m .rp 0) (by decide) (by decide), ite_eq_left rfl]
  have H3 : Holds M (wr m2 .rp 0 (rd m .rp 0)) ls := ⟨⟨S2.rp .., by decide, c3⟩, fun g => by
    rw [r0] at g ⊢
    rw [written_rp, ← H.text g]
    exact List.map_congr_left fun j _ => by rw [h2 .ou (by decide) (by decide)]⟩
  change Report.wp P n _ Q (wr m2 .rp 0 (rd m .rp 0)) l2
  generalize wr m2 .rp 0 (rd m .rp 0) = m3 at *
  have no : ∀ l3 : Loc, (∀ y < 3, l3 y = l2 y) → Q m3 l3 := fun l3 g =>
    hq _ _ ((g 0 (by decide)).trans (q 0 (by decide))) (.inl ⟨(g 1 (by decide)).trans (q 1 (by decide)), H3⟩)
  refine R.wp_ite (fun _ => print_ok hP A H3 ((q 2 (by decide)).trans r0.symm) ((q 0 (by decide)).trans h0) hi hn hc hk hl fun m' l' e h => ?_) fun _ => ?_
  · rw [show l2 0 = l 0 from q 0 (by decide), show l2 1 = l 1 from q 1 (by decide)] at *
    exact hq m' l' e h
  · refine R.wp_seq (R.wp_set (R.wp_ite (fun _ => R.wp_set ?_) fun _ => R.wp_set ?_))
    all_goals exact no _ fun y hy => (ite_eq_right (by omega) : R.set _ 4 _ y = _).trans (ite_eq_right (by omega) : R.set _ 5 _ y = _)

theorem reportP_ok (h : Src M m) : Report.wp P n Report.reportP (fun m' l' => ∃ ls, Lines M f.Usual E S (rd M .gl 145) ls ∧
    written m' (l' 0) = (Output.accept b.length ls).text) m l := by
  refine R.wp_seq (Report.wp_need fun hn => ?_)
  have hn : rd M .gl 145 < 2 ^ 32 := h.gl 145 (by decide) (by decide) ▸ hn
  refine R.wp_seq (R.wp_store (R.wp_seq (R.wp_store (R.wp_seq (R.wp_store ?_)))))
  have h : Src M (wr m .rp Report.MASK 255) := h.rp ..
  change Report.wp P n _ _ (wr (wr (wr m .rp Report.MASK 255) .rp 0 0) .rp 1 3) l
  generalize wr m .rp Report.MASK 255 = m at *
  have H1 : Holds M (wr (wr m .rp 0 0) .rp 1 3) [] := ⟨⟨(h.rp ..).rp .., by decide, by rw [rd_rp (by decide) (by decide) (by decide), ite_eq_left rfl]⟩, fun _ => by
    rw [rd_rp (by decide) (by decide) (by decide), ite_eq_right (by decide), rd_rp (by decide) (by decide) (by decide)]; rfl⟩
  have nx : ∀ {x : Nat}, x < rd M .gl 145 → (x + 1) % 2 ^ 64 = x + 1 := fun h => by omega
  have lim : ∀ {m' l'}, Src M m' → ((R.C 145).eval m' l') = rd M .gl 145 := fun h => h.gl 145 (by decide) (by decide)
  have nam : ∀ {m' l'}, Src M m' → l' 0 < rd M .gl 145 → ((Report.named (.var 0)).holds m' l' ↔ rd M .co (l' 0 + 1) ≠ 0) := fun {m' l'} h g => by
    show ¬ rd m' .co ((l' 0 + 1) % 2 ^ 64) = 0 ↔ _
    rw [h.cols .co (by decide), nx g]
  refine R.wp_seq (R.wp_set (R.wp_seq (R.wp_set (R.wp_seq (R.wp_set (R.wp_seq ?_))))))
  refine R.wp_loop (fun m' l' => l' 0 ≤ rd M .gl 145 ∧ ∃ ls, Lines M f.Usual E S (l' 0) ls ∧ Holds M m' ls ∧ l' 1 = ls.length ∧ ls.length ≤ l' 0)
    ⟨Nat.zero_le _, [], ⟨nofun, nofun⟩, H1, rfl, Nat.zero_le _⟩ ?_ ?_
  · rintro k _ m2 l2 ⟨h1, ls, L, H, h2, h3⟩ hc
    have hc : l2 0 < (R.C 145).eval m2 l2 := hc
    rw [lim H.toSrc] at hc
    have step : ∀ m3 l3, l3 0 = l2 0 → (∃ ls, Lines M f.Usual E S (l2 0 + 1) ls ∧ Holds M m3 ls ∧ l3 1 = ls.length ∧ ls.length ≤ l2 0 + 1) →
        Report.wp P k (0 ≔ .add (.var 0) (.lit 1)) (fun m' l' => l' 0 ≤ rd M .gl 145 ∧ ∃ ls, Lines M f.Usual E S (l' 0) ls ∧ Holds M m' ls ∧ l' 1 = ls.length ∧ ls.length ≤ l' 0) m3 l3 :=
      fun m3 l3 e h => R.wp_set (by
        show (l3 0 + 1) % 2 ^ 64 ≤ _ ∧ ∃ ls, Lines M f.Usual E S ((l3 0 + 1) % 2 ^ 64) ls ∧ _ ∧ _ ∧ _ ≤ (l3 0 + 1) % 2 ^ 64
        rw [e, nx hc]; exact ⟨hc, h⟩)
    refine R.wp_seq (Report.wp_when (fun c => ?_) fun c => step _ _ rfl ⟨ls, ⟨fun i hi hn => ?_, L.only⟩, H, h2, Nat.le_succ_of_le h3⟩)
    · have c := (nam H.toSrc hc).mp c
      refine R.wp_seq (wp_say' hP H.toStage fun m3 l3 g3 A3 => ?_)
      refine R.wp_seq (wp_say' hP (H.toStage.next A3.toKeeps) fun m4 l4 g4 A4 => ?_)
      have A4 := A3.trans A4
      have q : ∀ y < 15, l4 y = l2 y := fun y hy => (g4 y hy).trans (g3 y hy)
      refine R.wp_seq (R.wp_call fun j hj => ?_)
      rw [hP.spell]
      have e : (R.L .gc (.shl 4 (.var 0))).eval m4 l4 = rd M .gc (16 * l2 0) := by
        show rd m4 .gc (l4 0 * 2 ^ 4 % 2 ^ 64) = _
        rw [(H.toSrc.next A4.toKeeps).cols .gc (by decide), q 0 (by decide)]
        exact Report.rd_congr _ _ (by omega)
      refine R.wp_mono (Report.spellP_ok (M := M) (n := j) hP (a := E (l2 0)) (by
        show Spelled M ((R.L .gc (.shl 4 (.var 0))).eval m4 l4) _; rw [e]; exact A.entry _ hc) (H.toStage.next A4.toKeeps)) fun m5 l5 A5 => ?_
      have A5 := A4.trans A5
      refine R.wp_seq (wp_say' hP (H.toStage.next A5.toKeeps) fun m6 l6 g6 A6 => R.wp_set ?_)
      have A6 := A5.trans A6
      have q6 : ∀ y < 15, l6 y = l2 y := fun y hy => ((g6 y hy).trans (ite_eq_right (by omega) : R.set _ 15 _ y = _)).trans (q y hy)
      refine step _ _ (q6 0 (by decide)) ⟨ls ++ [.unproved (E (l2 0))], ⟨fun i hi hn => ?_, fun l hl => ?_⟩, H.next A6 ?_, ?_, by rw [List.length_append]; exact Nat.succ_le_succ h3⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact List.mem_append_left _ (L.all i hi hn)
        · simp
      · rcases List.mem_append.mp hl with hl | hl
        · exact L.only l hl
        · exact .inl ⟨_, hc, c, List.mem_singleton.mp hl⟩
      · rw [printLines_snoc]; simp [Line.text, word, byte, lineEnd]
      · show (l6 1 + 1) % 2 ^ 64 = _
        rw [q6 1 (by decide), h2, List.length_append]; exact nx (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact L.all i hi hn
      · exact absurd ((nam H.toSrc hc).mpr hn) c
  rintro m2 l2 ⟨h1, ls, L, H, h2, h3⟩ hc
  have hc : ¬ l2 0 < (R.C 145).eval m2 l2 := hc
  rw [lim H.toSrc] at hc
  rw [(by omega : l2 0 = rd M .gl 145)] at L h3
  refine R.wp_seq (R.wp_set (R.wp_seq ?_))
  refine R.wp_loop (fun m' l' => l' 0 ≤ rd M .gl 145 ∧ ∃ ls, Lines M f.Usual E S (rd M .gl 145) ls ∧ Holds M m' ls ∧ l' 1 = ls.length ∧ ls.length ≤ rd M .gl 145 + l' 0)
    ⟨Nat.zero_le _, ls, L, H, h2, Nat.le_add_right_of_le h3⟩ ?_ ?_
  · rintro k _ m3 l3 ⟨h1, ls, L, H, h2, h3⟩ hc
    have hc : l3 0 < (R.C 145).eval m3 l3 := hc
    rw [lim H.toSrc] at hc
    have step : ∀ m4 l4, l4 0 = l3 0 → (∃ ls, Lines M f.Usual E S (rd M .gl 145) ls ∧ Holds M m4 ls ∧ l4 1 = ls.length ∧ ls.length ≤ rd M .gl 145 + (l3 0 + 1)) →
        Report.wp P k (0 ≔ .add (.var 0) (.lit 1)) (fun m' l' => l' 0 ≤ rd M .gl 145 ∧ ∃ ls, Lines M f.Usual E S (rd M .gl 145) ls ∧ Holds M m' ls ∧ l' 1 = ls.length ∧ ls.length ≤ rd M .gl 145 + l' 0) m4 l4 :=
      fun m4 l4 e h => R.wp_set (by
        show (l4 0 + 1) % 2 ^ 64 ≤ _ ∧ ∃ ls, Lines M f.Usual E S (rd M .gl 145) ls ∧ _ ∧ _ ∧ _ ≤ rd M .gl 145 + (l4 0 + 1) % 2 ^ 64
        rw [e, nx hc]; exact ⟨by omega, h⟩)
    refine R.wp_seq (Report.wp_when (fun c => ?_) fun _ => step _ _ rfl ⟨ls, L, H, h2, by omega⟩)
    obtain ⟨c1, c2, c3⟩ := c
    have c1 : rd M .co (l3 0 + 1) = 0 := Decidable.not_not.mp fun h => c1 ((nam H.toSrc hc).mpr h)
    have c2 : rd m3 .ck ((l3 0 + 1) % 2 ^ 64) = 1 := c2
    rw [H.cols .ck (by decide), nx hc] at c2
    have c3 : rd m3 .gc ((l3 0 * 2 ^ 4 % 2 ^ 64 + 6) % 2 ^ 64) < 2 ^ 31 := c3
    rw [H.cols .gc (by decide), show (l3 0 * 2 ^ 4 % 2 ^ 64 + 6) % 2 ^ 64 = 16 * l3 0 + 6 by omega] at c3
    refine line_ok hP A H rfl hc hn c1 c2 c3 fun m4 l4 e h => step _ _ e ?_
    rcases h with ⟨h, H'⟩ | ⟨h, φ, h4, h5, H'⟩
    · exact ⟨ls, L, H', h.trans h2, by omega⟩
    · refine ⟨ls ++ [.true φ], ⟨fun i hi hn => List.mem_append_left _ (L.all i hi hn), fun l hl => ?_⟩, H', ?_, by rw [List.length_append]; exact Nat.succ_le_succ h3⟩
      · rcases List.mem_append.mp hl with hl | hl
        · exact L.only l hl
        · exact .inr ⟨l3 0, φ, hc, c2, c1, c3, h4, h5, List.mem_singleton.mp hl⟩
      · rw [h, h2, List.length_append]; exact Nat.mod_eq_of_lt (by omega)
  rintro m3 l3 ⟨h1, ls, L, H, h2, h3⟩ _
  refine R.wp_seq (wp_say' hP H.toStage fun m4 l4 g4 A4 => ?_)
  have e1 : (R.C 137).eval m4 l4 = b.length := ((H.toSrc.next A4.toKeeps).gl 137 (by decide) (by decide)).trans A.length
  refine R.wp_seq (wp_num hP (H.toStage.next A4.toKeeps) (rd_lt m4 .gl _) fun m5 v5 A5 => ?_)
  rw [e1] at A5
  have A5 := A4.trans A5
  refine R.wp_seq (wp_say' hP (H.toStage.next A5.toKeeps) fun m6 l6 g6 A6 => ?_)
  have A6 := A5.trans A6
  have e2 : l6 1 = ls.length := ((g6 1 (by decide)).trans (g4 1 (by decide))).trans h2
  refine R.wp_seq (wp_num hP (H.toStage.next A6.toKeeps) (by show l6 1 < _; omega) fun m7 v7 A7 => ?_)
  rw [show (Exp.var 1).eval m6 l6 = ls.length from e2] at A7
  have A7 := A6.trans A7
  refine R.wp_seq (wp_say' hP (H.toStage.next A7.toKeeps) fun m8 l8 g8 A8 => R.wp_seq (Report.wp_need fun c => R.wp_set ⟨ls, L, ?_⟩))
  have A8 := A7.trans A8
  show written m8 (rd m8 .rp 0) = _
  rw [A8.text c, H.text (Nat.lt_of_le_of_lt A8.len c), Output.text, Output.lines, printLines_snoc]
  simp [Line.text, word, byte, lineEnd]

end

theorem report_ok {P : Fn → Stmt} (hp : Procs P) (h : Src M m) (hP : Passed f Φ) (hm : ∀ c ∈ Φ.safe, Mark Φ Ok rank out c (f.proof c))
    (A : Arrays (Φ := Φ) record out M f b E S) (k : Nat) (l : Loc) :
    Report.wp P k Report.reportP (fun m' l' => ∃ ls, Reports f ls ∧ written m' (l' 0) = (Output.accept b.length ls).text) m l := by
  refine R.wp_mono (reportP_ok hp A h) ?_
  rintro m' l' ⟨ls, L, hw⟩
  refine ⟨ls, ?_, hw⟩
  have named {i : Nat} (hi : i < rd M .gl 145) : f.Unproved (E i) ↔ rd M .co (i + 1) ≠ 0 := by
    obtain ⟨d, hd, ha, h⟩ := A.decl i hi
    split at h
    · next hs =>
      obtain ⟨x, hx, hr⟩ := h
      rw [hP.unproved_iff hm hd hs hx ha, ← A.outside _ _ hr]
    · next hs => exact ⟨fun _ => h, fun _ => .inl ⟨d, hd, ha, Bool.eq_false_iff.mpr hs⟩⟩
  constructor
  · refine fun a => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨d, hd, ha⟩ : ∃ d ∈ f.decls, a ∈ d.names := by
        rcases h with ⟨d, hd, ha, -⟩ | ⟨x, hn, ⟨c, u, hc, rfl⟩, -⟩
        · exact ⟨d, hd, ha⟩
        · have : ∀ {y}, f.Needs a y → y = a ∨ ∃ d ∈ f.decls, a ∈ d.names := fun h => by
            induction h with
            | self => exact .inl rfl
            | step _ hd hb _ ih => exact .inr (ih.elim (fun e => ⟨_, hd, e ▸ hb⟩) id)
          rcases this hn with e | h
          · exact ⟨_, hc, e ▸ .head _⟩
          · exact h
      obtain ⟨i, hi, rfl⟩ := A.cover d hd a ha
      exact L.all i hi ((named hi).mp h)
    · rcases L.only _ h with ⟨i, hi, h1, h2⟩ | ⟨r, φ, -, -, -, -, -, -, h2⟩
      · cases h2; exact (named hi).mpr h1
      · cases h2
  · intro l hl
    rcases L.only _ hl with ⟨i, hi, h1, rfl⟩ | ⟨r, φ, h0, h1, h2, hk, h3, h4, rfl⟩
    · trivial
    · obtain ⟨c, v, all, hd, hn, ht, -⟩ := A.stated r h0 h1 hk
      refine ⟨_, hd, c.name, ⟨rfl, ht.symm.trans h3⟩, h4, fun h => ?_⟩
      have h6 := (hP.unproved_iff hm hd rfl (.head _) (.head _)).mp h
      have h7 := hP.statement (Passed.mem_infos hd (.head _))
      rw [Φ.home_eq h7.2.1 h7.2.2, ← A.outside _ _ hn] at h6
      exact h6 h2

theorem reportOk {S : Store} {P : Program S} {p : Fn → Stmt} (hp : Procs p)
    (h : ∀ F b f Φ (C : S.Ctx Φ) t, P.Tied F b f → Passed f Φ → P.For C F f → P.report F t →
      ∃ record M m k l m' l' E T, Arrays (Φ := Φ) record (S.out C) M f b E T ∧ Src M m ∧
        Report.reportP.exec p k m l = .go m' l' ∧ written m' (l' 0) = t) :
    P.ReportOk := by
  intro F b f Φ C hT hg hC hm t hr
  obtain ⟨record, M, m, k, l, m', l', E, T, hA, hs, h1, h2⟩ := h F b f Φ C t hT hg hC hr
  rw [hC.proofs] at hm
  have := report_ok hp hs hg hm hA k l
  simp only [Report.wp, R.wp, h1] at this
  obtain ⟨ls, R, h3⟩ := this
  exact ⟨ls, h2.symm.trans h3, R.unproved, R.line⟩

end Soulgem
