module

public import Soulgem.Checker.Report.Terms

@[expose] public section

namespace Soulgem.Layout

open R (Exp Cnd Stmt Mem Loc rd)

variable {m : Mem} {j N : Nat} {bs : Base} {U : Name → Prop} {E : Nat → Name} {S : Nat → Tree}

def Named (m : Mem) (i : Nat) : Prop := rd m .co (i + 1) ≠ 0

def Kept (m : Mem) (r : Nat) : Prop := view m 87 ((r + 2 ^ 64 - 1) % 2 ^ 64) < 2 ^ 31

theorem named_holds {e : Exp} {l : Loc} : (named e).holds m l ↔ Named m (e.eval m l) := by
  have : rd m .co ((e.eval m l + 1) % 2 ^ 64) = rd m .co (e.eval m l + 1) := by
    unfold rd; rw [Nat.mod_mod_of_dvd _ (by decide)]
  exact Iff.of_eq (congrArg (¬ · = 0) this)

structure Listed (m : Mem) (bs : Base) (U : Name → Prop) (E : Nat → Name) (S : Nat → Tree)
    (k : Nat) (ls : List Line) : Prop where
  all : ∀ i < k, Named m i → .unproved (E i) ∈ ls
  only : ∀ l ∈ ls, (∃ i < k, Named m i ∧ l = .unproved (E i)) ∨ ∃ r φ, r ≤ view m 88 8 ∧ rd m .ck r = 1 ∧ rd m .co r = 0 ∧ Kept m r ∧
    S r = Sentence.tree φ ∧ (∀ c ∈ φ.tree.uses, U c) ∧ l = .true φ

def tally (m : Mem) : Nat → Nat
  | 0 => 0
  | k + 1 => tally m k + if rd m .co (k + 1) = 0 then 0 else 1

theorem tally_le {m : Mem} : ∀ k, tally m k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by have := tally_le (m := m) k; unfold tally; split <;> omega

theorem tally_mono {m : Mem} {a b : Nat} (h : a ≤ b) : tally m a ≤ tally m b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)

theorem tally_next {m : Mem} {i : Nat} (hn : Named m i) : tally m (i + 1) = tally m i + 1 := by
  rw [tally, ite_eq_right hn]

theorem tally_lt {m : Mem} {a i b : Nat} (h : a ≤ i) (hi : i < b) (hn : Named m i) : tally m a < tally m b := by
  have h1 := tally_mono (m := m) h
  have h2 := tally_next hn
  have h3 : tally m (i + 1) ≤ tally m b := tally_mono hi
  omega

structure Some (m : Mem) (bs : Base) (U : Name → Prop) (E : Nat → Name) (S : Nat → Tree)
    (k u : Nat) (ls : List Line) : Prop where
  le : u ≤ tally m k
  bound : k ≤ view m 88 8
  all : u = tally m k → ∀ i < k, Named m i → .unproved (E i) ∈ ls
  only : ∀ l ∈ ls, (∃ i < k, Named m i ∧ l = .unproved (E i)) ∨ ∃ r φ, r ≤ view m 88 8 ∧ rd m .ck r = 1 ∧ rd m .co r = 0 ∧ Kept m r ∧
    S r = Sentence.tree φ ∧ (∀ c ∈ φ.tree.uses, U c) ∧ l = .true φ

theorem Some.listed {ls : List Line} {k : Nat} (h : Some m bs U E S k (tally m (view m 88 8)) ls) :
    Listed m bs U E S (view m 88 8) ls where
  all i hi hn := by
    have e := Nat.le_antisymm h.le (tally_mono h.bound)
    refine h.all e i (Nat.lt_of_not_le fun hk => ?_) hn
    exact absurd (tally_lt hk hi hn) (by omega)
  only l hl := (h.only l hl).imp_left fun ⟨i, hi, x⟩ => ⟨i, Nat.lt_of_lt_of_le hi h.bound, x⟩

structure Names (m : Mem) (bs : Base) (U : Name → Prop) (E : Nat → Name) (S : Nat → Tree) :
    Prop extends Owns bs m U where
  entry : ∀ i < view m 88 8, Named m i → Spelled m (view m 86 i) (E i)
  stated : ∀ r ≤ view m 88 8, rd m .ck r = 1 → Kept m r → T bs m (rd m .ct r) (S r)

theorem printLines_snoc (ls : List Line) (l : Line) : printLines ((ls ++ [l]).map Line.text) =
    printLines (ls.map Line.text) ++ (l.text ++ [lineEnd]) := by simp [printLines]

theorem lt_succ {i a : Nat} : i < a + 1 ↔ i < a ∨ i = a := Nat.lt_succ_iff_lt_or_eq

variable (H : ∀ j < N, Good m j) (A : Names m bs U E S)
include H A

theorem lines_ok : ∀ j, j < N → view m 70 j = 10 → ∃ ls, Some m bs U E S (view m 71 j) (view m 73 j) ls ∧
    ls.length = view m 72 j ∧ text (itemsOf m) j = printLines (ls.map Line.text) := by
  refine ind fun j ih hj hk => ?_
  have h := (H j hj).is (k := 10) (c := lines) hk (by simp [rules])
  have inc {a b k : Nat} (h : a < k) (hk : k < 2 ^ 64) (hb : b = (a + 1) % 2 ^ 64) : b = a + 1 := by omega
  have small {i : Nat} : view m 88 i < 2 ^ 64 := R.rd_lt m .gl _
  rcases h.holds with ⟨h1, h2, h2', h3⟩ |
    ⟨⟨h1, h2⟩, ⟨h3', h3, h4, h4'⟩, h5, ⟨h6, h7⟩, h8, ⟨h9, h9'⟩, h10, h11⟩ |
    ⟨⟨h1, h2⟩, ⟨h3, h3'⟩, ⟨h4, h5⟩, h0, h6, h7, hs, h8, h9, h10⟩
  · have h1 : view m 71 j = 0 := h1
    have h2 : view m 72 j = 0 := h2
    have h2' : view m 73 j = 0 := h2'
    exact ⟨[], ⟨by rw [h1, h2']; exact Nat.zero_le _, by rw [h1]; exact Nat.zero_le _,
      fun _ i hi => absurd hi (by rw [h1]; exact Nat.not_lt_zero _), nofun⟩, by simp [h2], h.text h3⟩
  all_goals
    obtain ⟨ls, L, hl, w⟩ := ih _ h1 (Nat.lt_trans h1 hj) h2
  · have t0 := tok_text H hj h (by decide) h8 rfl
    simp only [Cnd.holds, Exp.eval, peek_eval, fA, fB, fC, fD, it, item, Layout.j, n, entryName, entries] at h3' h3 h4 h4' h6 h7 h9 h9' h10 L hl w
    have h5 : Named m (view m 74 j) := (named_holds (e := fD Layout.j) (l := fun _ => j)).mp h5
    generalize view m 74 j = i at *
    have h3' := Nat.not_lt.mp h3'
    have h4 := inc h3 small h4
    have cq := tally_le (m := m) (view m 71 (view m (60 + 0) j))
    have hu := L.le
    have h4' := inc (Nat.lt_of_le_of_lt (Nat.le_trans hu cq) (Nat.lt_of_le_of_lt h3' h3)) small h4'
    have cs := tally_next h5
    have cm := tally_mono (m := m) h3'
    have t1 := name_text H _ (Nat.lt_trans h9 hj) h9' _ (h10 ▸ A.entry _ h3 h5)
    refine ⟨ls ++ [.unproved (E i)], ⟨by rw [h4, h4']; omega, by rw [h4]; exact h3, fun e x hx hn => ?_, fun l hl => ?_⟩,
      by rw [List.length_append, hl, inc h6 (by decide) h7]; rfl, ?_⟩
    · rw [h4, h4', cs] at e
      rw [h4] at hx
      rcases lt_succ.mp hx with hx | rfl
      · refine List.mem_append_left _ (L.all (by omega) x (Nat.lt_of_not_le fun hk => ?_) hn)
        exact absurd (tally_lt hk hx hn) (by omega)
      · simp
    · rcases List.mem_append.mp hl with hl | hl
      · exact (L.only l hl).imp_left fun ⟨x, hx, y⟩ => ⟨x, by omega, y⟩
      · exact .inl ⟨i, by omega, h5, List.mem_singleton.mp hl⟩
    · rw [h.text h11, printLines_snoc]
      simp only [pieces, itemsOf] at *
      rw [w, t0, t1]
      simp [Line.text, word, byte, lineEnd]
  · obtain ⟨⟨⟨h8, h8'⟩, h8a, h8b⟩, h8c⟩ := h8
    have h8a : view m 71 (view m (60 + 6) j) = 0 := h8a
    have h8b : view m 72 (view m (60 + 6) j) = rd m .ct (view m 74 j) := h8b
    have h0 : view m 74 j ≤ view m 88 8 := Nat.not_lt.mp h0
    have hs : Kept m (view m 74 j) := hs
    have ht : T bs m (rd m .ct (view m 74 j)) (S (view m 74 j)) := A.stated _ h0 h6 hs
    generalize ha : S (view m 74 j) = t at ht
    have r := term_ok H A.toOwns _ (Nat.lt_trans h8 hj) h8' t (h8b ▸ ht)
    simp only [Exp.eval, peek_eval, it, item, Layout.j] at r
    rw [h8a, binders_zero, show tyAt m (view m 73 (view m (60 + 6) j)) = _ from isProp_ty h9] at r
    obtain ⟨⟨s, e, -, w', -⟩, u⟩ := r
    have w' := w' h8c
    have e : Sentence.tree s = t := e
    simp only [Cnd.holds, Exp.eval, peek_eval, fA, fB, fC, fD, it, item, Layout.j, n] at h3 h3' h4 h5 h6 h7 w' L hl w
    refine ⟨ls ++ [.true s], ⟨by rw [h3, h3']; exact L.le, h3 ▸ L.bound,
      fun e i hi hn => List.mem_append_left _ (L.all (h3 ▸ h3' ▸ e) i (h3 ▸ hi) hn), fun l hl => ?_⟩,
      by rw [List.length_append, hl, inc h4 (by decide) h5]; rfl, ?_⟩
    · rcases List.mem_append.mp hl with hl | hl
      · exact (L.only l hl).imp_left fun ⟨i, hi, x⟩ => ⟨i, h3 ▸ hi, x⟩
      · exact .inr ⟨view m 74 j, s, h0, h6, h7, hs, ha.trans e.symm, e ▸ u, List.mem_singleton.mp hl⟩
    · rw [h.text h10, printLines_snoc]
      simp only [pieces, itemsOf] at *
      rw [w, w']
      simp [Line.text, trueLine, trueText, sp, spaced, word, byte, lineEnd]
      rfl

theorem report_ok (hj : j < N) (hk : view m 70 j = 11)
    (hc : view m 73 (view m (60 + 0) j) = tally m (view m 88 8)) : ∃ ls, Listed m bs U E S (view m 88 8) ls ∧
    text (itemsOf m) j = (Output.accept (view m 88 0) ls).text := by
  have h := (H j hj).is (k := 11) (c := report) hk (by simp [rules])
  obtain ⟨⟨h1, h2⟩, h4, h5, h9, h10, h11, h12⟩ := h.holds
  obtain ⟨ls, L, hl, w⟩ := lines_ok H A _ (Nat.lt_trans h1 hj) h2
  have t1 := tok_text H hj h (by decide) h4 rfl
  have t2 := small_text H hj h5
  have t3 := tok_text H hj h (by decide) h9 rfl
  have t4 := small_text H hj h10
  have t5 := tok_text H hj h (by decide) h11 rfl
  simp only [Cnd.holds, Exp.eval, peek_eval, fA, fB, it, item, Layout.j, n, inputLength] at L hl w t2 t4
  refine ⟨ls, (hc ▸ L).listed, ?_⟩
  rw [h.text h12, Output.text, Output.lines, printLines_snoc]
  simp only [pieces, itemsOf] at *
  rw [w, t1, t2, t3, t4, t5, ← hl]
  simp [Line.text, word, byte, lineEnd]

end Soulgem.Layout
