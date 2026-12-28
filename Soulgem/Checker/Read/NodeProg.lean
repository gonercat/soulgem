module

public import Soulgem.Checker.Read.Leaves

/-! Adds one term: the search gives a kind and three numbers, and the parts are existing terms. Every test comes before
the first store. -/

@[expose] public section

namespace Soulgem.Reader

open R

/-! Locals: 0 to 3 arguments, 31 number of the new term in the run, 36 to 39 and 43 to 47 as in the reader. -/

def top : Exp := .load .gl (c 37)

def isThere (r : Nat) : Cnd := .and (.lt (x r) top)
  (.and (.or (.lt (x r) (.load .gl (c 36))) (.not (.lt (x r) (c (2 ^ 30))))) (.not (.eq (.load .nd (x r)) (c 0))))

def nameThere (r : Nat) : Cnd := .and (.not (.lt (.load .gl (c 144)) (x r))) (.lt (x r) (c (2 ^ 31)))

def putMask : Stmt := .store .mk up (x 43)

def morePair (kind : Nat) : Stmt :=
  .set 37 (x 1) ;; .set 38 (x 2) ;; need (.and (isThere 37) (isThere 38)) ;; pairMask kind ;; putMask ;; .store .nd up (pairWord kind)

def moreLet : Stmt :=
  .set 36 (x 1) ;; .set 37 (x 2) ;; .set 38 (x 3) ;; need (.and (isThere 36) (.and (isThere 37) (isThere 38))) ;; letMask ;; putMask ;;
  .store .nd up (.add (c (51 * 2 ^ 58)) (.shl 27 (x 31))) ;; .store .wt (.add newRow (c 0)) (x 36) ;;
    .store .wt (.add newRow (c 1)) (x 37) ;; .store .wt (.add newRow (c 2)) (x 38)

def moreProj : Stmt :=
  .set 37 (x 3) ;; need (.and (isThere 37) (.and (nameThere 1) (.lt (x 2) (c (2 ^ 32))))) ;;
  .set 43 (mk 37) ;; putMask ;;
  .store .nd up (.add (c (52 * 2 ^ 58)) (.shl 27 (x 31))) ;; .store .jw (.add newRow (c 0)) (x 1) ;;
    .store .jw (.add newRow (c 1)) (x 2) ;; .store .jw (.add newRow (c 2)) (x 37)

def moreVar : Stmt :=
  need (.lt (x 1) (c 65535)) ;;
  .ite (.lt (x 1) (c 30)) (.set 43 (.shlv (c 1) (x 1))) (.set 43 (wordE (c 0) (.add (x 1) (c 1)) (c 0))) ;; putMask ;;
  .store .nd up (.add (c (48 * 2 ^ 58)) (.shl 27 (x 1)))

def moreSort : Stmt :=
  need (.and (.and (.lt (x 1) (.load .gl (c 35))) (.lt (x 1) (c (2 ^ 31)))) (.not (.lt (c SORT) (.load .dp (x 1))))) ;; .set 43 (c (2 ^ 31)) ;; putMask ;;
  .store .nd up (.add (c (49 * 2 ^ 58)) (.shl 27 (x 1)))

def moreConst : Stmt :=
  need (.and (nameThere 1) (.lt (x 2) (c (2 ^ 27)))) ;; .set 44 (c 0) ;;
  .loop (.lt (x 44) (.load .dw (x 2)))
    (need (.and (.lt (.load .dw (.add (.add (x 2) (c 1)) (x 44))) (.load .gl (c 35)))
      (.not (.lt (.add (.load .xb (x 1)) (c 1)) (.load .dp (.load .dw (.add (.add (x 2) (c 1)) (x 44))))))) ;; .set 44 (.add (x 44) (c 1))) ;;
  .set 43 (c (2 ^ 31)) ;; putMask ;; .store .nd up (.add (c (50 * 2 ^ 58)) (.add (.shl 27 (x 1)) (x 2)))

def moreP : Stmt :=
  need (.and (.not (.lt top (c (2 ^ 30)))) (.lt top (c (2 ^ 31 - 1)))) ;; .set 31 (.sub top (c (2 ^ 30))) ;;
  .ite (.eq (x 0) (c 0)) (morePair 0) (.ite (.eq (x 0) (c 1)) (morePair 1) (.ite (.eq (x 0) (c 2)) (morePair 2)
    (.ite (.eq (x 0) (c 3)) moreLet (.ite (.eq (x 0) (c 4)) moreProj (.ite (.eq (x 0) (c 5)) moreVar
      (.ite (.eq (x 0) (c 6)) moreSort (.ite (.eq (x 0) (c 7)) moreConst .refuse))))))) ;;
  .set 0 up ;; .store .gl (c 37) (.add (x 0) (c 1))

def moreLevP : Stmt :=
  need (.not (.lt (.load .gl (c 35)) (.load .gl (c 157)))) ;; .set 31 (.load .gl (c 35)) ;; need (.lt (x 31) (c (2 ^ 31 - 1))) ;;
  .ite (.eq (x 0) (c 1)) (.set 45 (c 1)) (.ite (.eq (x 0) (c 0)) (.set 45 (.add (.load .dp (x 1)) (c 1)))
    (.ite (.lt (.load .dp (x 1)) (.load .dp (x 2))) (.set 45 (.load .dp (x 2))) (.set 45 (.load .dp (x 1))))) ;; need (.lt (x 45) (c 256)) ;;
  .ite (.eq (x 0) (c 1)) (need (nameThere 1) ;; .set 36 (.add (c (2 ^ 62)) (.shl 31 (x 1))))
    (need (.and (.lt (x 0) (c 4)) (.and (.lt (x 1) (x 31)) (.lt (x 2) (x 31)))) ;; .set 36 (.add (.shl 62 (x 0)) (.add (.shl 31 (x 1)) (x 2)))) ;;
  .store .rl (x 31) (x 36) ;; .store .dp (x 31) (x 45) ;; .store .gl (c 35) (.add (x 31) (c 1)) ;; .set 0 (x 31)

variable {Pr : Fn → Stmt} {k J : Nat} {m m' m0 : Mem} {l : Loc} {Q : Mem → Loc → Prop}

structure Window (m : Mem) : Prop where
  used : ∀ t < 2 ^ 31, (t < 2 ^ 30 → t < rd m .gl 36) → (2 ^ 30 ≤ t → t < rd m .gl 37) → rd m .nd t ≠ 0 → Wf m t
  own : ∀ j, 2 ^ 30 + j < rd m .gl 37 → rd m .nd (2 ^ 30 + j) / 2 ^ 58 = 51 ∨ rd m .nd (2 ^ 30 + j) / 2 ^ 58 = 52 →
    row (rd m .nd (2 ^ 30 + j)) = j

structure Behind (m m' : Mem) (J : Nat) : Prop where
  fresh : Fresh m m' J
  rest : ∀ c, c ∉ [Col.nd, .mk, .wt, .jw] → ∀ i, rd m' c i = rd m c i

theorem Behind.trans {m'' : Mem} (h : Behind m m' J) (h' : Behind m' m'' J) : Behind m m'' J :=
  ⟨h.fresh.trans h'.fresh, fun c hc i => (h'.rest c hc i).trans (h.rest c hc i)⟩

theorem Behind.store {c : Col} {i v : Nat} (hJ : J < 2 ^ 30)
    (h : (c = .nd ∨ c = .mk) ∧ i = 2 ^ 30 + J ∨ (c = .wt ∨ c = .jw) ∧ (3 * J ≤ i ∧ i < 3 * J + 3)) : Behind m (wr m c i v) J :=
  ⟨.store hJ (h.imp id .inl), fun d hd j => rd_wr_col (by rintro rfl; revert hd; rcases h with ⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> decide) ..⟩

theorem Window.held (W : Window m) (F : Behind m m' J) (hJ : rd m .gl 37 = 2 ^ 30 + J) {e : Nat} {t : Tree} (he : e < 2 ^ 30 + J) (h : Held m e t) :
    Held m' e t := by
  have F := F.fresh
  have K := kept_of F.kept
  refine h.move K fun i hi => ?_
  have e1 := F.node i (by omega)
  by_cases h30 : i < 2 ^ 30
  · exact K.cells_low h30 e1
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 ^ 30 + j := ⟨i - 2 ^ 30, by omega⟩
    have o := W.own j (by omega)
    refine ⟨e1, fun hk a ha => ?_, fun hk a ha => ?_⟩
    · simp only [letCell, e1.1, ite_eq_right h30, o (.inl hk)]; exact (F.part _ (by omega)).1
    · simp only [projCell, e1.1, ite_eq_right h30, o (.inr hk)]; exact (F.part _ (by omega)).2

theorem Window.isThere (W : Window m) {r : Nat} (h : (isThere r).holds m l) (hg : rd m .gl 37 < 2 ^ 31) :
    l r < rd m .gl 37 ∧ Held m (l r) (treeOf m (l r)) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Cnd.holds, x, c, top, Exp.eval] at h1 h2 h3
  exact ⟨h1, by omega, rfl, W.used _ (by omega) (fun h => h2.resolve_right fun g => g h) (fun _ => h1) h3⟩

def Put (m : Mem) (J : Nat) (m' : Mem) (l' : Loc) : Prop := l' 31 = J ∧ Behind m m' J ∧ Wf m' (2 ^ 30 + J) ∧
  (rd m' .nd (2 ^ 30 + J) / 2 ^ 58 = 51 ∨ rd m' .nd (2 ^ 30 + J) / 2 ^ 58 = 52 → row (rd m' .nd (2 ^ 30 + J)) = J)

theorem put_store (hJ : J < 2 ^ 30) (h31 : l 31 = J) {w : Exp} {W K : Nat} {m1 : Mem} (hw : w.eval m1 l = W) (hW : W < 2 ^ 64) (hm : m1 = wr m .mk (2 ^ 30 + J) K)
    (hK : K < 2 ^ 32) (h : ∀ m2, Behind m m2 J → rd m2 .nd (2 ^ 30 + J) = W → rd m2 .mk (2 ^ 30 + J) = K → Q m2 l) :
    Ends Pr k (.store .nd up w) Q m1 l := by
  refine wp_store ?_
  rw [up_eval h31 hJ, hw]; subst hm
  refine h _ ((Behind.store hJ (.inl ⟨.inr rfl, rfl⟩)).trans (.store hJ (.inl ⟨.inl rfl, rfl⟩))) ?_ ?_
  · rw [rd_wr_same]; exact Nat.mod_eq_of_lt hW
  · rw [rd_wr_col (by decide), rd_wr_same]; exact Nat.mod_eq_of_lt hK

theorem morePair_ok {kind : Nat} (hk : kind < 3) (W : Window m) (hJ : rd m .gl 37 = 2 ^ 30 + J) (lt : J < 2 ^ 30 - 1) (h31 : l 31 = J) :
    Ends Pr k (morePair kind) (Put m J) m l := by
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  have q0 := (set_ne (l := R.set l 37 ((x 1).eval m l)) (v := (x 2).eval m (R.set l 37 ((x 1).eval m l))) (show 31 ≠ 38 by decide)).trans ((set_ne (by decide)).trans h31)
  generalize R.set (R.set l 37 _) 38 _ = l0 at q0 ⊢
  refine wp_seq (wp_need fun ⟨h1, h2⟩ => ?_)
  obtain ⟨a1, H1⟩ := W.isThere h1 (by omega)
  obtain ⟨a2, H2⟩ := W.isThere h2 (by omega)
  refine wp_seq (pairMask_ok H1.note H2.note fun l1 note o => wp_seq (wp_store ?_))
  have q : l1 31 = J := (o 31 (by decide)).trans q0
  rw [← o 37 (by decide)] at H1 a1 note; rw [← o 38 (by decide)] at H2 a2 note
  rw [up_eval q (by omega)]
  have P := pair_word hk (show l1 37 < 2 ^ 31 by omega) (show l1 38 < 2 ^ 31 by omega)
  refine put_store (by omega) q rfl (Nat.mod_lt _ (by decide)) rfl note.lt fun m2 F e1 e2 => ?_
  have H1 := W.held F hJ (by omega) H1
  have H2 := W.held F hJ (by omega) H2
  have e1 : rd m2 .nd (2 ^ 30 + J) = _ := e1
  dsimp only at P
  refine ⟨q, F, (pair_reps (by rw [e2]; exact note) hk (by rw [e1]; exact P.1) (by rw [e1]; exact P.2.1) (by rw [e1]; exact P.2.2) (by omega) (by omega) H1.reps H2.reps).wf, fun h => ?_⟩
  exfalso
  have : rd m2 .nd (2 ^ 30 + J) / 2 ^ 62 = kind := by rw [e1]; exact P.1
  omega

theorem moreLet_ok (W : Window m) (hJ : rd m .gl 37 = 2 ^ 30 + J) (lt : J < 2 ^ 30 - 1) (h31 : l 31 = J) :
    Ends Pr k moreLet (Put m J) m l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))
  have q0 : R.set (R.set (R.set l 36 ((x 1).eval m l)) 37 ((x 2).eval m (R.set l 36 ((x 1).eval m l)))) 38
      ((x 3).eval m (R.set (R.set l 36 ((x 1).eval m l)) 37 ((x 2).eval m (R.set l 36 ((x 1).eval m l))))) 31 = J :=
    (set_ne (by decide)).trans ((set_ne (by decide)).trans ((set_ne (by decide)).trans h31))
  generalize R.set (R.set (R.set l 36 _) 37 _) 38 _ = l0 at q0 ⊢
  refine wp_seq (wp_need fun ⟨h1, h2, h3⟩ => ?_)
  obtain ⟨a1, H1⟩ := W.isThere h1 (by omega)
  obtain ⟨a2, H2⟩ := W.isThere h2 (by omega)
  obtain ⟨a3, H3⟩ := W.isThere h3 (by omega)
  refine wp_seq (letMask_ok H1.note H2.note H3.note fun l1 note o => wp_seq (wp_store ?_))
  have q : l1 31 = J := (o 31 (by decide)).trans q0
  rw [← o 36 (by decide)] at H1 a1 note; rw [← o 37 (by decide)] at H2 a2 note; rw [← o 38 (by decide)] at H3 a3 note
  rw [up_eval q (by omega)]
  have P := row_word (k := 51) (J := J) (by decide) (by omega)
  refine wp_seq (put_store (W := (51 * 2 ^ 58 + J * 2 ^ 27 % 2 ^ 64) % 2 ^ 64) (K := l1 43) (by omega) q (by simp only [Exp.eval, x, c, q]) (Nat.mod_lt _ (by decide)) rfl note.lt fun m1 F1 e1 e2 => ?_)
  refine wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))
  simp only [Exp.eval, newRow_eval (q ▸ (by omega : J < 2 ^ 30)), x, c, q, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (a := J * 3) (by omega), Nat.mod_eq_of_lt (a := J * 3 + 1) (by omega), Nat.mod_eq_of_lt (a := J * 3 + 2) (by omega)]
  have C := cells_written (m := m1) (col := .wt) (J := J) rfl (by omega) (show l1 36 < 2 ^ 32 by omega) (show l1 37 < 2 ^ 32 by omega) (show l1 38 < 2 ^ 32 by omega)
  have F := ((F1.trans (.store (v := l1 36) (by omega) (.inr ⟨.inl rfl, (by omega : 3 * J ≤ J * 3 ∧ J * 3 < 3 * J + 3)⟩))).trans
    (.store (v := l1 37) (by omega) (.inr ⟨.inl rfl, (by omega : 3 * J ≤ J * 3 + 1 ∧ J * 3 + 1 < 3 * J + 3)⟩))).trans
    (.store (v := l1 38) (by omega) (.inr ⟨.inl rfl, (by omega : 3 * J ≤ J * 3 + 2 ∧ J * 3 + 2 < 3 * J + 3)⟩))
  generalize hm : wr (wr (wr m1 .wt (J * 3) (l1 36)) .wt (J * 3 + 1) (l1 37)) .wt (J * 3 + 2) (l1 38) = m2 at C F ⊢
  have ew : rd m2 .nd (2 ^ 30 + J) = (51 * 2 ^ 58 + J * 2 ^ 27 % 2 ^ 64) % 2 ^ 64 := by
    rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide)]; exact e1
  have em : rd m2 .mk (2 ^ 30 + J) = l1 43 := by
    rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide)]; exact e2
  dsimp only at P
  have lc : ∀ j, letCell m2 (2 ^ 30 + J) j = rd m2 .wt (J * 3 + j) := fun j => by rw [letCell, ite_eq_right (by omega), ew, P.2]
  exact ⟨q, F, (reps_let (by rw [em]; exact note) (by rw [ew]; exact P.1) ((lc 0).trans C.1) ((lc 1).trans C.2.1) ((lc 2).trans C.2.2)
    (by omega) (by omega) (by omega) (W.held F hJ (by omega) H1).reps (W.held F hJ (by omega) H2).reps (W.held F hJ (by omega) H3).reps).wf,
    fun _ => by rw [ew]; exact P.2⟩

theorem moreProj_ok (W : Window m) (hJ : rd m .gl 37 = 2 ^ 30 + J) (lt : J < 2 ^ 30 - 1) (h31 : l 31 = J) :
    Ends Pr k moreProj (Put m J) m l := by
  refine wp_seq (wp_set (wp_seq (wp_need fun ⟨h1, h2, h3⟩ => ?_)))
  obtain ⟨a1, H1⟩ := W.isThere h1 (by omega)
  obtain ⟨h2, n31⟩ := h2
  simp only [Cnd.holds, x, c, Exp.eval, set_ne (show 1 ≠ 37 by decide), set_ne (show 2 ≠ 37 by decide)] at h2 n31 h3
  have h2 : l 1 ≤ lastName m := Nat.le_of_not_lt h2
  refine wp_seq (wp_set (wp_seq (wp_store ?_)))
  generalize hl : R.set _ 43 _ = l1
  have o : ∀ y, y ≠ 37 → y ≠ 43 → l1 y = l y := fun y h h' => by rw [← hl, set_ne h', set_ne h]
  have q := (o 31 (by decide) (by decide)).trans h31
  have q37 : l1 37 = R.set l 37 ((x 3).eval m l) 37 := by rw [← hl, set_ne (by decide)]
  rw [← q37] at H1 a1
  have q43 : l1 43 = rd m .mk (l1 37) := by rw [q37, ← hl, set_same]; rfl
  have ny : l1 43 < 2 ^ 32 := q43 ▸ rd_lt m .mk _
  have note := H1.note; rw [← q43] at note
  rw [up_eval q (by omega)]
  have P := row_word (k := 52) (J := J) (by decide) (by omega)
  refine wp_seq (put_store (W := (52 * 2 ^ 58 + J * 2 ^ 27 % 2 ^ 64) % 2 ^ 64) (K := l1 43) (by omega) q (by simp only [Exp.eval, x, c, q]) (Nat.mod_lt _ (by decide)) rfl ny fun m1 F1 e1 e2 => ?_)
  refine wp_seq (wp_store (wp_seq (wp_store (wp_store ?_))))
  simp only [Exp.eval, newRow_eval (q ▸ (by omega : J < 2 ^ 30)), x, c, q, Nat.add_zero, o 1 (by decide) (by decide), o 2 (by decide) (by decide)]
  rw [Nat.mod_eq_of_lt (a := J * 3) (by omega), Nat.mod_eq_of_lt (a := J * 3 + 1) (by omega), Nat.mod_eq_of_lt (a := J * 3 + 2) (by omega)]
  have C := cells_written (m := m1) (col := .jw) (J := J) rfl (by omega) (show l 1 < 2 ^ 32 by omega) h3 (show l1 37 < 2 ^ 32 by omega)
  have F := ((F1.trans (.store (v := l 1) (by omega) (.inr ⟨.inr rfl, (by omega : 3 * J ≤ J * 3 ∧ J * 3 < 3 * J + 3)⟩))).trans
    (.store (v := l 2) (by omega) (.inr ⟨.inr rfl, (by omega : 3 * J ≤ J * 3 + 1 ∧ J * 3 + 1 < 3 * J + 3)⟩))).trans
    (.store (v := l1 37) (by omega) (.inr ⟨.inr rfl, (by omega : 3 * J ≤ J * 3 + 2 ∧ J * 3 + 2 < 3 * J + 3)⟩))
  generalize hm : wr (wr (wr m1 .jw (J * 3) (l 1)) .jw (J * 3 + 1) (l 2)) .jw (J * 3 + 2) (l1 37) = m2 at C F ⊢
  have ew : rd m2 .nd (2 ^ 30 + J) = (52 * 2 ^ 58 + J * 2 ^ 27 % 2 ^ 64) % 2 ^ 64 := by
    rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide)]; exact e1
  have em : rd m2 .mk (2 ^ 30 + J) = l1 43 := by
    rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_col (by decide)]; exact e2
  dsimp only at P
  have lc : ∀ j, projCell m2 (2 ^ 30 + J) j = rd m2 .jw (J * 3 + j) := fun j => by rw [projCell, ite_eq_right (by omega), ew, P.2]
  have ln : lastName m2 = lastName m := F.rest .gl (by decide) _
  exact ⟨q, F, (reps_proj (i := l 2) (by rw [em]; exact .proj note) (by rw [ew]; exact P.1) ((lc 0).trans C.1) ((lc 1).trans C.2.1) ((lc 2).trans C.2.2)
    (ln ▸ h2) (by omega) (W.held F hJ (by omega) H1).reps).wf, fun _ => by rw [ew]; exact P.2⟩

theorem leaf_put {w : Exp} {N K : Nat} (hJ : J < 2 ^ 30) (h31 : l 31 = J) (h43 : l 43 = K) (hw : w.eval m l = N) (hN : N < 2 ^ 64) (he : ∀ m1, (∀ c i, c ≠ .mk → rd m1 c i = rd m c i) → w.eval m1 l = w.eval m l)
    (h1 : N / 2 ^ 58 = 48 ∨ N / 2 ^ 58 = 49 ∨ N / 2 ^ 58 = 50) (hL : LeafOk m N) (note : Noted K (leafOf m N)) :
    Ends Pr k (putMask ;; .store .nd up w) (Put m J) m l := by
  refine wp_seq (wp_store ?_)
  rw [up_eval h31 hJ, show (x 43).eval m l = K from h43]
  refine put_store hJ h31 ((he _ fun c i h => rd_wr_col h ..).trans hw) hN rfl note.lt fun m2 F e1 e2 => ?_
  have K' := kept_of F.fresh.kept
  have T : treeOf m2 (2 ^ 30 + J) = leafOf m N := by
    rw [tree_leaf (by rw [e1]; omega) (by rw [e1]; omega) (by rw [e1]; omega), e1, K'.leaf hL]
  refine ⟨h31, F, .leaf (by rw [T, e2]; exact note) (by rw [e1]; omega) (by rw [e1]; omega) (by rw [e1]; omega) ?_, fun h => by rw [e1] at h; omega⟩
  rw [e1]
  exact K'.leafOk hL

theorem moreVar_ok (hJ : J < 2 ^ 30) (h31 : l 31 = J) : Ends Pr k moreVar (Put m J) m l := by
  refine wp_seq (wp_need fun g => wp_seq ?_)
  have g : l 1 < 65535 := g
  have W := row_word (k := 48) (J := l 1) (by decide) (by omega)
  dsimp only at W
  have go : ∀ K, (l 1 < 30 ∧ K = 2 ^ l 1 ∨ (30 ≤ l 1 ∧ l 1 < 65535) ∧ K = wideMask 0 (l 1 + 1) 0) →
      Ends Pr k (putMask ;; .store .nd up (.add (c (48 * 2 ^ 58)) (.shl 27 (x 1)))) (Put m J) m (R.set l 43 K) := fun K hK => by
    refine leaf_put hJ ((set_ne (by decide)).trans h31) set_same (by simp only [Exp.eval, x, c, set_ne (show 1 ≠ 43 by decide)]) (Nat.mod_lt _ (by decide)) (fun _ _ => rfl) (.inl W.1)
      ⟨by omega, by omega, by omega, by omega⟩ ?_
    rw [leafOf, ite_eq_left W.1, W.2]; exact .var hK
  refine wp_ite (fun hc => wp_set (go _ (.inl ⟨hc, ?_⟩))) fun hc => wp_set (go _ (.inr ⟨⟨Nat.le_of_not_lt hc, g⟩, ?_⟩))
  · have hc : l 1 < 30 := hc
    simp only [x, c, Exp.eval]
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hc
    rw [Nat.mod_eq_of_lt (a := l 1) (by omega), Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  · have e : (Exp.add (x 1) (c 1)).eval m l = l 1 + 1 := by simp only [x, c, Exp.eval]; omega
    rw [wordE_eval (by simp only [c, Exp.eval]; decide) (by rw [e]; omega) (by simp only [c, Exp.eval]; decide), e]; rfl

theorem moreSort_ok (D : Deep m) (hJ : J < 2 ^ 30) (h31 : l 31 = J) : Ends Pr k moreSort (Put m J) m l := by
  refine wp_seq (wp_need fun ⟨⟨g, g31⟩, g0⟩ => wp_seq (wp_set ?_))
  have g0 : ¬ SORT < rd m .dp (l 1) := g0
  have g : l 1 < levelCount m := g
  have g31 : l 1 < 2 ^ 31 := g31
  have P := row_word (k := 49) (J := l 1) (by decide) g31
  dsimp only at P
  refine leaf_put hJ ((set_ne (by decide)).trans h31) set_same (by simp only [Exp.eval, x, c, set_ne (show 1 ≠ 43 by decide)]) (Nat.mod_lt _ (by decide)) (fun _ _ => rfl) (.inr (.inl P.1))
    ⟨by omega, fun _ => by rw [P.2]; exact ⟨g, Nat.le_trans (D _ g) (Nat.le_of_not_lt g0)⟩, by omega, by omega⟩ ?_
  rw [leafOf, ite_eq_right (by omega), ite_eq_left P.1]; exact .closed (fun _ => id) (.inr rfl)

theorem moreConst_ok (D : Deep m) (hJ : J < 2 ^ 30) (h31 : l 31 = J) : Ends Pr k moreConst (Put m J) m l := by
  refine wp_seq (wp_need fun ⟨⟨h1, n31⟩, h2⟩ => wp_seq (wp_set (wp_seq ?_)))
  have h1 : l 1 ≤ lastName m := Nat.le_of_not_lt h1
  have n31 : l 1 < 2 ^ 31 := n31
  have h2 : l 2 < 2 ^ 27 := h2
  have dl : rd m .dw (l 2) < 2 ^ 32 := rd_lt m .dw _
  refine wp_loop (fun m' l' => m' = m ∧ (∀ y, y ≠ 44 → l' y = l y) ∧ l' 44 ≤ rd m .dw (l 2) ∧ ∀ q < l' 44, rd m .dw (l 2 + 1 + q) < levelCount m ∧ rd m .dp (rd m .dw (l 2 + 1 + q)) ≤ rd m .xb (l 1) + 1)
    ⟨rfl, fun y hy => set_ne hy, by rw [set_same]; exact Nat.zero_le _, fun q hq => by rw [set_same] at hq; exact absurd hq (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro k _ m' l' ⟨rfl, o, b1, b2⟩ hc
    have hc : l' 44 < rd m' .dw (l 2) := by rw [← o 2 (by decide)]; exact hc
    refine wp_seq (wp_need fun h => wp_set ?_)
    simp only [Cnd.holds, x, c, Exp.eval, o 2 (by decide), o 1 (by decide)] at h
    have xs := rd_lt m' .xb (l 1)
    simp only [Col.size] at xs
    rw [Nat.mod_eq_of_lt (a := l 2 + 1) (by omega), Nat.mod_eq_of_lt (a := l 2 + 1 + l' 44) (by omega), Nat.mod_eq_of_lt (a := rd m' .xb (l 1) + 1) (by omega)] at h
    have ev : (Exp.add (x 44) (c 1)).eval m' l' = l' 44 + 1 := by simp only [Exp.eval, x, c]; omega
    rw [ev]
    refine ⟨rfl, fun y hy => (set_ne hy).trans (o y hy), by rw [set_same]; exact hc, fun q hq => ?_⟩
    rw [set_same] at hq
    by_cases e : q = l' 44
    · subst e; exact ⟨h.1, Nat.le_of_not_lt h.2⟩
    · exact b2 q (by omega)
  · rintro m' l' ⟨rfl, o, b1, b2⟩ hc
    have hc : l' 44 = rd m' .dw (l 2) := by
      have : ¬ l' 44 < rd m' .dw (l' 2) := hc
      rw [o 2 (by decide)] at this; omega
    refine wp_seq (wp_set ?_)
    have P := const_word (n := l 1) (b := l 2) (by omega) h2
    dsimp only at P
    refine leaf_put hJ (((set_ne (by decide)).trans (o 31 (by decide))).trans h31) set_same
      (by simp only [Exp.eval, x, c, set_ne (show 1 ≠ 43 by decide), set_ne (show 2 ≠ 43 by decide), o 1 (by decide), o 2 (by decide)])
      (Nat.mod_lt _ (by decide)) (fun _ _ => rfl) (.inr (.inr P.1)) ⟨by omega, by omega, fun _ => ⟨by rw [P.2.1]; exact h1, ?_⟩, by omega⟩ ?_
    · rw [P.2.2, items]; intro i hi
      obtain ⟨q, h3, rfl⟩ := List.mem_map.mp hi
      have h5 := b2 q (by have := List.mem_range.mp h3; omega)
      exact ⟨h5.1, by rw [P.2.1]; exact Nat.le_trans (D _ h5.1) h5.2⟩
    · rw [leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left P.1]; exact .closed (fun _ => id) (.inr rfl)

structure More (m m' : Mem) : Prop where
  cols : ∀ c, c ∉ [Col.nd, .mk, .wt, .jw] → c ≠ .gl → ∀ i, rd m' c i = rd m c i
  gl : ∀ i < 2 ^ 32, i ≠ 37 → rd m' .gl i = rd m .gl i
  low : ∀ c, c = .nd ∨ c = .mk → ∀ i < 2 ^ 30, rd m' c i = rd m c i
  next : 2 ^ 30 ≤ rd m .gl 37 ∧ rd m .gl 37 < 2 ^ 31 - 1 ∧ rd m' .gl 37 = rd m .gl 37 + 1
  old : ∀ e t, e < rd m .gl 37 → Held m e t → Held m' e t
  window : Window m'

theorem more_ok (W : Window m) (D : Deep m) : Ends Pr k moreP (fun m' l' => More m m' ∧ l' 0 = rd m .gl 37) m l := by
  refine wp_seq (wp_need fun ⟨h1, h2⟩ => wp_seq (wp_set ?_))
  have h1 : 2 ^ 30 ≤ rd m .gl 37 := Nat.le_of_not_lt h1
  have h2 : rd m .gl 37 < 2 ^ 31 - 1 := h2
  obtain ⟨J, hJ⟩ : ∃ J, rd m .gl 37 = 2 ^ 30 + J := ⟨rd m .gl 37 - 2 ^ 30, by omega⟩
  have h31 : R.set l 31 ((Exp.sub top (c (2 ^ 30))).eval m l) 31 = J := by
    rw [set_same]; simp only [top, c, Exp.eval, hJ]; omega
  have j1 : J < 2 ^ 30 - 1 := by omega
  have j2 : J < 2 ^ 30 := by omega
  refine wp_seq (wp_mono (Q' := Put m J) ?_ ?_)
  · refine wp_ite (fun _ => morePair_ok (by decide) W hJ j1 h31) fun _ => wp_ite (fun _ => morePair_ok (by decide) W hJ j1 h31) fun _ =>
      wp_ite (fun _ => morePair_ok (by decide) W hJ j1 h31) fun _ => wp_ite (fun _ => moreLet_ok W hJ j1 h31) fun _ =>
      wp_ite (fun _ => moreProj_ok W hJ j1 h31) fun _ => wp_ite (fun _ => moreVar_ok j2 h31) fun _ =>
      wp_ite (fun _ => moreSort_ok D j2 h31) fun _ => wp_ite (fun _ => moreConst_ok D j2 h31) fun _ => wp_refuse trivial
  · rintro m1 l1 ⟨q, F, wf, own⟩
    refine wp_seq (wp_set (wp_store ?_))
    rw [up_eval q j2]
    simp only [Exp.eval, x, c, set_same]
    rw [Nat.mod_eq_of_lt (a := 2 ^ 30 + J + 1) (by omega)]
    have g37 : rd (wr m1 .gl 37 (2 ^ 30 + J + 1)) .gl 37 = 2 ^ 30 + J + 1 := by
      rw [rd_wr_same]; exact Nat.mod_eq_of_lt (by simp only [Col.size]; omega)
    have o : ∀ c, c ≠ .gl → ∀ i, rd (wr m1 .gl 37 (2 ^ 30 + J + 1)) c i = rd m1 c i := fun c hc i => rd_wr_col hc ..
    have g : ∀ i < 2 ^ 32, i ≠ 37 → rd (wr m1 .gl 37 (2 ^ 30 + J + 1)) .gl i = rd m1 .gl i := fun i hi h => by
      rw [rd_wr, ite_eq_right]; rintro ⟨_, e⟩; simp at e; omega
    generalize wr m1 .gl 37 (2 ^ 30 + J + 1) = m2 at g37 o g
    have K : Fixes m1 m2 := Fixes.of (fun c hc => o c (by rintro rfl; revert hc; decide)) fun i hi => g i ((by decide : ∀ i ∈ fileCounters, i < 2 ^ 32) i hi) ((by decide : ∀ i ∈ fileCounters, i ≠ 37) i hi)
    have C : ∀ i, SameCells m1 m2 i := fun i => ⟨⟨o _ (by decide) _, o _ (by decide) _⟩,
      fun _ j _ => by simp only [letCell, o .nd (by decide)]; split <;> exact o _ (by decide) _,
      fun _ j _ => by simp only [projCell, o .nd (by decide)]; split <;> exact o _ (by decide) _⟩
    have old : ∀ e t, e < rd m .gl 37 → Held m e t → Held m2 e t := fun e t he h =>
      (W.held F hJ (hJ ▸ he) h).move K fun i _ => C i
    refine ⟨⟨fun c hc h i => (o c h i).trans (F.rest c hc i), fun i hi h => (g i hi h).trans (F.rest .gl (by decide) i), fun c hc i hi => ?_,
      ⟨h1, h2, by rw [g37, hJ]⟩, old, ⟨fun t t31 t1 t2 h => ?_, fun j hj h => ?_⟩⟩, hJ.symm⟩
    · have f := F.fresh.node i (by omega)
      rcases hc with rfl | rfl
      · exact (o _ (by decide) i).trans f.1
      · exact (o _ (by decide) i).trans f.2
    · rw [g 36 (by decide) (by decide), F.rest .gl (by decide)] at t1
      rw [g37] at t2; rw [o .nd (by decide)] at h
      by_cases e : t = 2 ^ 30 + J
      · subst e; exact K.wf wf fun i _ => C i
      · have lt : t < 2 ^ 30 + J := by
          by_cases h : t < 2 ^ 30
          · omega
          · have := t2 (by omega); omega
        rw [(F.fresh.node t lt).1] at h
        exact (old t _ (hJ ▸ lt) ⟨t31, rfl, W.used t t31 t1 (fun h => hJ ▸ lt) h⟩).reps.wf
    · rw [g37] at hj; rw [o .nd (by decide)] at h ⊢
      by_cases e : j = J
      · subst e; exact own h
      · rw [(F.fresh.node (2 ^ 30 + j) (by omega)).1] at h ⊢
        exact W.own j (by omega) h

theorem Window.move (W : Window m) (K : Fixes m m') (h : ∀ c ∈ [Col.nd, .mk, .lt, .wt, .jt, .jw], ∀ i, rd m' c i = rd m c i)
    (g : rd m' .gl 36 = rd m .gl 36 ∧ rd m' .gl 37 = rd m .gl 37) : Window m' ∧ ∀ t, Wf m t → Wf m' t ∧ treeOf m' t = treeOf m t := by
  have C : ∀ i, SameCells m m' i := fun i => ⟨⟨h _ (by decide) _, h _ (by decide) _⟩,
    fun _ j _ => by simp only [letCell, h .nd (by decide)]; split <;> exact h _ (by decide) _,
    fun _ j _ => by simp only [projCell, h .nd (by decide)]; split <;> exact h _ (by decide) _⟩
  refine ⟨⟨fun t h1 h2 h3 h4 => ?_, fun j => ?_⟩, fun t w => ⟨K.wf w fun i _ => C i, K.tree w fun i _ => C i⟩⟩
  · rw [g.1] at h2; rw [g.2] at h3; rw [h .nd (by decide)] at h4
    exact K.wf (W.used t h1 h2 h3 h4) fun i _ => C i
  · rw [g.2, h .nd (by decide)]; exact W.own j

structure MoreLev (m m' : Mem) : Prop where
  cols : ∀ c, c ≠ .rl → c ≠ .dp → c ≠ .gl → ∀ i, rd m' c i = rd m c i
  gl : ∀ i < 2 ^ 32, i ≠ 35 → rd m' .gl i = rd m .gl i
  low : ∀ i < levelCount m, rd m' .rl i = rd m .rl i
  dp : ∀ i < levelCount m, rd m' .dp i = rd m .dp i
  next : levelCount m < 2 ^ 31 - 1 ∧ levelCount m' = levelCount m + 1
  new : LevelWf m' (levelCount m)
  deep : Deep m'
  window : Window m'
  terms : ∀ t, Wf m t → Wf m' t ∧ treeOf m' t = treeOf m t

theorem moreLev_ok (W : Window m) (D : Deep m) : Ends Pr k moreLevP (fun m' l' => MoreLev m m' ∧ l' 0 = levelCount m) m l := by
  refine wp_seq (wp_need fun _ => wp_seq (wp_set (wp_seq (wp_need fun h => ?_))))
  have h : levelCount m < 2 ^ 31 - 1 := h
  have small : ∀ i, rd m .dp i < 2 ^ 8 := fun i => rd_lt m .dp i
  suffices key : ∀ l2 d, l2 45 = d → d < 256 → (∀ y, y ≠ 45 → l2 y = R.set l 31 (levelCount m) y) → (l 0 = 1 → 1 ≤ d) → (l 0 = 0 → rd m .dp (l 1) < d) →
      (l 0 ≠ 1 → l 0 ≠ 0 → rd m .dp (l 1) ≤ d ∧ rd m .dp (l 2) ≤ d) →
      Ends Pr k (.ite (.eq (x 0) (c 1)) (need (nameThere 1) ;; .set 36 (.add (c (2 ^ 62)) (.shl 31 (x 1))))
        (need (.and (.lt (x 0) (c 4)) (.and (.lt (x 1) (x 31)) (.lt (x 2) (x 31)))) ;; .set 36 (.add (.shl 62 (x 0)) (.add (.shl 31 (x 1)) (x 2)))) ;;
        .store .rl (x 31) (x 36) ;; .store .dp (x 31) (x 45) ;; .store .gl (c 35) (.add (x 31) (c 1)) ;; .set 0 (x 31)) (fun m' l' => MoreLev m m' ∧ l' 0 = levelCount m) m l2 by
    have ev : ∀ d, R.set (R.set l 31 (levelCount m)) 45 d 45 = d := fun _ => set_same
    have sd : ∀ i, (rd m .dp i + 1) % 2 ^ 64 = rd m .dp i + 1 := fun i => Nat.mod_eq_of_lt (by have := small i; omega)
    have go : ∀ d, (l 0 = 1 → 1 ≤ d) → (l 0 = 0 → rd m .dp (l 1) < d) → (l 0 ≠ 1 → l 0 ≠ 0 → rd m .dp (l 1) ≤ d ∧ rd m .dp (l 2) ≤ d) → d < 256 →
        Ends Pr k _ _ m (R.set (R.set l 31 (levelCount m)) 45 d) := fun d a b e g => key _ d (ev d) g (fun y hy => set_ne hy) a b e
    refine wp_seq (wp_mono (Q' := fun m' l' => m' = m ∧ ∃ d, l' = R.set (R.set l 31 (levelCount m)) 45 d ∧ (l 0 = 1 → 1 ≤ d) ∧ (l 0 = 0 → rd m .dp (l 1) < d) ∧
      (l 0 ≠ 1 → l 0 ≠ 0 → rd m .dp (l 1) ≤ d ∧ rd m .dp (l 2) ≤ d)) ?_ ?_)
    · refine wp_ite (fun q => wp_set ⟨rfl, _, rfl, fun _ => Nat.le_refl 1, fun e => ?_, fun e => absurd q e⟩) fun q =>
        wp_ite (fun q' => wp_set ⟨rfl, _, rfl, fun e => absurd e q, fun _ => ?_, fun _ e => absurd q' e⟩) fun q' =>
          wp_ite (fun t => wp_set ⟨rfl, _, rfl, fun e => absurd e q, fun e => absurd e q', fun _ _ => ⟨Nat.le_of_lt t, Nat.le_refl _⟩⟩)
            fun t => wp_set ⟨rfl, _, rfl, fun e => absurd e q, fun e => absurd e q', fun _ _ => ⟨Nat.le_refl _, Nat.le_of_not_lt t⟩⟩
      · have q : l 0 = 1 := q
        omega
      · show rd m .dp (l 1) < (rd m .dp (l 1) + 1) % 2 ^ 64
        rw [sd]; exact Nat.lt_succ_self _
    · rintro m' l' ⟨rfl, d, rfl, a, b, e⟩
      exact wp_seq (wp_need fun g => go d a b e (by have : R.set (R.set l 31 (levelCount m')) 45 d 45 < 256 := g; rwa [ev] at this))
  intro l2 d h45 hd o2 d1 d0 dm
  have fin : ∀ l1 w, l1 31 = levelCount m → l1 36 = w → l1 45 = d → w < 2 ^ 64 →
      (w / 2 ^ 62 = 1 → 1 ≤ d) → (w / 2 ^ 62 = 0 → rd m .dp (left w) < d) → (2 ≤ w / 2 ^ 62 → rd m .dp (left w) ≤ d ∧ rd m .dp (right w) ≤ d) →
      (if w / 2 ^ 62 = 1 then left w ≤ lastName m else left w < levelCount m ∧ (w / 2 ^ 62 ≠ 0 → right w < levelCount m)) →
      Ends Pr k (.store .rl (x 31) (x 36) ;; .store .dp (x 31) (x 45) ;; .store .gl (c 35) (.add (x 31) (c 1)) ;; .set 0 (x 31)) (fun m' l' => MoreLev m m' ∧ l' 0 = levelCount m) m l1 := by
    intro l1 w h1 h2 h3 hw k1 k0 k2 hL
    refine wp_seq (wp_store (wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))))
    simp only [Exp.eval, x, c, h1, h2, h3, set_same]
    rw [Nat.mod_eq_of_lt (a := levelCount m + 1) (by omega)]
    generalize hm : wr (wr (wr m .rl (levelCount m) w) .dp (levelCount m) d) .gl 35 (levelCount m + 1) = m'
    have o : ∀ c, c ≠ .rl → c ≠ .dp → c ≠ .gl → ∀ i, rd m' c i = rd m c i := fun c a e b i => by rw [← hm, rd_wr_col b, rd_wr_col e, rd_wr_col a]
    have g : ∀ i < 2 ^ 32, i ≠ 35 → rd m' .gl i = rd m .gl i := fun i hi h => by
      rw [← hm, rd_wr, ite_eq_right, rd_wr_col (by decide), rd_wr_col (by decide)]; rintro ⟨_, e⟩; simp at e; omega
    have g35 : levelCount m' = levelCount m + 1 := by
      rw [← hm, levelCount, rd_wr_same]; exact Nat.mod_eq_of_lt (by simp only [Col.size]; omega)
    have r : ∀ i < levelCount m, rd m' .rl i = rd m .rl i := fun i hi => by
      rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr, ite_eq_right]; rintro ⟨_, e⟩; omega
    have rd' : ∀ i < levelCount m, rd m' .dp i = rd m .dp i := fun i hi => by
      rw [← hm, rd_wr_col (by decide), rd_wr, ite_eq_right, rd_wr_col (by decide)]; rintro ⟨_, e⟩; omega
    have dn : rd m' .dp (levelCount m) = d := by
      rw [← hm, rd_wr_col (by decide), rd_wr_same]; exact Nat.mod_eq_of_lt hd
    have rn : rd m' .rl (levelCount m) = w := by
      rw [← hm, rd_wr_col (by decide), rd_wr_col (by decide), rd_wr_same]; exact Nat.mod_eq_of_lt hw
    have K : Fixes m m' := ⟨fun c hc => o c (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide), g 144 (by decide) (by decide), r, rd', by omega⟩
    obtain ⟨q1, q2⟩ := W.move K (fun c hc => o c (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide)) ⟨g 36 (by decide) (by decide), g 37 (by decide) (by decide)⟩
    refine ⟨⟨o, g, r, rd', ⟨h, g35⟩, ?_, fun i hi => ?_, q1, q2⟩, trivial⟩
    · unfold LevelWf; dsimp only
      rw [rn, show lastName m' = lastName m from K.last]; exact hL
    · by_cases e : i < levelCount m
      · rw [K.level e, rd' i e]; exact D i e
      · obtain rfl : i = levelCount m := by omega
        have lv : ∀ {j e}, j < levelCount m → rd m .dp j ≤ e → j < levelCount m ∧ (levelOf m' j).depth ≤ e := fun a b => ⟨a, by rw [K.level a]; exact Nat.le_trans (D _ a) b⟩
        refine depth_le (fun q => ?_) (fun q => ?_) fun q => ?_ <;> rw [rn] at q <;> rw [dn]
        · exact k1 q
        · rw [ite_eq_right (by omega)] at hL
          rw [rn]; exact ⟨hL.1, by rw [K.level hL.1]; exact Nat.lt_of_le_of_lt (D _ hL.1) (k0 q)⟩
        · rw [ite_eq_right (by omega)] at hL
          rw [rn]; exact ⟨lv hL.1 (k2 q).1, lv (hL.2 (by omega)) (k2 q).2⟩
  have o0 : l2 0 = l 0 := (o2 0 (by decide)).trans (set_ne (by decide))
  have o1 : l2 1 = l 1 := (o2 1 (by decide)).trans (set_ne (by decide))
  have o3 : l2 2 = l 2 := (o2 2 (by decide)).trans (set_ne (by decide))
  have o31 : l2 31 = levelCount m := (o2 31 (by decide)).trans set_same
  refine wp_seq (wp_ite (fun hk => wp_seq (wp_need fun ⟨n1, n2⟩ => wp_set ?_)) fun hk => wp_seq (wp_need fun ⟨k4, a, b⟩ => wp_set ?_))
  · have hk : l 0 = 1 := o0.symm.trans hk
    have n1 : ¬ lastName m < l2 1 := n1
    have n2 : l2 1 < 2 ^ 31 := n2
    rw [o1] at n1 n2
    have e : (Exp.add (c (2 ^ 62)) (.shl 31 (x 1))).eval m l2 = 2 ^ 62 + l 1 * 2 ^ 31 := by simp only [Exp.eval, x, c, o1]; omega
    refine fin _ _ ((set_ne (by decide)).trans o31) set_same ((set_ne (by decide)).trans h45) (e ▸ by omega) ?_ ?_ ?_ ?_ <;> rw [e]
    · exact fun _ => d1 hk
    · omega
    · omega
    · rw [ite_eq_left (by omega)]; simp only [left]; omega
  · have hk : l 0 ≠ 1 := fun e => hk (o0.trans e)
    have k4 : l2 0 < 4 := k4
    have a : l2 1 < l2 31 := a
    have b : l2 2 < l2 31 := b
    rw [o0] at k4; rw [o1, o31] at a; rw [o3, o31] at b
    have e : (Exp.add (.shl 62 (x 0)) (.add (.shl 31 (x 1)) (x 2))).eval m l2 = l 0 * 2 ^ 62 + (l 1 * 2 ^ 31 + l 2) := by simp only [Exp.eval, x, c, o0, o1, o3]; omega
    have wl : left (l 0 * 2 ^ 62 + (l 1 * 2 ^ 31 + l 2)) = l 1 := by simp only [left]; omega
    have wr' : right (l 0 * 2 ^ 62 + (l 1 * 2 ^ 31 + l 2)) = l 2 := by simp only [right]; omega
    refine fin _ _ ((set_ne (by decide)).trans o31) set_same ((set_ne (by decide)).trans h45) (e ▸ by omega) ?_ ?_ ?_ ?_ <;> rw [e]
    · omega
    · rw [wl]; exact fun _ => d0 (by omega)
    · rw [wl, wr']; exact fun _ => dm hk (by omega)
    · rw [ite_eq_right (by omega), wl, wr']; exact ⟨a, fun _ => b⟩

end Soulgem.Reader
