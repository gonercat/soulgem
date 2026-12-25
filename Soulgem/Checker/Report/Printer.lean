module

public import Soulgem.Checker.Report.Listing
public import Soulgem.Checker.Report.LayoutProg

@[expose] public section

namespace Soulgem.Layout

open R (rd Exp Cnd Stmt Mem Loc wp_seq wp_set wp_skip wp_ite wp_loop need)

variable {m : Mem} {l : Loc} {Q : Mem → Loc → Prop} {P : R.Fn → Stmt} {k : Nat}

abbrev wp (P : R.Fn → Stmt) (k : Nat) (s : Stmt) (Q : Mem → Loc → Prop) (m : Mem) (l : Loc) : Prop :=
  R.wp P (fun _ => True) k s Q m l

theorem wp_need {c : Cnd} (h : c.holds m l → Q m l) : wp P k (need c) Q m l :=
  wp_ite (fun h' => wp_skip (h h')) fun _ => R.wp_refuse trivial

def put (m : Mem) (a i v : Nat) : Mem :=
  R.wr m (place a).1 ((i * 2 ^ (place a).2.1 % 2 ^ 64 + (place a).2.2) % 2 ^ 64) v

theorem wp_poke {a : Nat} {i e : Exp} (h : Q (put m a (i.eval m l) (e.eval m l)) l) : wp P k (poke a i e) Q m l :=
  R.wp_store h

theorem place_ne {a b : Nat} (hb : b = 58 ∨ b = 59) (h : a ≠ b) : (place a).1 ≠ (place b).1 := by
  rcases hb with rfl | rfl <;> unfold place <;> split <;> simp_all

theorem view_put {a b : Nat} (hb : b = 58 ∨ b = 59) (h : a ≠ b) (i v : Nat) : view (put m b i v) a = view m a :=
  funext fun _ => R.rd_wr_col (place_ne hb h) ..

theorem view_put_same {b i v x : Nat} (hb : b = 58 ∨ b = 59) (hi : i < 2 ^ 32) (hx : x < 2 ^ 32) :
    view (put m b i v) b x = if x = i then v % (place b).1.size else view m b x := by
  have e : ∀ y < 2 ^ 32, (y * 2 ^ (place b).2.1 % 2 ^ 64 + (place b).2.2) % 2 ^ 64 = y := fun y hy => by
    rcases hb with rfl | rfl <;> simp only [place] <;> omega
  unfold view put
  rw [e i hi, e x hx]
  split
  · next h => rw [h, R.rd_wr_same]
  · next h => exact R.rd_wr_ne _ _ _ (by omega)

theorem items_put {b : Nat} (hb : b = 58 ∨ b = 59) (i v : Nat) : itemsOf (put m b i v) = itemsOf m :=
  funext fun p => view_put hb (by omega) i v

theorem checkAll_wp (h : ∀ l, (∀ j < view m 89 0, Good m j) → view m 89 0 < 2 ^ 32 → view m 89 1 < view m 89 0 →
    view m 70 (view m 89 1) = 11 → Q m l) : wp P k checkAll Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => m' = m ∧ l' 0 ≤ view m 89 0 ∧ ∀ j < l' 0, Good m j)
    ⟨rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ ?_ ?_)))
  · rintro _ - _ l' ⟨rfl, h1, h2⟩ hc
    rename_i m
    have hc : l' 0 < view m 89 0 := hc
    refine wp_seq (ruleShort.wp trivial fun hg l2 h0 => wp_set ?_)
    have hg : Good m (l' 0) := hg
    have h0 := h0 0 (by decide)
    have hb : view m 89 0 < 2 ^ 64 := R.rd_lt m .rp _
    have e : R.set l2 0 ((Exp.add j (n 1)).eval m l2) 0 = l' 0 + 1 :=
      show (l2 0 + 1) % 2 ^ 64 = l' 0 + 1 by omega
    refine ⟨rfl, by rw [e]; exact hc, fun j hj => ?_⟩
    rw [e] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h2 j hj
    · exact hg
  · rintro _ l' ⟨rfl, h1, h2⟩ hc
    rename_i m
    have hc : ¬ l' 0 < view m 89 0 := hc
    exact wp_need fun ⟨h3, h4, h5⟩ => h l' (fun j hj => h2 j (by omega)) h3 h4 h5

theorem countAll_wp (h : ∀ l, view m 73 (view m (60 + 0) (view m 89 1)) = tally m (view m 88 8) → Q m l) : wp P k countAll Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => m' = m ∧ l' 0 ≤ view m 88 8 ∧ l' 5 = tally m (l' 0))
    ⟨rfl, Nat.zero_le _, rfl⟩ ?_ ?_)))))
  · rintro _ - _ l' ⟨rfl, h1, h2⟩ hc
    rename_i m
    have hc : l' 0 < view m 88 8 := hc
    have hb : view m 88 8 < 2 ^ 64 := R.rd_lt m .gl _
    have e : tally m (l' 0 + 1) = tally m (l' 0) + if rd m .co (l' 0 + 1) = 0 then 0 else 1 := rfl
    have le := tally_le (m := m) (l' 0)
    have step {k : Nat} (l1 : Loc) (h0 : l1 0 = l' 0) (h5 : l1 5 = tally m (l' 0 + 1)) :
        wp P k (0 ≔ .add j (n 1)) (fun m' l' => m' = m ∧ l' 0 ≤ view m 88 8 ∧ l' 5 = tally m (l' 0)) m l1 := by
      refine wp_set ?_
      have e0 : R.set l1 0 ((Exp.add j (n 1)).eval m l1) 0 = l' 0 + 1 :=
        show (l1 0 + 1) % 2 ^ 64 = l' 0 + 1 by omega
      exact ⟨rfl, by rw [e0]; exact hc, by rw [e0]; exact h5⟩
    refine wp_seq (wp_ite (fun hn => wp_set (step _ rfl ?_)) fun hn => wp_skip (step _ rfl ?_))
    · have hn : ¬ rd m .co (l' 0 + 1) = 0 := (named_holds (e := j) (l := l')).mp hn
      rw [e, ite_eq_right hn]
      show (l' 5 + 1) % 2 ^ 64 = _
      omega
    · have hn : rd m .co (l' 0 + 1) = 0 := Classical.not_not.mp (mt (named_holds (e := j) (l := l')).mpr hn)
      rw [e, ite_eq_left hn]; exact h2
  · rintro _ l' ⟨rfl, h1, h2⟩ hc
    rename_i m
    have hc : ¬ l' 0 < view m 88 8 := hc
    refine wp_need fun h3 => h l' ?_
    have h3 : view m 73 (view m (60 + 0) (view m 89 1)) = l' 5 := h3
    rw [h3, h2, Nat.le_antisymm h1 (Nat.not_lt.mp hc)]

def written (m : Mem) (k : Nat) : Bytes := (List.range k).map fun i => .ofNat (view m 59 i)

def owed (I : Items) (s : Nat → Nat) : Nat → Bytes
  | 0 => []
  | k + 1 => text I (s k) ++ owed I s k

theorem owed_same {I : Items} {s s' : Nat → Nat} : ∀ {k : Nat}, (∀ i < k, s' i = s i) → owed I s' k = owed I s k
  | 0, _ => rfl
  | k + 1, h => by rw [owed, owed, h k (by omega), owed_same fun i hi => h i (by omega)]

theorem owed_push {I : Items} {a v : Nat} (ha : a < 2 ^ 32) (hv : v < 2 ^ 32) :
    owed I (view (put m 58 a v) 58) (a + 1) = text I v ++ owed I (view m 58) a := by
  rw [owed, view_put_same (.inl rfl) ha ha, ite_eq_left rfl, show v % (place 58).1.size = v from Nat.mod_eq_of_lt hv,
    owed_same fun i hi => by rw [view_put_same (.inl rfl) ha (by omega), ite_eq_right (by omega)]]

theorem written_push {a v : Nat} (ha : a < 2 ^ 32) (hv : v < 2 ^ 8) :
    written (put m 59 a v) (a + 1) = written m a ++ [.ofNat v] := by
  rw [written, List.range_succ, List.map_append, List.map_singleton, view_put_same (.inr rfl) ha ha, ite_eq_left rfl,
    show v % (place 59).1.size = v from Nat.mod_eq_of_lt hv]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  rw [view_put_same (.inr rfl) ha (by omega), ite_eq_right (by omega)]

theorem push_wp {e : Nat} {I : Items} (he : e < 2 ^ 32) : ∀ (ps : List Nat) (m : Mem) (l : Loc), itemsOf m = I → l 4 = e →
    l 3 + ps.length < 2 ^ 32 →
    (∀ m' l', itemsOf m' = I → view m' 59 = view m 59 → l' 2 = l 2 → l' 3 = l 3 + ps.length →
      (∀ p ∈ ps, I p e < e) →
      owed I (view m' 58) (l' 3) = (ps.reverse.flatMap fun p => text I (I p e)) ++ owed I (view m 58) (l 3) →
      Q m' l') → wp P k (push ps) Q m l
  | [], m, l, hI, hl, _, h => wp_skip (h m l hI rfl rfl rfl (by simp) rfl)
  | p :: ps, m, l, hI, hl, hn, h => by
    simp only [List.length_cons] at hn
    refine wp_seq (wp_need fun hp => wp_seq (wp_poke (wp_seq (wp_set ?_))))
    have pe : view m (60 + p) (l 4) = I p e := by rw [← hI, ← hl]
    have hp : view m (60 + p) (l 4) < l 4 := hp
    have e3 : ∀ m', R.set l 3 ((Exp.add (.var 3) (n 1)).eval m' l) 3 = l 3 + 1 := fun _ =>
      show (l 3 + 1) % 2 ^ 64 = l 3 + 1 by omega
    refine push_wp he ps _ _ ((items_put (.inl rfl) ..).trans hI) hl (by rw [e3]; omega) fun m' l' k1 k2 k3 k4 k5 k6 => ?_
    rw [e3] at k4 k6
    have k6 : owed I (view m' 58) (l' 3) = _ ++ owed I (view (put m 58 (l 3) (view m (60 + p) (l 4))) 58) (l 3 + 1) := k6
    refine h m' l' k1 (k2.trans (view_put (.inl rfl) (by decide) ..)) k3 (by rw [k4, List.length_cons]; omega) ?_ ?_
    · exact List.forall_mem_cons.mpr ⟨by rw [← pe, ← hl]; exact hp, k5⟩
    · rw [k6, owed_push (by omega) (by omega), pe]; simp

theorem print_wp (hr : view m 89 1 < 2 ^ 32) (h : ∀ m' l', written m' (l' 2) = text (itemsOf m) (view m 89 1) → Q m' l') :
    wp P k print Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_poke (wp_seq (wp_set (wp_loop (fun m' l' => itemsOf m' = itemsOf m ∧
    l' 3 ≤ 2 ^ 31 + 10 ∧ l' 2 ≤ 2 ^ 31 ∧
    written m' (l' 2) ++ owed (itemsOf m) (view m' 58) (l' 3) = text (itemsOf m) (view m 89 1)) ?_ ?_ ?_))))))
  · refine ⟨items_put (.inl rfl) .., show 1 ≤ 2 ^ 31 + 10 by decide, Nat.zero_le _, ?_⟩
    exact (owed_push (m := m) (a := 0) (by decide) hr).trans (List.append_nil _)
  · rintro _ - m' l' ⟨hI, h3, h2, hw⟩ hc
    have hc : ¬ l' 3 = 0 := hc
    refine wp_seq (wp_need ?_)
    rintro ⟨g3, g2⟩
    have g3 : l' 3 < 2 ^ 31 := g3
    have g2 : l' 2 < 2 ^ 31 := g2
    refine wp_seq (wp_set (wp_seq (wp_set ?_)))
    obtain ⟨a, ha⟩ : ∃ a, l' 3 = a + 1 := Nat.exists_eq_succ_of_ne_zero hc
    have e3 : (Exp.sub (.var 3) (n 1)).eval m' l' = a := show (l' 3 + 2 ^ 64 - 1) % 2 ^ 64 = a by omega
    rw [e3]
    generalize hl1 : R.set l' 3 a = l1
    have a2 : l1 2 = l' 2 := by subst hl1; rfl
    have a3 : l1 3 = a := by subst hl1; rfl
    have e4 : (peek 58 (.var 3)).eval m' l1 = view m' 58 a := by rw [← a3]; rfl
    rw [e4]
    have hv : view m' 58 a < 2 ^ 32 := R.rd_lt m' .rs _
    generalize hx : view m' 58 a = x at hv
    generalize hl2 : R.set l1 4 x = l2
    have b2 : l2 2 = l' 2 := by subst hl2; exact a2
    have b3 : l2 3 = a := by subst hl2; exact a3
    have b4 : l2 4 = x := by subst hl2; rfl
    rw [ha, owed, hx] at hw
    refine wp_ite (fun lo => wp_ite (fun e0 => wp_skip ?_) fun e0 => wp_seq (wp_poke (wp_set ?_))) fun hi => ?_
    · have e0 : l2 4 = 0 := e0
      rw [← b4, e0, text_zero, List.nil_append] at hw
      exact ⟨hI, by omega, by omega, by rw [b2, b3]; exact hw⟩
    · have lo : l2 4 < 128 := lo
      have e0 : ¬ l2 4 = 0 := e0
      rw [text_low (by omega) (by omega)] at hw
      have e2 : ∀ m', R.set l2 2 ((Exp.add (.var 2) (n 1)).eval m' l2) 2 = l' 2 + 1 := fun _ =>
        show (l2 2 + 1) % 2 ^ 64 = l' 2 + 1 by omega
      refine ⟨(items_put (.inr rfl) ..).trans hI, show l2 3 ≤ _ by omega, by rw [e2]; omega, ?_⟩
      rw [e2, show ∀ v, R.set l2 2 v 3 = l2 3 from fun _ => rfl, b3, view_put (.inr rfl) (by decide)]
      show written (put m' 59 (l2 2) (l2 4)) _ ++ _ = _
      rw [b2, b4, written_push (by omega) (by omega), List.append_assoc]; exact hw
    · have hi : ¬ l2 4 < 128 := hi
      refine push_wp (e := x) hv _ _ _ hI b4 (show l2 3 + 10 < _ by omega) fun m'' l'' k1 k2 k3 k4 k5 k6 => ?_
      have k4 : l'' 3 = l2 3 + 10 := k4
      refine ⟨k1, by omega, by omega, ?_⟩
      rw [text_node (by omega) fun p hp => k5 p (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)] at hw
      rw [k6, k3, b2, b3, show written m'' = written m' by funext i; simp only [written, k2]]
      exact hw
  · rintro m' l' ⟨hI, h3, h2, hw⟩ hc
    have hc : ¬ ¬ l' 3 = 0 := hc
    rw [Classical.not_not.mp hc] at hw
    exact h m' l' (by simpa [owed] using hw)

theorem program_ok {bs : Base} {U : Name → Prop} {E : Nat → Name} {S : Nat → Tree} (A : Names m bs U E S) :
    wp P k program (fun m' l' => ∃ ls, Listed m bs U E S (view m 88 8) ls ∧
      written m' (l' 2) = (Output.accept (view m 88 0) ls).text) m l := by
  refine wp_seq (checkAll_wp fun l' hg hn hr hk => wp_seq (countAll_wp fun l' hc =>
    print_wp (Nat.lt_trans hr hn) fun m' l'' hw => ?_))
  obtain ⟨ls, h1, h2⟩ := report_ok hg A hr hk hc
  exact ⟨ls, h1, hw.trans h2⟩

end Soulgem.Layout
