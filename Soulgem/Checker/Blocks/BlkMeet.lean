module

public import Soulgem.Checker.Blocks.BlkMiss

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

def Fixed1 (m : Mem) (i : Nat) (e : Exp) (l : Loc) (v : Nat) : Prop := ∀ a, e.eval m (set l i a) = v

def onlyE (i : Nat) (t d k r w c : Exp) : Stmt :=
  i ≔ #0 ;; .loop (&i ≺ k) (need (L .bs (r ⊞ &i) ≺ c ⋎ misses t (d ⊟ #1 ⊟ &i) (L .bs (w ⊞ &i))) ;; i ≔ &i ⊞ #1)

def onlyP (i : Nat) (t d k r w : Exp) (c : Nat) : Stmt := onlyE i t d k r w #c

omit [Stat B] [Need B] in
theorem wp_onlyE (N : Naming) [CmpHost N B] (hI : Inv m G B) {i t d k r c : Nat} {et ed ek er ew ec : Exp} {tt : Tree} (ht : G.term t = some tt)
    (h1 : Fixed1 m i et l t) (h2 : Fixed1 m i ed l d) (h3 : Fixed1 m i ek l k) (h4 : Fixed1 m i er l r) (hk : k ≤ d) (hd : d < 2 ^ 32)
    (hr : r + k < 2 ^ 40) (hc : Fixed1 m i ec l c) {Q : Mem → Loc → Prop}
    (hQ : ∀ a, (∀ j < k, c ≤ rd m .bs (r + j) → ¬ tt.reads (d - 1 - j)) → Q m (set l i a)) :
    wp P (fun _ => True) n (onlyE i et ed ek er ew ec) Q m l := by
  refine wp_seq (wp_set (wp_loop (fun m' l' => m' = m ∧ ∃ j ≤ k, l' = set l i j ∧
    ∀ j' < j, c ≤ rd m .bs (r + j') → ¬ tt.reads (d - 1 - j')) ?_ ?_ ?_))
  · exact ⟨rfl, 0, Nat.zero_le _, rfl, by simp⟩
  · rintro k' _ _ _ ⟨rfl, j, hj, rfl, h5⟩ h6
    have h6 : j < k := by simpa [Cnd.holds, h3 j, Exp.eval, set] using h6
    refine wp_seq (wp_need fun h7 => wp_set ⟨rfl, j + 1, h6, ?_, fun j' hj' => ?_⟩)
    · have : (j + 1) % 2 ^ 64 = j + 1 := by omega
      funext y
      simp only [set, Exp.eval, ite_true, this]
      split <;> rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · exact h5 j' h
      · intro h8
        rcases h7 with h7 | h7
        · simp only [Cnd.holds, hc j', Exp.eval, h4 j', set, ite_true] at h7
          rw [Nat.mod_eq_of_lt (show r + j' < 2 ^ 64 by omega)] at h7
          omega
        · have := misses_ok N hI (tt := tt) (by rw [h1 j']; exact ht) h7
          simp only [Exp.eval, h2 j', set, ite_true] at this
          rwa [show ((d + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - j') % 2 ^ 64 = d - 1 - j' by omega] at this
  · rintro _ _ ⟨rfl, j, hj, rfl, h5⟩ h6
    obtain rfl : j = k := by
      have : ¬ j < k := by simpa [Cnd.holds, h3 j, Exp.eval, set] using h6
      omega
    exact hQ _ h5

omit [Stat B] [Need B] in
theorem wp_only (N : Naming) [CmpHost N B] (hI : Inv m G B) {i t d k r c : Nat} {et ed ek er ew : Exp} {tt : Tree} (ht : G.term t = some tt)
    (h1 : Fixed1 m i et l t) (h2 : Fixed1 m i ed l d) (h3 : Fixed1 m i ek l k) (h4 : Fixed1 m i er l r) (hk : k ≤ d) (hd : d < 2 ^ 32)
    (hr : r + k < 2 ^ 40) (_ : c < 2 ^ 32) {Q : Mem → Loc → Prop} (hQ : ∀ a, (∀ j < k, c ≤ rd m .bs (r + j) → ¬ tt.reads (d - 1 - j)) → Q m (set l i a)) :
    wp P (fun _ => True) n (onlyP i et ed ek er ew c) Q m l := wp_onlyE N hI ht h1 h2 h3 h4 hk hd hr (fun _ => rfl) hQ

def Meets (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (Γ : List Tree) (t u : Tree) (v : RawLevel)
    (m : Mem) (G : Ghost) : Prop :=
  SortedAt B ps us I Γ u v m G ∧ (Due B m G I → EqIn (Need.worlds B) ps us Γ t u) ∧ SortedAt B ps us I Γ t v m G

theorem Meets.stays (Γ : List Tree) (t u : Tree) (v : RawLevel) : Stays B (Meets B ps us I Γ t u v) :=
  Stays.and (SortedAt.stays _ _ _) (Stays.and (Stays.owed _) (SortedAt.stays _ _ _))

def meetP (d : Nat) (t u s : Exp) : Stmt :=
  .ite (t ≐ u) (.call d .bstep [#2, &d, u, s, #0]) (.call d .bstep [#4, &d, t, s, u])

theorem wp_meet (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP)
    (hb : Spares P S [.bs] []) (hbS : Fn.bstep ∈ S) {Γ : List Tree} (h : In B ps us I b Γ.reverse m G) {d : Nat} {t u s : Exp}
    (hd : l d = Γ.length) {Q : Mem → Loc → Prop}
    (hQ : ∀ m', (G.term (u.eval m l)).isSome → Ends B ps us I b m G Γ.reverse
      (Meets B ps us I Γ (tmAt G.term (t.eval m l)) (tmAt G.term (u.eval m l)) (lvAt G.term (s.eval m l))) m' → Q m' l) :
    wp P (fun _ => True) n (meetP d t u s) Q m l := by
  have hl : set l d Γ.reverse.length = l := funext fun y => by simp only [set]; split <;> simp_all
  refine wp_ite (fun e => ?_) fun e => ?_
  · refine wp_bstep T C hO hP hb hbS h (by simp [Exp.eval, hd]) fun m' As' fs hd' E => ?_
    simp only [Cnd.holds] at e
    simp only [Exp.eval] at hd'
    cases hd' with
    | @sort _ _ _ _ A v t1 t2 t3 =>
      rw [hl]
      refine hQ _ (by rw [t1]; rfl) ?_
      obtain ⟨G', S', h5, h6⟩ := E
      have h7 := h6 _ List.mem_cons_self
      rw [e, show tmAt G.term (u.eval m l) = A by simp [tmAt, t1], show lvAt G.term (s.eval m l) = v by simp [lvAt, t3]]
      exact ⟨G', S', h5, ⟨by simpa using t2, fun o => by simpa [Found1.Holds] using h7.1 o, h7.2 _ (by simp [Found1.terms])⟩, fun _ w _ h _ => Judge.Lawful.refl h.2,
        by simpa using t2, fun o => by simpa [Found1.Holds] using h7.1 o, h7.2 _ (by simp [Found1.terms])⟩
    | eq _ _ _ _ _ h => omega
  · refine wp_bstep T C hO hP hb hbS h (by simp [Exp.eval, hd]) fun m' As' fs hd' E => ?_
    simp only [Exp.eval] at hd'
    cases hd' with
    | @eq _ _ _ _ _ A A' v t1 t2 t3 t4 t5 _ =>
      rw [hl]
      refine hQ _ (by rw [t4]; rfl) ?_
      obtain ⟨G', S', h5, h6⟩ := E
      have h7 := h6 (.sort _ _ _) (List.mem_cons_of_mem _ List.mem_cons_self)
      have h9 := h6 (.sort _ _ _) List.mem_cons_self
      have h8 := h6 (.eq _ _ _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [show tmAt G.term (t.eval m l) = A by simp [tmAt, t1], show tmAt G.term (u.eval m l) = A' by simp [tmAt, t4],
        show lvAt G.term (s.eval m l) = v by simp [lvAt, t3]]
      exact ⟨G', S', h5, ⟨by simpa using t5, fun o => by simpa [Found1.Holds] using h7.1 o, h7.2 _ (by simp [Found1.terms])⟩,
        fun o => by simpa [Found1.Holds] using h8.1 o,
        by simpa using t2, fun o => by simpa [Found1.Holds] using h9.1 o, h9.2 _ (by simp [Found1.terms])⟩

end Soulgem.R.Blk
