module

public import Soulgem.Checker.Blocks.BlkLoop
public import Soulgem.Checker.Blocks.CellTerm

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

theorem teleAt_length (T : Nat → Option Tree) (q k : Nat) : (teleAt T b q k).length = k := by simp [teleAt]

theorem teleAt_get {T : Nat → Option Tree} {q k i : Nat} (h : i < k) :
    (teleAt T b q k)[i]? = some (tmAt T (b (q + 2 * i)), lvAt T (b (q + 2 * i + 1))) := by simp [teleAt, h]

theorem teleAt_take {T : Nat → Option Tree} {q k j : Nat} (h : j ≤ k) : (teleAt T b q k).take j = teleAt T b q j := by
  simp [teleAt, ← List.map_take, List.take_range, Nat.min_eq_left h]

def under (T : Nat → Option Tree) (b : Nat → Nat) (Γ : List Tree) (q j : Nat) : List Tree :=
  (Γ ++ (teleAt T b q j).map Prod.fst).reverse

theorem under_length {T : Nat → Option Tree} {Γ : List Tree} {q j : Nat} : (under T b Γ q j).length = Γ.length + j := by
  simp [under, teleAt_length, Nat.add_comm]

theorem under_succ {T : Nat → Option Tree} {Γ : List Tree} {q j : Nat} :
    under T b Γ q (j + 1) = tmAt T (b (q + 2 * j)) :: under T b Γ q j := by
  simp [under, teleAt, List.range_succ]

def SortedAt (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (Γ : List Tree) (A : Tree) (v : RawLevel)
    (m : Mem) (G : Ghost) : Prop :=
  Lies A Γ.length ∧ (Due B m G I → v.levelsIn ps = true ∧ SortIn (Need.worlds B) ps us Γ A v) ∧ Sees B m G I A

theorem SortedAt.stays (Γ : List Tree) (A : Tree) (v : RawLevel) : Stays B (SortedAt B ps us I Γ A v) :=
  Stays.and (Stays.pure _) (Stays.and (Stays.owed _) (Stays.sees _ _))

def BoundBy (ps : List Name) (us : List RawLevel) (T : Nat → Option Tree) (u : Nat) (v : RawLevel) : Prop :=
  u ≠ noBound → LevelEq ((lvAt T u).subst ps us) .zero ∨ LevelLe (v.subst ps us) ((lvAt T u).subst ps us)

def TeleOk (B : Judge Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (Γ : List Tree)
    (u : Nat) (xs : List (Tree × RawLevel)) (m : Mem) (G : Ghost) : Prop :=
  ∀ (j : Nat) x, xs[j]? = some x → SortedAt B ps us I (Γ ++ (xs.take j).map Prod.fst) x.1 x.2 m G ∧ (Due B m G I → BoundBy ps us T u x.2)

theorem TeleOk.stays (T : Nat → Option Tree) (Γ : List Tree) (u : Nat) (xs) : Stays B (TeleOk B ps us I T Γ u xs) :=
  fun hI S h j x hx => ⟨SortedAt.stays _ _ _ hI S (h j x hx).1, Stays.owed _ hI S (h j x hx).2⟩

def teleP (i x d : Nat) (q k u : Exp) : Stmt :=
  i ≔ #0 ;; .loop (&i ≺ k) (x ≔ q ⊞ .shl 1 (&i) ;; .call d .bstep [#1, &d, L .bs (&x), L .bs (&x ⊞ #1), u] ;; i ≔ &i ⊞ #1)

def Fixed3 (b : Nat → Nat) (i x d : Nat) (e : Exp) (l : Loc) (v : Nat) : Prop := ∀ m, (∀ i, rd m .bs i = b i) → ∀ a a' a'', e.eval m (set (set (set l i a) x a') d a'') = v

theorem wp_tele (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP)
    (hb : Spares P S [.bs] []) (hbS : Fn.bstep ∈ S) {Γ : List Tree} (h : In B ps us I b Γ.reverse m G) {i x d q k u : Nat} {eq ek eu : Exp}
    (hix : i ≠ x) (hid : i ≠ d) (hxd : x ≠ d) (hd : l d = Γ.length) (h1 : Fixed3 b i x d eq l q) (h2 : Fixed3 b i x d ek l k)
    (h3 : Fixed3 b i x d eu l u) (hq : q + 2 * k < 2 ^ 40) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' a a', Ends B ps us I b m G (under G.term b Γ q k) (TeleOk B ps us I G.term Γ u (teleAt G.term b q k)) m' →
      Q m' (set (set (set l i a) x a') d (Γ.length + k))) :
    wp P (fun _ => True) n (teleP i x d eq ek eu) Q m l := by
  let V : Nat → Loc → Prop := fun j l' => ∃ a', l' = set (set (set l i j) x a') d (Γ.length + j)
  refine wp_seq (wp_set (wp_rounds (i := i) (N := k) (As := fun j => under G.term b Γ q j) (V := fun l' => V (l' i) l')
    (C := fun j m' G' => SortedAt B ps us I (Γ ++ (teleAt G.term b q j).map Prod.fst) (tmAt G.term (b (q + 2 * j))) (lvAt G.term (b (q + 2 * j + 1))) m' G' ∧
      (Due B m' G' I → BoundBy ps us G.term u (lvAt G.term (b (q + 2 * j + 1)))))
    (fun j => Stays.and (SortedAt.stays _ _ _) (Stays.owed _)) (by simpa [under, teleAt] using h) (by simp [set, Exp.eval]) ?_ ?_ ?_ ?_))
  · refine ⟨l x, funext fun y => ?_⟩
    simp only [set, Exp.eval, ite_true]
    by_cases e1 : y = d <;> by_cases e2 : y = x <;> by_cases e3 : y = i <;> simp_all
  · rintro m' G' l' j h' ⟨a', e⟩ hj hjk
    rw [e, hj]
    simp only [Cnd.holds, h2 m' h'.bs j a' (Γ.length + j)]
    simp [Exp.eval, set, hix, hid]
  · rintro k' hk' m₁ G₁ l₁ j hj h4 T₁ ⟨a', e⟩ hij
    rw [hij] at e
    subst e
    have e1 : ∀ v, (Exp.add eq (.shl 1 (&i))).eval m₁ (set (set (set l i j) x a') d v) = q + 2 * j := fun v => by
      simp only [Exp.eval, h1 m₁ h4.bs j a' v]
      simp only [set, hid, hix, ite_false, ite_true]; omega
    refine wp_seq (wp_set (wp_seq ?_))
    rw [e1]
    have hs : set (set (set (set l i j) x a') d (Γ.length + j)) x (q + 2 * j) = set (set (set l i j) x (q + 2 * j)) d (Γ.length + j) := funext fun y => by
      simp only [set]; by_cases e1 : y = d <;> by_cases e2 : y = x <;> simp_all
    rw [hs]
    have hl := (under_length (T := G.term) (b := b) (Γ := Γ) (q := q) (j := j))
    refine wp_bstep T (fun i hi => C i (by omega)) hO hP hb hbS h4 (by simp [Exp.eval, set, hl]) fun m₂ As' fs hd' E => ?_
    have hu : eu.eval m₁ (set (set (set l i j) x (q + 2 * j)) d (Γ.length + j)) = u := h3 _ h4.bs _ _ _
    have hx1 : (q + 2 * j + 1) % 2 ^ 64 = q + 2 * j + 1 := by omega
    simp only [hu, Exp.eval, T₁] at hd'
    simp only [set, hxd, ite_false, ite_true, h4.bs, hx1] at hd'
    have fin : ∀ {A v} gs, As' = A :: under G.term b Γ q j → G.term (b (q + 2 * j)) = some A → G.term (b (q + 2 * j + 1)) = some (.sort v) →
        Lies A (under G.term b Γ q j).length → fs = .sort (under G.term b Γ q j) A v :: gs → (u ≠ noBound → ∃ w, G.term u = some (.sort w) ∧ .le v w ∈ gs) →
        wp P (fun _ => True) k' (i ≔ &i ⊞ #1) (fun m' l' => Ends B ps us I b m₁ G₁ (under G.term b Γ q (j + 1)) (fun m' G' =>
          SortedAt B ps us I (Γ ++ (teleAt G.term b q j).map Prod.fst) (tmAt G.term (b (q + 2 * j))) (lvAt G.term (b (q + 2 * j + 1))) m' G' ∧
          (Due B m' G' I → BoundBy ps us G.term u (lvAt G.term (b (q + 2 * j + 1))))) m' ∧ V (l' i) l' ∧ l' i = j + 1) m₂
          (set (set (set (set l i j) x (q + 2 * j)) d (Γ.length + j)) d As'.length) := by
      rintro A v gs rfl t1 t2 t3 rfl t4
      have a1 : tmAt G.term (b (q + 2 * j)) = A := by simp [tmAt, t1]
      have a2 : lvAt G.term (b (q + 2 * j + 1)) = v := by simp [lvAt, t2]
      refine wp_set ⟨?_, ?_, ?_⟩
      · obtain ⟨G₂, S₂, h5, h6⟩ := E
        refine ⟨G₂, S₂, by rw [under_succ, a1]; exact h5, ?_⟩
        rw [a1, a2]
        have h7 := h6 _ List.mem_cons_self
        refine ⟨⟨by simpa [under, Nat.add_comm] using t3, fun o => by simpa [Found1.Holds, under] using h7.1 o, h7.2 A (by simp [Found1.terms])⟩, fun o hu => ?_⟩
        obtain ⟨w, t5, t6⟩ := t4 hu
        have := (h6 _ (List.mem_cons_of_mem _ t6)).1 o
        simpa [lvAt, t5, Found1.Holds] using this
      · refine ⟨q + 2 * j, funext fun y => ?_⟩
        have : (j + 1) % 18446744073709551616 = j + 1 := by omega
        simp only [set, Exp.eval, List.length_cons, hl, hid, hix, ite_false, ite_true]
        by_cases e1 : y = d <;> by_cases e2 : y = x <;> by_cases e3 : y = i <;> simp_all <;> omega
      · have : (j + 1) % 18446744073709551616 = j + 1 := by omega
        simp [set, Exp.eval, hid, hix, this]
    cases hd' with
    | bind t1 t2 t3 => exact fin _ rfl t1 t3 t2 rfl fun h => absurd rfl h
    | bound t1 t2 t3 t4 => exact fin _ rfl t1 t3 t2 rfl fun _ => ⟨_, t4, by simp⟩
    | eq _ _ _ _ _ h => omega
  · rintro m' l' ⟨G', S', h5, h6⟩ ⟨a', e⟩ hik
    rw [e, hik]
    refine hQ _ _ _ ⟨G', S', h5, fun j y hy => ?_⟩
    have hj : j < k := by have := (List.getElem?_eq_some_iff.mp hy).1; rwa [teleAt_length] at this
    rw [teleAt_get hj] at hy
    cases hy
    rw [teleAt_take (Nat.le_of_lt hj)]
    exact h6 j hj

end Soulgem.R.Blk
