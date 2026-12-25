module

public import Soulgem.Checker.Infer.RowOk

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Tabs B] {X : Fn → Stmt} {k n I F sp : Nat} {m m' : Mem} {G G' : Ghost}
  {E E' E₀ E₀' τ τ' : Nat → Nat} {tt : Tree} {t r key : Nat} {M : Nat → Prop}

theorem chain_gap {p q : Nat} (h : p ≤ q) (hn : ∀ i, p ≤ i → i < q → ¬ M i) : chain M n E τ E₀ q = chain M n E τ E₀ p := by
  induction q with
  | zero => rw [Nat.le_zero.mp h]
  | succ q ih =>
    rcases Nat.lt_or_ge q p with h' | h'
    · rw [show p = q + 1 by omega]
    · rw [chain, ite_eq_right (hn q h' (Nat.lt_succ_self q)), ih h' fun i a b => hn i a (by omega)]

theorem chain_end {p q : Nat} (hp : ∀ i, M i → i < p) (hq : ∀ i, M i → i < q) : chain M n E τ E₀ p = chain M n E τ E₀ q := by
  rcases Nat.le_total p q with h | h
  · exact (chain_gap h fun i a _ hi => absurd (hp i hi) (by omega)).symm
  · exact chain_gap h fun i a _ hi => absurd (hq i hi) (by omega)

theorem pushN_inj {a b : Nat} (h : pushN a E = pushN b E') : a = b ∧ E = E' :=
  ⟨congrFun h 0, funext fun i => congrFun h (i + 1)⟩

theorem chain_inj {n' p : Nat} (h : chain M n E τ E₀ p = chain M n' E' τ' E₀' p) :
    n = n' ∧ ∀ i < p, M i → E i = E' i ∧ τ i = τ' i := by
  induction p with
  | zero => exact ⟨Nat.succ.inj (pushN_inj h).1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ p ih =>
    simp only [chain] at h
    by_cases hp : M p
    · rw [ite_eq_left hp, ite_eq_left hp] at h
      obtain ⟨h1, h⟩ := pushN_inj h
      obtain ⟨h2, h⟩ := pushN_inj h
      refine ⟨(ih h).1, fun i hi hM => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact (ih h).2 i h' hM
      · exact ⟨h1, h2⟩
    · rw [ite_eq_right hp, ite_eq_right hp] at h
      refine ⟨(ih h).1, fun i hi hM => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact (ih h).2 i h' hM
      · exact absurd hM hp

def ExactKey (G : Ghost) (tt : Tree) (k n : Nat) (E τ : Nat → Nat) (I : Nat) : Prop :=
  ∃ E₀, G.hist k = some (chain tt.reads n E τ E₀ n, I)

theorem ExactKey.row (K : ExactKey G tt key n E τ I) (hI : Inv m G B) (ht : G.term t = some tt) (c : CtxOk m G n E τ I)
    (hr : ∀ i, tt.reads i → i < n) : RowOk m G B (t + 2 ^ 31) key r ↔ Is m r ∧ Got m G B n E τ I tt (RowP m G t r) := by
  obtain ⟨E₀, hk⟩ := K
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨h1, -, h2, h3⟩ := h t tt n E τ E₀ I rfl ht hr hk
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun _ _ _ h _ => absurd (hI.terms _ _ h).id (by omega), fun u tt' n' E' τ' E₀' I' e ht' hr' hk' => ?_⟩
    obtain rfl : t = u := by omega
    cases ht.symm.trans ht'
    obtain ⟨e1, rfl⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans hk'))
    rw [chain_end (q := n + n') hr fun i hi => Nat.lt_add_right _ (hr i hi),
      chain_end (p := n') (q := n + n') hr' fun i hi => Nat.lt_add_right _ (hr i hi)] at e1
    obtain ⟨rfl, e2⟩ := chain_inj e1
    have e2 := fun i hi => e2 i (Nat.lt_add_right _ (hr i hi)) hi
    exact ⟨h1, fun i hi => by rw [← (e2 i hi).1, ← (e2 i hi).2]; exact c.is i (hr i hi), h2,
      fun N hN => (h3 N hN).congr e2⟩

theorem ExactKey.step (K : ExactKey G tt key n E τ I) (g : Grow m G m' G') : ExactKey G' tt key n E τ I :=
  K.imp fun _ h => g.ghost.hist h

def Chained (B : Blocks Φ) [Stat B] [Tabs B] (m : Mem) (G : Ghost) (tt : Tree) (n : Nat) (E τ : Nat → Nat) (I : Nat) (l₀ : Loc)
    (p : Nat) (m' : Mem) (l : Loc) : Prop :=
  ∃ G' E₀, (∀ F sp, SI m G B m' G' F sp) ∧ (∀ i, rd m' .xw i = rd m .xw i) ∧ l 3 < 2 ^ 32 ∧
    G'.hist (l 3) = some (chain tt.reads n E τ E₀ p, I) ∧ ∀ y, y ≠ 3 → y ≠ 5 → y ≠ 10 → y ≠ 11 → y ≠ 12 → l y = l₀ y

theorem Chained.gap {l₀ : Loc} (p q : Nat) (m' : Mem) (l : Loc) (h : p ≤ q) (hn : ∀ i, p ≤ i → i < q → ¬ tt.reads i)
    (c : Chained B m G tt n E τ I l₀ p m' l) : Chained B m G tt n E τ I l₀ q m' l := by
  obtain ⟨G', E₀, h1, h2, h3, h4, h5⟩ := c
  exact ⟨G', E₀, h1, h2, h3, by rw [chain_gap h hn]; exact h4, h5⟩

theorem Chained.free {l₀ : Loc} (p : Nat) (m' : Mem) (l : Loc) (y v : Nat) (hy : y = 5 ∨ y = 10 ∨ y = 11)
    (c : Chained B m G tt n E τ I l₀ p m' l) : Chained B m G tt n E τ I l₀ p m' (set l y v) := by
  obtain ⟨G', E₀, h1, h2, h3, h4, h5⟩ := c
  have e : set l y v 3 = l 3 := by rw [set, ite_eq_right (by omega)]
  exact ⟨G', E₀, h1, h2, by rwa [e], by rwa [e], fun x a b c d f => by rw [set, ite_eq_right (by omega)]; exact h5 x a b c d f⟩

variable (O : Outs0 B X)
include O

theorem scopeX_call (hI : Inv m G B) {j v : Nat} (hj : G.hist j = some (E, I)) (hv : v < 2 ^ 32) :
    Runs (IP X) k .scope [j, v] m fun m' r => ∃ G', (∀ F sp, SI m G B m' G' F sp) ∧ (∀ i, rd m' .xw i = rd m .xw i) ∧
      r < 2 ^ 32 ∧ G'.hist r = some (pushN v E, I) := by
  have q : Spares (IP X) [.scope] [.xw] [] := fun f hf => by
    obtain rfl := List.mem_singleton.mp hf
    show scopeP.spares _ _ = true ∧ ∀ g ∈ scopeP.calls, g ∈ [Fn.scope]
    decide
  refine wp_mono ((scope_SI (O.inside k).scope O.spares hI hj hv).spares q (by simp)) ?_
  rintro m' l ⟨⟨G', S, h1, h2⟩, a⟩
  exact ⟨G', S, a.1 .xw (by simp) (by decide), h1, h2⟩

theorem exact_put (c : CtxOk m G n E τ I) (hr : ∀ i, tt.reads i → i < n) {l₀ l : Loc} (h1 : l₀ 1 = n + 1) {e : Exp} {i : Nat}
    (he : ∀ m' l', l' 5 = l 5 → l' 11 = l 11 → e.eval m' l' = i) (hi : tt.reads i) (h : Chained B m G tt n E τ I l₀ i m' l) :
    wp (IP X) (fun _ => True) k (exactP.put e) (fun m₂ l₂ => Chained B m G tt n E τ I l₀ (i + 1) m₂ l₂ ∧ l₂ 5 = l 5 ∧
      l₂ 11 = l 11 ∧ l₂ 10 = l 10) m' l := by
  obtain ⟨G', E₀, S, q, k3, hk, hl⟩ := h
  have c' := c.step (S (n + 1) 0) (Nat.le_refl _)
  have hn := hr i hi
  have hF := c.lt
  unfold border at hF
  have l1 : l 1 = n + 1 := (hl 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
  have ec : ((n + 1 + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - i) % 2 ^ 64 = n - i := by omega
  refine wp_seq (wp_set (wp_seq ?_))
  refine call_eq (fun j _ => scopeX_call O (S 0 0).step.inv hk (Nat.lt_trans ((S 0 0).step.inv.is_lt (c'.is i hn).2) (by decide)) (k := j)) (by
    evloc [he _ l rfl rfl, l1, ec]; rw [c'.ty i hn]) ?_
  rintro m₁ r₁ ⟨G₁, S₁, q₁, r32, hr₁⟩
  have c₁ := c'.step (S₁ (n + 1) 0) (Nat.le_refl _)
  refine call_eq (fun j _ => scopeX_call O (S₁ 0 0).step.inv hr₁ (Nat.lt_trans ((S₁ 0 0).step.inv.is_lt (c₁.is i hn).1) (by decide)) (k := j)) (by
    evloc [he _ l rfl rfl, l1, ec]; rw [c₁.val i hn]) ?_
  rintro m₂ r₂ ⟨G₂, S₂, q₂, r32', hr₂⟩
  have le := Nat.le_refl
  refine ⟨⟨G₂, E₀, fun F sp => ((S F sp).trans (S₁ F sp) (le _) (le _)).trans (S₂ F sp) (le _) (le _),
    fun i => ((q₂ i).trans (q₁ i)).trans (q i), ?_, ?_, fun y a b c d f => ?_⟩, ?_, ?_, ?_⟩
  · simpa only [set, ite_true] using r32'
  · simp only [set, ite_true, chain, ite_eq_left hi]; exact hr₂
  · simp only [set, a, f, ite_false]; exact hl y a b c d f
  all_goals simp [set]

theorem exact_ok (hI : Inv m G B) (ht : G.term t = some tt) (hr : ∀ i, tt.reads i → i < n) (c : CtxOk m G n E τ I) :
    Runs (IP X) k .exact [t, n + 1] m fun m' r => ∃ G', (∀ F sp, SI m G B m' G' F sp) ∧ ExactKey G' tt r n E τ I := by
  have T := hI.terms t tt ht
  have le := Nat.le_refl
  have hF := c.lt
  unfold border at hF
  obtain ⟨E₀, h0, -⟩ := c.tys n (le n)
  rw [Nat.sub_self] at h0
  refine wp_seq (call_eq (fun j _ => scopeX_call O hI h0 (show n + 1 < 2 ^ 32 by omega) (k := j)) (by evloc) ?_)
  rintro m₁ r₁ ⟨G₁, S₁, -, r32, h₁⟩
  have I₁ := (S₁ 0 0).step.inv
  have c₁ := c.step (S₁ (n + 1) 0) (le _)
  have ht₁ : G₁.term t = some tt := (S₁ 0 0).step.grow.ghost.term ▸ ht
  have T₁ := I₁.terms t tt ht₁
  have fin : ∀ {m₂ m₃ l₀ l' p}, (∀ F sp, SI m₁ G₁ B m₂ G₁ F sp) → Chained B m₂ G₁ tt n E τ I l₀ p m₃ l' → (∀ i, tt.reads i → i < p) →
      ∃ G', (∀ F sp, SI m G B m₃ G' F sp) ∧ ExactKey G' tt (l' 3) n E τ I := by
    rintro m₂ m₃ l₀ l' p S₂ ⟨G', E₁, S, -, -, h4, -⟩ hp
    exact ⟨G', fun F sp => ((S₁ F sp).trans (S₂ F sp) (le _) (le _)).trans (S F sp) (le _) (le _), E₁, by
      rw [chain_end (q := p) hr hp]; exact h4⟩
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m' l' => ∃ G', (∀ F sp, SI m G B m' G' F sp) ∧ ExactKey G' tt (l' 3) n E τ I) ?_
    fun m' l' h => wp_set (by simpa only [Exp.eval, set, ite_true] using h))))
  refine wp_ite (fun hw => ?_) fun hw => ?_ <;> evloc [wideE] at hw
  · have hw := wide_iff.mp hw
    refine wp_seq (call_eq (fun j _ => Runs.apart (wset_ok (X := inferX X) m₁ G₁ t tt I₁ ht₁) O.spares) (by evloc) ?_)
    rintro m₂ a ⟨⟨I₂, S₂, hp⟩, ap⟩
    have S₂' : ∀ F sp, SI m₁ G₁ B m₂ G₁ F sp := fun F sp => .all (fun F => S₂.step I₁ I₂ F) ap
    have emk : rd m₂ .mk t = rd m₁ .mk t := S₂.same .mk (by decide) _
    obtain ⟨hs, hfr⟩ := hp (by rw [emk]; exact hw)
    have ff := setEnd_lt m₂
    have hlen := setLen_le (m := m₂) t
    refine wp_seq (wp_set ?_)
    generalize hl₁ : set (set _ 8 a) 9 _ = l₁
    have h9 : l₁ 9 = setLen m₂ t := by
      subst hl₁; simp only [set, ite_true]
      exact lenE_eval (by evloc [emk]) (by rw [emk]; exact hw)
    have h8 : l₁ 8 = a := by subst hl₁; rfl
    have h1 : l₁ 1 = n + 1 := by subst hl₁; rfl
    have h3 : l₁ 3 = r₁ := by subst hl₁; rfl
    refine wp_words (tt := tt) (X := inferX X) (J := Chained B m₂ G₁ tt n E τ I l₁) (A := a) (N := setLen m₂ t) (by decide) (by omega) hlen
      (fun p m' l' c => ?_) Chained.gap
      (fun p m' l' v c => ⟨c.free _ _ _ _ _ (.inl rfl), c.free _ _ _ _ _ (.inr (.inr rfl)), c.free _ _ _ _ _ (.inr (.inl rfl))⟩)
      (fun k _ y c m' l' h1' h2 h3' h4 h5 h6 h7 => ?_) ?_ fun m' l' c => ?_
    · obtain ⟨-, -, -, q, -, -, e⟩ := c
      exact ⟨(e 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8,
        (e 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9, fun i hi => by rw [q]; exact hs i hi⟩
    · exact exact_put O (c₁.step (S₂' (n + 1) 0) (le _)) hr h1 (fun m l e1 e2 => by evloc [e1, e2, h2, h4]; omega) h6 h7
    · exact ⟨G₁, E₀, .refl I₂, fun _ => rfl, by rw [h3]; exact r32, by rw [h3]; exact h₁, fun _ _ _ _ _ _ => rfl⟩
    · refine fin S₂' c fun i hi => ?_
      have := (T₁.wide hw i hi).1
      have : setLen m₂ t = rng m₁ t / 64 + 1 := S₂.len t
      omega
  · have hm := T₁.mask (by simpa using mt wide_iff.mpr hw)
    refine wp_seq (wp_set (wp_bits (V := tt.reads) (X := inferX X) (J := Chained B m₁ G₁ tt n E τ I (set (set (args [t, n + 1]) 3 r₁) 4 (rd m₁ .mk t)))
      (b := 0) (W := rd m₁ .mk t % 2 ^ 30) ⟨by omega, fun i _ => ?_⟩ Chained.gap (fun p m' l' v c => c.free _ _ _ _ _ (.inl rfl))
      (fun k _ c m' l' h1 h2 h3 h4 h5 => ?_) (Chained.free _ _ _ _ _ (.inl rfl)
        ⟨G₁, E₀, .refl I₁, fun _ => rfl, r32, h₁, fun _ _ _ _ _ _ => rfl⟩) ?_ fun m' l' c => ?_))
    · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff, Nat.zero_add, hm]
    · exact wp_mono (exact_put O c₁ hr (l₀ := set (set (args [t, n + 1]) 3 r₁) 4 (rd m₁ .mk t)) rfl (fun m l e1 e2 => by evloc [e1, h2, Nat.zero_add]) h4 h5)
        fun _ _ h => ⟨h.1, h.2.1⟩
    · evloc
    · exact fin (.refl I₁) c fun i hr => by have := ((hm i).mp hr).1; omega

end Soulgem.R
