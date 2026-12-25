module

public import Soulgem.Theory.Native.TableRun
public import Soulgem.Theory.Native.FillDuties

/-! From the table to the cells that `nativeP` reads. -/

@[expose] public section

namespace Soulgem.R

open Lean (Name)
open Soulgem.Tree

variable {P : Fn → Stmt} {n : Nat} {m : Mem} {l : Loc} {σ : Nat → Tree}

def putRow : Nat → List Exp → Stmt
  | _, [] => .skip
  | j, e :: es => .store .st (&3 ⊞ #j) e ;; putRow (j + 1) es

def blockP (n x : Nat) (es : List Exp) : Stmt :=
  1 ≔ #0 ;; .loop (&1 ≺ #n) (3 ≔ &x ⊞ .mul &1 #es.length ;; putRow 0 es ;; 1 ≔ &1 ⊞ #1)

def Within (m m' : Mem) (s e : Nat) : Prop :=
  (∀ c, c ≠ .st → ∀ i, rd m' c i = rd m c i) ∧ ∀ i < 2 ^ 32, i < s ∨ e ≤ i → rd m' .st i = rd m .st i

theorem Within.refl (m : Mem) (s e : Nat) : Within m m s e := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Within.trans {m' m'' : Mem} {s e : Nat} (h : Within m m' s e) (h' : Within m' m'' s e) : Within m m'' s e :=
  ⟨fun c hc i => (h'.1 c hc i).trans (h.1 c hc i), fun i h1 h2 => (h'.2 i h1 h2).trans (h.2 i h1 h2)⟩

theorem Within.mono {m' : Mem} {s e s' e' : Nat} (h : Within m m' s e) (h1 : s' ≤ s) (h2 : e ≤ e') : Within m m' s' e' :=
  ⟨h.1, fun i hi h' => h.2 i hi (by omega)⟩

theorem putRow_ok {s e p k : Nat} {f : Nat → Nat} : ∀ {es : List Exp} {j : Nat} {m₀ : Mem}, l 3 = p → s ≤ p → p + (j + es.length) ≤ e → e ≤ 2 ^ 31 →
    Within m m₀ s e → (∀ m', Within m m' s e → ∀ i (hi : i < es.length), es[i].eval m' l % 2 ^ 32 = f (j + i)) →
    ∀ {Q : Mem → Loc → Prop}, (∀ m', Within m m' s e → Within m₀ m' (p + j) (p + (j + es.length)) →
      (∀ i, j ≤ i → i < j + es.length → rd m' .st (p + i) = f i) → Q m' l) → wp P (fun _ => True) n (putRow j es) Q m₀ l
  | [], j, m₀, _, _, _, _, h0, _, _, hQ => wp_skip (hQ m₀ h0 (.refl ..) fun i h1 h2 => absurd h2 (by simp only [List.length_nil]; omega))
  | x :: es, j, m₀, h3, hs, he, h31, h0, hx, _, hQ => by
    simp only [List.length_cons] at he hQ
    have v : Exp.eval m₀ l (&3 ⊞ #j) = p + j := by simp only [Exp.eval, h3]; omega
    have W : Within m₀ (wr m₀ .st (p + j) (x.eval m₀ l)) (p + j) (p + j + 1) :=
      ⟨fun c hc i => rd_wr_col hc .., fun i hi h => rd_wr_ne _ _ _ (by omega)⟩
    refine wp_seq (wp_store ?_)
    rw [v]
    refine putRow_ok (s := s) (e := e) (p := p) (k := k) (f := f) h3 hs (by omega) h31 (h0.trans (W.mono (by omega) (by omega)))
      (fun m' hm i hi => by
        have := hx m' hm (i + 1) (Nat.succ_lt_succ hi)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this) fun m' h1 h2 h4 => hQ m' h1
          ((W.mono (by omega) (by omega)).trans (h2.mono (by omega) (by omega))) fun i h5 h6 => ?_
    by_cases hi : i = j
    · subst hi
      rw [h2.2 _ (by omega) (.inl (by omega)), rd_wr_same]
      exact hx m₀ h0 0 (Nat.succ_pos _)
    · exact h4 i (by omega) (by omega)

theorem block_ok {x N s e : Nat} {es : List Exp} {f : Nat → Nat → Nat} (hx : 12 ≤ x) (hN : N ≤ 2 ^ 31) (hb : l x + N * es.length ≤ e) (hs : s ≤ l x) (h31 : e ≤ 2 ^ 31)
    {m₀ : Mem} (h0 : Within m m₀ s e)
    (hf : ∀ m' l', Within m m' s e → (∀ y, 12 ≤ y → l' y = l y) → l' 1 < N → ∀ j (hj : j < es.length), es[j].eval m' l' % 2 ^ 32 = f (l' 1) j)
    {Q : Mem → Loc → Prop} (hQ : ∀ m' l', Within m m' s e → Within m₀ m' (l x) (l x + N * es.length) → (∀ y, 12 ≤ y → l' y = l y) →
      l' 0 = l 0 → (∀ k < N, ∀ j < es.length, rd m' .st (l x + k * es.length + j) = f k j) → Q m' l') :
    wp P (fun _ => True) n (blockP N x es) Q m₀ l := by
  obtain ⟨w, hw⟩ : ∃ w, es.length = w := ⟨_, rfl⟩
  simp only [hw] at hb hQ
  have mul : ∀ {k}, k < N → k * w + w ≤ N * w := fun {k} h => by have := Nat.mul_le_mul_right w h; rwa [Nat.succ_mul] at this
  refine wp_seq (wp_set (wp_loop (fun m' v => Within m m' s e ∧ Within m₀ m' (l x) (l x + N * w) ∧ (∀ y, 12 ≤ y → v y = l y) ∧ v 0 = l 0 ∧
    v 1 ≤ N ∧ ∀ k < v 1, ∀ j < w, rd m' .st (l x + k * w + j) = f k j)
    ⟨h0, .refl .., fun y hy => by simp only [set, show ¬ y = 1 by omega, ite_false], rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩ ?_ ?_))
  · rintro - - m' v ⟨h1, h2, h3, h4, h5, h6⟩ hi
    have hi : v 1 < N := hi
    have b := mul hi
    have nw : N * w ≤ 2 ^ 31 := by omega
    have e3 : Exp.eval m' v (&x ⊞ .mul &1 #es.length) = l x + v 1 * w := by simp only [Exp.eval, h3 x hx, hw]; omega
    refine wp_seq (wp_set (wp_seq ?_))
    rw [e3]
    have k0 : ∀ y, y ≠ 3 → R.set v 3 (l x + v 1 * w) y = v y := fun y hy => by simp only [set, hy, ite_false]
    refine putRow_ok (m := m) (s := s) (e := e) (p := l x + v 1 * w) (k := v 1) (f := f (v 1)) rfl (by omega) (by omega) h31 h1
      (fun m'' hm i hi' => by
        have := hf m'' (R.set v 3 (l x + v 1 * w)) hm (fun y hy => (k0 y (by omega)).trans (h3 y hy)) (by rw [k0 1 (by decide)]; exact hi) i (hw ▸ hi')
        rw [k0 1 (by decide)] at this; rw [Nat.zero_add]; exact this) fun m'' g1 g2 g3 => wp_set ?_
    have e1 : R.set (R.set v 3 (l x + v 1 * w)) 1 (Exp.eval m'' (R.set v 3 (l x + v 1 * w)) (&1 ⊞ #1)) 1 = v 1 + 1 := by
      show (v 1 + 1) % 2 ^ 64 = _; omega
    refine ⟨g1, h2.trans (g2.mono (by omega) (by omega)), fun y hy => ?_, h4, ?_, ?_⟩
    · exact (show R.set (R.set v 3 _) 1 _ y = v y by simp only [set, show ¬ y = 1 by omega, show ¬ y = 3 by omega, ite_false]).trans (h3 y hy)
    · rw [e1]; exact hi
    · rw [e1]
      intro k hk j hj
      by_cases hkk : k = v 1
      · subst hkk; exact g3 j (Nat.zero_le _) (by omega)
      · have c : k * w + w ≤ v 1 * w := by have := Nat.mul_le_mul_right w (show k + 1 ≤ v 1 by omega); rwa [Nat.succ_mul] at this
        rw [g2.2 _ (by omega) (.inl (by omega))]
        exact h6 k (by omega) j hj
  · rintro m' v ⟨h1, h2, h3, h4, h5, h6⟩ hi
    have hi : ¬ v 1 < N := hi
    exact hQ m' v h1 h2 h3 h4 fun k hk => h6 k (by omega)

end Soulgem.R
