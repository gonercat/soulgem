module

public import Soulgem.Checker.Blocks.BlkEnd

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn}

omit [Stat B] [Need B] [Tabs B] in
theorem wp_same {i r r' k : Nat} {ek ea er : Exp} (hb : ∀ i, rd m .bs i = b i) (h1 : Off m l ([i]) ek k) (h2 : Off m l ([i]) ea r')
    (h3 : Off m l ([i]) er r) (hk : k < 2 ^ 32) (hr : r < 2 ^ 32) (hr' : r' < 2 ^ 32) {Q : Mem → Loc → Prop}
    (hQ : ∀ a, (∀ j < k, b (r' + j) = b (r + j)) → Q m (set l i a)) : wp P (fun _ => True) n (sameP i ek ea er) Q m l := by
  refine wp_upto (k := k) (fun j l' => ∃ a, l' = set l i a ∧ ∀ j' < j, b (r' + j') = b (r + j')) ⟨0, rfl, by simp⟩ (by omega) ?_ ?_ ?_
  · rintro j _ ⟨a, rfl, -⟩ _; exact h1 _ fun y hy => by simp only [List.mem_singleton] at hy; simp [set, hy]
  · rintro k' _ j hj _ ⟨a, rfl, h⟩ hi
    refine wp_need fun h4 => ⟨rfl, hi, j + 1, funext fun y => by simp only [set]; split <;> rfl, fun j' hj' => ?_⟩
    have hi : a = j := by simpa [set] using hi
    subst hi
    have o : ∀ y, y ∉ [i] → set l i a y = l y := fun y hy => by simp at hy; simp [set, hy]
    simp only [Cnd.holds, Exp.eval, h2 _ o, h3 _ o, set, ite_true, hb] at h4
    rw [show (r' + a) % 2 ^ 64 = r' + a by omega, show (r + a) % 2 ^ 64 = r + a by omega] at h4
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h' | rfl
    · exact h j' h'
    · exact h4
  · rintro _ ⟨a, rfl, h⟩ _; exact hQ a h

def PlaceCalls (B : Blocks Φ) [Stat B] [Need B] [Tabs B] (ps : List Name) (us : List RawLevel) (I : Nat) (b : Nat → Nat) (q : Nat) (T : Nat → Option Tree)
    (pl : Nat → List Tree → Nat → Nat → Mem → Ghost → Prop) (P : Fn → Stmt) (n : Nat) : Prop :=
  ∀ m G Γ K g r, In B ps us I b Γ.reverse m G → G.term = T → K < 2 ^ 32 → g < 2 ^ 32 → r < 2 ^ 32 →
    Runs P n .bplace ([K, g, Γ.length, r, q]) m fun m' x => x = Γ.length ∧ Ends B ps us I b m G Γ.reverse (pl r Γ K g) m'

def PlacedAt (b : Nat → Nat) (pl : Nat → Nat → Mem → Ghost → Prop) (k c i : Nat) (m : Mem) (G : Ghost) : Prop :=
  let f := b (b (c + 2) + i)
  b (b (c + 4) + k + i) = (if b f = 0 ∧ b (f + 4) = 0 then 0 else 1) ∧ (2 ≤ b (f + 4) → pl (b (f + 8)) (b (f + 5)) m G)

theorem wp_places {pl : Nat → List Tree → Nat → Nat → Mem → Ghost → Prop} (hpl : ∀ r Γ K g, Stays B (pl r Γ K g)) {q : Nat}
    {Γ : List Tree} (h : In B ps us I b Γ.reverse m G) (C : ∀ k < n, PlaceCalls B ps us I b q G.term pl P k) {c : Nat}
    (h4 : l 4 = Γ.length) (h5 : l 5 = q) (h9 : l 9 = c) (h10 : l 10 = b (c + 4)) (hc : c < 2 ^ 40) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', (∀ y < 11, l' y = l y) → Ends B ps us I b m G Γ.reverse
      (fun m' G' => ∀ i < b c, PlacedAt b (pl (b (c + 4)) Γ) Γ.length c i m' G') m' → Q m' l') :
    wp P (fun _ => True) n placesP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have hG : Γ.length < 2 ^ 24 := by
    obtain ⟨_, _, c, _⟩ := h.ctx
    have := c.lt; simp only [List.length_reverse, border] at this; omega
  refine wp_seq (wp_set (wp_rounds (i := 11) (N := b c) (As := fun _ => Γ.reverse) (V := fun l' => ∀ y < 11, l' y = l y)
    (C := fun i m' G' => PlacedAt b (pl (b (c + 4)) Γ) Γ.length c i m' G')
    (fun i => by intro _ _ _ _ _ _ hI X h; exact ⟨h.1, fun k => hpl _ _ _ _ hI X (h.2 k)⟩) h (by simp [set, Exp.eval])
    (fun y hy => by have : y ≠ 11 := by omega
                    simp [set, this]) ?_ ?_ ?_))
  · intro m' G' l' j h' hV hj _
    simp [Cnd.holds, Exp.eval, hj, hV 9 (by decide), h9, h'.bs]
  · intro k hk m₁ G₁ l₁ j hj h' T₁ hV hi
    have a4 := hV 4 (by decide); have a5 := hV 5 (by decide); have a9 := hV 9 (by decide); have a10 := hV 10 (by decide)
    rw [h4] at a4; rw [h5] at a5; rw [h9] at a9; rw [h10] at a10
    have c0 := b32 c; have c2 := b32 (c + 2); have c4 := b32 (c + 4)
    have cf := b32 (b (c + 2) + j)
    have e1 : (c + 2) % 2 ^ 64 = c + 2 := by omega
    have e2 : (b (c + 2) + j) % 2 ^ 64 = b (c + 2) + j := by omega
    have e3 : (b (b (c + 2) + j) + 4) % 2 ^ 64 = b (b (c + 2) + j) + 4 := by omega
    have e4 : ((b (c + 4) + Γ.length) % 2 ^ 64 + j) % 2 ^ 64 = b (c + 4) + Γ.length + j := by omega
    refine wp_seq (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_)))))
    refine wp_mono (Q' := fun m' l' => m' = m₁ ∧ l' = set (set l₁ 12 (b (b (c + 2) + j))) 13 (b (b (b (c + 2) + j) + 4)) ∧
      b (b (c + 4) + Γ.length + j) = (if b (b (b (c + 2) + j)) = 0 ∧ b (b (b (c + 2) + j) + 4) = 0 then 0 else 1)) ?_ ?_
    · refine wp_ite (fun h6 => wp_need fun h7 => ⟨rfl, ?_, ?_⟩) fun h6 => wp_need fun h7 => ⟨rfl, ?_, ?_⟩ <;>
        simp only [Cnd.holds, Exp.eval, set, a9, hi, h'.bs, e1, e2, e3, a4, a10, e4, Nat.reduceEqDiff, ite_true, ite_false] at h6 h7 ⊢
      · rw [if_pos h6]; exact h7
      · rw [if_neg h6]; exact h7
    · rintro m₀ l₂ ⟨e0, rfl, h6⟩
      have e0 := e0.symm
      subst e0
      have fin : ∀ {m' v}, Ends B ps us I b m₁ G₁ Γ.reverse (fun m' G' => 2 ≤ b (b (b (c + 2) + j) + 4) →
            pl (b (c + 4)) Γ (b (b (b (c + 2) + j) + 8)) (b (b (b (c + 2) + j) + 5)) m' G') m' →
          wp P (fun _ => True) k (11 ≔ &11 ⊞ #1) (fun m' l' => Ends B ps us I b m₁ G₁ Γ.reverse
            (PlacedAt b (pl (b (c + 4)) Γ) Γ.length c j) m' ∧ (∀ y < 11, l' y = l y) ∧ l' 11 = j + 1) m'
            (set (set (set l₁ 12 (b (b (c + 2) + j))) 13 (b (b (b (c + 2) + j) + 4))) 13 v) := by
        rintro m' v ⟨G', X, h7, h8⟩
        refine wp_set ⟨⟨G', X, h7, h6, h8⟩, fun y hy => ?_, ?_⟩
        · have : y ≠ 11 ∧ y ≠ 12 ∧ y ≠ 13 := by omega
          simp [set, this, hV y hy]
        · simp only [set, Exp.eval, hi, Nat.reduceEqDiff, ite_true, ite_false]; omega
      refine wp_when (fun h7 => ?_) fun h7 => ?_
      · refine call_of (R := fun m' x => x = Γ.length ∧ Ends B ps us I b m₁ G₁ Γ.reverse
          (pl (b (c + 4)) Γ (b (b (b (c + 2) + j) + 8)) (b (b (b (c + 2) + j) + 5))) m') (fun i hi' => ?_) ?_
        · have := C i (by omega) m₁ G₁ Γ (b (b (b (c + 2) + j) + 8)) (b (b (b (c + 2) + j) + 5)) (b (c + 4)) h' T₁ (b32 _) (b32 _) (b32 _)
          simp only [List.map_cons, List.map_nil, Exp.eval, set, h'.bs, a4, a5, a10, Nat.reduceEqDiff, ite_true, ite_false]
          rwa [show (b (b (c + 2) + j) + 8) % 2 ^ 64 = b (b (c + 2) + j) + 8 by omega, show (b (b (c + 2) + j) + 5) % 2 ^ 64 = b (b (c + 2) + j) + 5 by omega]
        · rintro m' x ⟨-, G', X, h8, h9⟩
          exact fin ⟨G', X, h8, fun _ => h9⟩
      · have := fin (v := b (b (b (c + 2) + j) + 4)) ⟨G₁, SI.refl h'.inv _ _, h', fun h8 => absurd h7 (by simp [Cnd.holds, Exp.eval, set, h8])⟩
        rwa [show set (set (set l₁ 12 (b (b (c + 2) + j))) 13 (b (b (b (c + 2) + j) + 4))) 13 (b (b (b (c + 2) + j) + 4)) =
          set (set l₁ 12 (b (b (c + 2) + j))) 13 (b (b (b (c + 2) + j) + 4)) from funext fun y => by simp only [set]; split <;> rfl] at this
  · intro m' l' E hV _
    exact hQ m' l' hV E

def fieldsAt (T : Nat → Option Tree) (b : Nat → Nat) (c : Nat) : List Tree := (teleAt T b (b (c + 1)) (b c)).map Prod.fst

theorem fieldsAt_length {T : Nat → Option Tree} {c : Nat} : (fieldsAt T b c).length = b c := by simp [fieldsAt, teleAt_length]

theorem wp_forms (N : Naming) [CmpHost N B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
    (hP : P .bstep = bstepP) (hF : P .bform = bformP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) {Γ : List Tree} {q c : Nat}
    (h : In B ps us I b (Γ ++ fieldsAt G.term b c).reverse m G) (h4 : l 4 = Γ.length) (h5 : l 5 = q) (h9 : l 9 = c) (h10 : l 10 = b (c + 4))
    (h13 : l 13 = Γ.length + b c) (hc : c < 2 ^ 40) (hq : q < 2 ^ 32) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', (∀ y < 11, l' y = l y) → Ends B ps us I b m G Γ.reverse (fun m' G' => ∀ i < b c,
      FormSays B ps us I G.term b q (fun _ _ => True) Γ.length (b (c + 4)) (b (b (c + 2) + i)) (Γ ++ (fieldsAt G.term b c).take i)
        (tmAt G.term (b (b (c + 1) + 2 * i))) m' G') m' → Q m' l') :
    wp P (fun _ => True) n formsP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have hG : Γ.length + b c < 2 ^ 24 := by
    obtain ⟨_, _, c, _⟩ := h.ctx
    have := c.lt; simp only [List.length_reverse, List.length_append, fieldsAt_length, border] at this; omega
  have hlen : ∀ i ≤ b c, (Γ ++ (fieldsAt G.term b c).take i).length = Γ.length + i := fun i hi => by
    rw [List.length_append, List.length_take, fieldsAt_length, Nat.min_eq_left hi]
  have c0 := b32 c; have c1 := b32 (c + 1); have c2 := b32 (c + 2)
  refine wp_seq (wp_set (wp_rounds (b := b) (ps := ps) (us := us) (I := I) (G := G) (i := 11) (N := b c) (As := fun j => (Γ ++ (fieldsAt G.term b c).take (b c - j)).reverse)
    (V := fun l' => (∀ y < 11, l' y = l y) ∧ l' 13 = Γ.length + (b c - l' 11))
    (C := fun j m' G' => FormSays B ps us I G.term b q (fun _ _ => True) Γ.length (b (c + 4)) (b (b (c + 2) + (b c - 1 - j)))
      (Γ ++ (fieldsAt G.term b c).take (b c - 1 - j)) (tmAt G.term (b (b (c + 1) + 2 * (b c - 1 - j)))) m' G')
    (fun j => FormSays.stays _ _ _ _ _ _ _ _) ?_ (by simp [set, Exp.eval]) ⟨fun y hy => ?_, by simp [set, Exp.eval, h13]⟩ ?_ ?_ ?_))
  · rwa [Nat.sub_zero, List.take_of_length_le (by rw [fieldsAt_length])]
  · have : y ≠ 11 := by omega
    simp [set, this]
  · intro m' G' l' j h' hV hj _
    simp [Cnd.holds, Exp.eval, hj, hV.1 9 (by decide), h9, h'.bs]
  · intro k hk m₁ G₁ l₁ j hj h' T₁ ⟨hV, a13⟩ hi
    have a4 := hV 4 (by decide); have a5 := hV 5 (by decide); have a9 := hV 9 (by decide); have a10 := hV 10 (by decide)
    rw [h4] at a4; rw [h5] at a5; rw [h9] at a9; rw [h10] at a10; rw [hi] at a13
    obtain ⟨i, hij⟩ : ∃ i, i = b c - 1 - j := ⟨_, rfl⟩
    have hij' : b c - j = i + 1 := by omega
    have e0 : (b c + 2 ^ 64 - 1) % 2 ^ 64 = b c - 1 := by omega
    have e1 : (b c - 1 + 2 ^ 64 - j) % 2 ^ 64 = i := by omega
    have eq0 : Γ ++ (fieldsAt G.term b c).take (i + 1) = (Γ ++ (fieldsAt G.term b c).take i) ++ ((fieldsAt G.term b c).take (i + 1)).drop i := by
      rw [List.append_assoc]
      refine congrArg (Γ ++ ·) ?_
      conv => lhs; rw [← List.take_append_drop i ((fieldsAt G.term b c).take (i + 1)), List.take_take, Nat.min_eq_left (Nat.le_succ i)]
    rw [hij'] at h' a13
    refine wp_seq (wp_seq (wp_set (wp_seq (wp_back T (fun i hi => C i (by omega)) hO hP hb hbS (Γ := Γ ++ (fieldsAt G.term b c).take i) (by rw [← eq0]; exact h') ?_ ?_
      fun m₂ E => ?_))))
    · rw [← eq0, hlen _ (by omega)]; simp [Exp.eval, set, a13]
    · rw [hlen _ (by omega)]
      simp only [Exp.eval, set, a4, a9, hi, h'.bs, e0, e1, Nat.reduceEqDiff, ite_true, ite_false]; omega
    obtain ⟨G₂, S₂, i₂, -⟩ := E
    have T₂ := S₂.step.grow.ghost.term.trans T₁
    have ci := b32 (b (c + 2) + i); have cj := b32 (b (c + 1) + 2 * i)
    refine call_of (R := fun m' x => x = (Γ ++ (fieldsAt G.term b c).take i).length ∧ Ends B ps us I b m₂ G₂ (Γ ++ (fieldsAt G.term b c).take i).reverse
      (FormSays B ps us I G.term b q (fun _ _ => True) Γ.length (b (c + 4)) (b (b (c + 2) + i)) (Γ ++ (fieldsAt G.term b c).take i)
        (tmAt G.term (b (b (c + 1) + 2 * i)))) m') (fun i' hi' => ?_) ?_
    · simp only [List.map_cons, List.map_nil, Exp.eval, set, i₂.bs, a4, a5, a9, a10, hi, h'.bs, e0, e1, Nat.reduceEqDiff, ite_true, ite_false]
      rw [show (c + 2) % 2 ^ 64 = c + 2 by omega, show (c + 1) % 2 ^ 64 = c + 1 by omega, show (b (c + 2) + i) % 2 ^ 64 = b (c + 2) + i by omega,
        show (b (c + 1) + i * 2 ^ 1 % 2 ^ 64) % 2 ^ 64 = b (c + 1) + 2 * i by omega]
      unfold Runs
      rw [hF]
      have := wp_form (n := i') (l := args ([b (b (c + 2) + i), b (b (c + 1) + 2 * i), (Γ ++ (fieldsAt G.term b c).take i).length, 0, b (c + 4), q, Γ.length]))
        (f := b (b (c + 2) + i)) (t := b (b (c + 1) + 2 * i)) (r := b (c + 4)) (q := q) (w := Γ.length) N T
        (fun k' hk' => C k' (by omega : k' < n)) hO hP hb hbS i₂ rfl rfl rfl rfl rfl rfl (by rw [hlen _ (by omega)]; omega) ci (b32 _) hq
      rwa [T₂] at this
    · rintro m₃ x ⟨rfl, G₃, S₃, i₃, h6⟩
      refine wp_set ⟨⟨G₃, S₂.trans S₃ (Nat.le_refl _) (Nat.le_refl _), ?_, by rw [← hij]; exact h6⟩, ⟨fun y hy => ?_, ?_⟩, ?_⟩
      · rw [show b c - (j + 1) = i by omega]; exact i₃
      · have : y ≠ 11 ∧ y ≠ 12 ∧ y ≠ 13 := by omega
        simp [set, this, hV y hy]
      · rw [hlen _ (by omega)]
        simp only [set, Exp.eval, hi, Nat.reduceEqDiff, ite_true, ite_false]; omega
      · simp only [set, Exp.eval, hi, Nat.reduceEqDiff, ite_true, ite_false]; omega
  · intro m' l' ⟨G', X, h6, h7⟩ hV _
    refine hQ m' l' hV.1 ⟨G', X, by simpa using h6, fun i hi => ?_⟩
    have := h7 (b c - 1 - i) (by omega)
    rwa [show b c - 1 - (b c - 1 - i) = i by omega] at this

theorem EndSays.place {T : Nat → Option Tree} {p p' : Nat → Nat → Prop} {q w k r f : Nat} (h : EndSays T b q p w k r f)
    (h' : 2 ≤ b (f + 4) → p' (b (f + 8)) (b (f + 5))) : EndSays T b q p' w k r f := by
  unfold EndSays at *
  generalize b (f + 4) = x at *
  match x with
  | 0 => exact h
  | 1 => exact h
  | x + 2 => exact ⟨h.1, h' (by omega)⟩

theorem wp_ctor (N : Naming) [CmpHost N B] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (hO : Spares P outer own (8 :: 9 :: Stat.gls B))
    (hP : P .bstep = bstepP) (hF : P .bform = bformP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S)
    {pl : Nat → List Tree → Nat → Nat → Mem → Ghost → Prop} (hpl : ∀ r Γ K g, Stays B (pl r Γ K g)) {Γ : List Tree} {q c nt s p r u : Nat}
    (D : ∀ k < n, PlaceCalls B ps us I b q G.term pl P k)
    (h : In B ps us I b Γ.reverse m G) (h0 : l 0 = nt) (h2 : l 2 = r) (h3 : l 3 = u) (h4 : l 4 = Γ.length) (h5 : l 5 = q) (h6 : l 6 = s) (h8 : l 8 = p)
    (h9 : l 9 = c) (hs : s < nt) (hnt : nt < 2 ^ 32) (hc : c < 2 ^ 40) (hp : p < 2 ^ 40) (hq : q < 2 ^ 32) (hr : r < 2 ^ 32) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', (∀ y < 10, l' y = l y) → Ends B ps us I b m G Γ.reverse (fun m' G' =>
      CtorSays B ps us I G.term b q (fun K g => pl (b (c + 4)) Γ K g m' G') nt s (b (p + 1)) r u c Γ m' G') m' → Q m' l') :
    wp P (fun _ => True) n ctorP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h.bs i ▸ rd_lt m .bs i
  have hG : Γ.length < 2 ^ 24 := by
    obtain ⟨_, _, c, _⟩ := h.ctx
    have := c.lt; simp only [List.length_reverse, border] at this; omega
  have c0 := b32 c; have c1 := b32 (c + 1); have c2 := b32 (c + 2); have c4 := b32 (c + 4); have p1 := b32 (p + 1)
  have cc : ∀ i < 16, (c + i) % 2 ^ 64 = c + i := fun i hi => by omega
  refine wp_seq (wp_set (wp_seq (wp_same (k := Γ.length) (r := r) (r' := b (c + 4)) h.bs ?_ ?_ ?_ (by omega) hr c4 fun a1 hsame => wp_seq ?_)))
  · intro l' h'; simp [Exp.eval, h' 4 (by decide), set, h4]
  · intro l' h'; simp [Exp.eval, h' 10 (by decide), set, h9, cc, h.bs]
  · intro l' h'; simp [Exp.eval, h' 2 (by decide), set, h2]
  refine wp_places hpl (Γ := Γ) (q := q) (c := c) h D (by simp [set, h4]) (by simp [set, h5]) (by simp [set, h9])
    (by simp [set, Exp.eval, h9, cc, h.bs]) hc fun m₁ l₁ V₁ E₁ => ?_
  have V₁ : l₁ 10 = b (c + 4) ∧ ∀ y < 10, l₁ y = l y := by
    refine ⟨by rw [V₁ 10 (by decide)]; simp [set, Exp.eval, h9, cc, h.bs], fun y hy => ?_⟩
    rw [V₁ y (by omega)]
    have : y ≠ 10 ∧ y ≠ 11 := by omega
    simp [set, this]
  obtain ⟨a10, V₁⟩ := V₁
  obtain ⟨G₁, S₁, i₁, C₁⟩ := E₁
  have T₁ := S₁.step.grow.ghost.term
  have a0 := V₁ 0 (by decide); have a3 := V₁ 3 (by decide); have a4 := V₁ 4 (by decide); have a5 := V₁ 5 (by decide)
  have a6 := V₁ 6 (by decide); have a8 := V₁ 8 (by decide); have a9 := V₁ 9 (by decide)
  rw [h0] at a0; rw [h3] at a3; rw [h4] at a4; rw [h5] at a5; rw [h6] at a6; rw [h8] at a8; rw [h9] at a9
  refine wp_seq (wp_set (wp_seq (wp_tele T C hO hP hb hbS i₁ (q := b (c + 1)) (k := b c) (u := u) (by decide) (by decide) (by decide) (by simp [set, Exp.eval, a4])
    ?_ ?_ ?_ (by omega) fun m₂ x y E₂ => ?_)))
  · intro m' hb' x y z; simp [Exp.eval, set, a9, cc, hb']
  · intro m' hb' x y z; simp [Exp.eval, set, a9, hb']
  · intro m' _ x y z; simp [Exp.eval, set, a3]
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = set (set (set (set l₁ 13 (Exp.eval m₁ l₁ &4)) 11 x) 12 y) 13 (Γ.length + b c) := ⟨_, rfl⟩
  rw [← hl₂]
  have V₂ : ∀ y < 11, l₂ y = l₁ y := fun y hy => by
    have : y ≠ 11 ∧ y ≠ 12 ∧ y ≠ 13 := by omega
    simp [hl₂, set, this]
  have b13 : l₂ 13 = Γ.length + b c := by simp [hl₂, set]
  clear hl₂
  have b8 : l₂ 8 = p := (V₂ 8 (by decide)).trans a8
  have b9 : l₂ 9 = c := (V₂ 9 (by decide)).trans a9
  obtain ⟨G₂, S₂, i₂, C₂⟩ := E₂
  have T₂ := S₂.step.grow.ghost.term.trans T₁
  rw [T₁] at i₂ C₂
  have i₂ : In B ps us I b (Γ ++ fieldsAt G.term b c).reverse m₂ G₂ := i₂
  have hG' : Γ.length + b c < 2 ^ 24 := by
    obtain ⟨_, _, c, _⟩ := i₂.ctx
    have := c.lt; simp only [List.length_reverse, List.length_append, fieldsAt_length, border] at this; omega
  refine wp_seq (wp_bstep T C hO hP hb hbS i₂ (by simp [Exp.eval, b13, fieldsAt_length, Nat.add_comm]) fun m₃ As' fs hd E₃ => wp_seq (wp_need fun hu => ?_))
  simp only [Exp.eval, b9, cc 3 (by decide), cc 8 (by decide), i₂.bs, T₂] at hd
  obtain ⟨A, v, gs, t1, t2, t3, rfl, rfl⟩ : ∃ A v gs, G.term (b (c + 3)) = some A ∧ Lies A (Γ ++ fieldsAt G.term b c).reverse.length ∧
      G.term (b (c + 8)) = some (.sort v) ∧ As' = (Γ ++ fieldsAt G.term b c).reverse ∧ fs = .sort (Γ ++ fieldsAt G.term b c).reverse A v :: gs := by
    cases hd with
    | sort t1 t2 t3 => exact ⟨_, _, _, t1, t2, t3, rfl, rfl⟩
    | eq _ _ _ _ _ h => omega
  obtain ⟨G₃, S₃, i₃, C₃⟩ := E₃
  have T₃ := S₃.step.grow.ghost.term.trans T₂
  have hres : SortedAt B ps us I (Γ ++ fieldsAt G.term b c) (tmAt G.term (b (c + 3))) (lvAt G.term (b (c + 8))) m₃ G₃ := by
    have h7 := C₃ _ List.mem_cons_self
    rw [show tmAt G.term (b (c + 3)) = A by simp [tmAt, t1], show lvAt G.term (b (c + 8)) = v by simp [lvAt, t3]]
    exact ⟨by rwa [List.length_reverse] at t2, fun o => by simpa [Found1.Holds] using h7.1 o, h7.2 _ (by simp [Found1.terms])⟩
  have hlen : (Γ ++ fieldsAt G.term b c).reverse.length = Γ.length + b c := by
    rw [List.length_reverse, List.length_append, fieldsAt_length]
  rw [hlen] at hu ⊢
  simp only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_false, V₂ 3 (by decide), a3, b9, cc 8 (by decide), i₃.bs] at hu
  have W : ∀ {l' : Loc}, (∀ y, y ∉ [12, 11, 14, 15] → l' y = set (set l₂ 13 (Γ.length + b c)) 12 (b (c + 3)) y) → l' 13 = Γ.length + b c ∧
      ∀ y < 11, l' y = l₁ y := fun h => by
    refine ⟨by rw [h 13 (by decide)]; simp [set], fun y hy => ?_⟩
    have : y ≠ 11 ∧ y ≠ 12 ∧ y ≠ 13 ∧ y ≠ 14 ∧ y ≠ 15 := by omega
    rw [h y (by simp [this])]
    simp [set, this, V₂ y hy]
  refine wp_seq (wp_set (wp_seq ?_))
  rw [show Exp.eval m₃ (set l₂ 13 (Γ.length + b c)) (at' (&9) 3) = b (c + 3) by simp [Exp.eval, set, b9, cc, i₃.bs]]
  refine wp_peel N i₃.inv (u := A) (k := b (p + 1)) (d := Γ.length + b c) (kd := Γ.length + b c) (r := b (c + 4)) (by simp [set, T₃, t1]) (by decide)
    ?_ ?_ ?_ ?_ (by omega) (Nat.le_refl _) (by omega) (by omega) fun l₄ h xs h1 h2 h3 h4' h5' => ?_
  · intro l' h
    simp only [Exp.eval, (W h).2 8 (by decide), a8, i₃.bs]; rw [show (p + 1) % 2 ^ 64 = p + 1 by omega]
  · intro l' h; simp [Exp.eval, (W h).1]
  · intro l' h; simp [Exp.eval, (W h).1]
  · intro l' h; simp [Exp.eval, (W h).2 10 (by decide), a10]
  obtain ⟨d13, V₄⟩ := W h1
  refine wp_seq (wp_set (wp_seq (wp_need fun ⟨h6', h7'⟩ => ?_)))
  simp only [Cnd.holds, Exp.eval, idxE, set, Nat.reduceEqDiff, ite_true, ite_false, V₄ 0 (by decide), V₄ 6 (by decide), V₄ 9 (by decide), a0, a6, a9, i₃.bs] at h6' h7'
  have htop : h = .bvar (b c + (nt - 1 - s)) := by
    have hv := (i₃.inv.terms _ _ h2).node
    cases hv <;> first | omega | skip
    exact congrArg Tree.bvar (Eq.trans (by unfold idxOf; omega) (h7'.trans (by omega)))
  refine wp_forms N T C hO hP hF hb hbS (q := q) (c := c) (by rw [T₃]; exact i₃) (by simp [set, V₄, a4]) (by simp [set, V₄, a5]) (by simp [set, V₄, a9])
    (by simp [set, V₄, a10]) (by simp [set, d13]) hc hq fun m₅ l₅ V₅ E₅ => ?_
  obtain ⟨G₅, S₅, i₅, C₅⟩ := E₅
  rw [T₃] at C₅
  have S₁₂ := S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _)
  refine hQ m₅ l₅ (fun y hy => ?_) ⟨G₅, (S₁₂.trans S₃ (Nat.le_refl _) (Nat.le_refl _)).trans S₅ (Nat.le_refl _) (Nat.le_refl _), i₅, ?_⟩
  · rw [V₅ y (by omega)]
    have : y ≠ 14 := by omega
    simp [set, this, V₄ y (by omega), V₁ y hy]
  have hA : tmAt G.term (b (c + 3)) = A := by simp [tmAt, t1]
  have hargs : argsOf (b (p + 1)) A = xs := by rw [h3, ← h4']; exact argsOf_apps xs h
  refine
    { outer := hsame
      inner := fun i hi => (C₁ i hi).1
      tele := TeleOk.stays _ _ _ _ i₃.inv S₅ (TeleOk.stays _ _ _ _ i₂.inv S₃ C₂)
      result := SortedAt.stays _ _ _ i₃.inv S₅ hres
      level := fun h => hu.resolve_left h
      target := ⟨?_, ?_, fun a ha j hj hcj => ?_⟩
      forms := fun i hi => ⟨(C₅ i hi).pis, (C₅ i hi).last, (C₅ i hi).kind.place fun h => ?_⟩ }
  · rw [hA, hargs, h3, htop]
  · rw [hA, hargs, h4']
  · rw [hA, hargs] at ha
    exact h5' a ha j hj (by rwa [i₃.bs])
  · exact hpl _ _ _ _ i₃.inv S₅ (hpl _ _ _ _ i₂.inv S₃ (hpl _ _ _ _ i₁.inv S₂ ((C₁ i hi).2 h)))

end Soulgem.R.Blk
