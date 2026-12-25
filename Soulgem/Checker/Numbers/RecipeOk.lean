module

public import Soulgem.Checker.Numbers.Recipe

/-! What an operation on long numbers leaves is a new number, or the digits of an old one. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {X : Fn → Stmt} {n : Nat} {m m₁ m' : Mem} {G G₁ : Ghost}
variable {Q : Mem → Loc → Prop} {l : Loc}

/-- `r` is a new number `k`. -/
def NumPost (B : Blocks Φ) [Tabs B] (m : Mem) (G : Ghost) (k : Nat) (m' : Mem) (r : Nat) : Prop :=
  ∃ G', (∀ F, Step m G B m' G' F) ∧ IsNum m' G' r k

def DigSpec (B : Blocks Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G v k, Inv m G B → IsNum m G v k →
  Runs P n .dig [v] m fun m' _ => ∃ G', ∀ F, Step m G B m' G' F

/-- A new number for `v = 0`; else the digits of `v`, which was made like this. -/
def RecipeSpec (B : Blocks Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G a b c x y w o v, Inv m G B →
  IsNum m G a x → IsNum m G b y → IsNum m G c w → o < 2 ^ 32 → (v ≠ 0 → IsNum m G v (opval o x y w)) →
  Runs P n .recipe [a, b, c, o, v] m fun m' r => ∃ G', (∀ F, Step m G B m' G' F) ∧ (v = 0 → IsNum m' G' r (opval o x y w))

/-- `x * y + w`, or a refusal. -/
def MacSpec (B : Blocks Φ) [Tabs B] (P : Fn → Stmt) (n : Nat) : Prop := ∀ m G a b c x y w, Inv m G B →
  IsNum m G a x → IsNum m G b y → IsNum m G c w → Runs P n .mac [a, b, c] m (NumPost B m G (x * y + w))

/-! ### Digits that stand -/

section
variable (hp : X .place = placeP) (S : ∀ F, Step m G B m₁ G₁ F)
include hp S

theorem wp_letGo {v : Nat} (hQ : ∀ m₂ l', (∀ F, Step m G B m₂ G₁ F) → Grow m₁ G₁ m₂ G₁ → (∀ y, y ≠ 20 → l' y = l y) → Q m₂ l') :
    wp (prog X) (fun _ => True) n (letGo v) Q m₁ l :=
  wp_when (fun _ => wp_room (by rw [show prog X .place = placeP from hp]; exact place_only) S fun m₃ _ S₃ K₃ =>
    hQ m₃ _ S₃ K₃ fun y h => by simp only [set, h, ite_false]) fun _ => hQ _ _ S (.refl _ _) fun _ _ => rfl

theorem wp_hold (hd : ∀ j < n, DigSpec B (prog X) j) {v x : Nat} (hx : IsNum m₁ G₁ (l v) x) (hv : v ≠ 20)
    (hQ : ∀ m₂ G₂ l', (∀ F, Step m G B m₂ G₂ F) → Grow m₁ G₁ m₂ G₂ → (∀ y, y ≠ 20 → l' y = l y) → Q m₂ l') :
    wp (prog X) (fun _ => True) n (hold v) Q m₁ l := by
  refine wp_when (fun _ => wp_seq (call_of (R := fun m₂ _ => ∃ G₂, ∀ F, Step m₁ G₁ B m₂ G₂ F) (fun j hj => hd j hj _ _ _ _ (S 0).inv hx) fun m₂ r ⟨G₂, S₂⟩ => ?_))
    fun _ => hQ _ _ _ S (.refl _ _) fun _ _ => rfl
  refine wp_room (by rw [show prog X .place = placeP from hp]; exact place_only) (fun F => (S F).trans (S₂ F) (Nat.le_refl _)) fun m₃ _ S₃ K₃ => ?_
  exact hQ m₃ _ _ S₃ ((S₂ 0).grow.trans K₃) fun y h => by simp only [set, h, ite_false]

end

theorem wp_both (hp : X .place = placeP) (hd : ∀ j < n, DigSpec B (prog X) j) (S : ∀ F, Step m G B m₁ G₁ F) {x y : Nat}
    (hx : IsNum m₁ G₁ (l 0) x) (hy : IsNum m₁ G₁ (l 1) y)
    (hQ : ∀ m₂ G₂ l', (∀ F, Step m G B m₂ G₂ F) → Grow m₁ G₁ m₂ G₂ → (∀ y, y ≠ 20 → l' y = l y) → Q m₂ l') :
    wp (prog X) (fun _ => True) n both Q m₁ l := by
  refine wp_seq (wp_hold hp S hd hx (by decide) fun m₂ G₂ l₂ S₂ K₂ f₂ => ?_)
  refine wp_seq (wp_hold hp S₂ hd (v := 1) (x := y) (by rw [f₂ 1 (by decide)]; exact hy.grow K₂) (by decide) fun m₃ G₃ l₃ S₃ K₃ f₃ => ?_)
  refine wp_seq (wp_letGo hp S₃ fun m₄ l₄ S₄ K₄ f₄ => wp_letGo hp S₄ fun m₅ l₅ S₅ K₅ f₅ => ?_)
  exact hQ _ _ _ S₅ (((K₂.trans K₃).trans K₄).trans K₅) fun y h => (f₅ y h).trans ((f₄ y h).trans ((f₃ y h).trans (f₂ y h)))

theorem opval_swap (x y w : Nat) : opval 5 x y w = opval 5 y x w := by simp only [opval, ite_true, Nat.mul_comm]

theorem wp_ready (hp : X .place = placeP) (hf : X .fewer = fewerP) (hd : ∀ j < n, DigSpec B (prog X) j) (hI : Inv m G B)
    {x y w o : Nat} (hx : IsNum m G (l 0) x) (hy : IsNum m G (l 1) y) (hw : IsNum m G (l 2) w) (ho : l 18 = o)
    (hQ : ∀ m₂ G₂ l' x' y', (∀ F, Step m G B m₂ G₂ F) → IsNum m₂ G₂ (l' 0) x' → IsNum m₂ G₂ (l' 1) y' →
      IsNum m₂ G₂ (l' 2) w → opval o x' y' w = opval o x y w → l' 18 = o → l' 19 = l 19 →
      (l' 21 < 1024 → rd m₂ .av (ownerOf (l' 21)) = 0) → Q m₂ l') :
    wp (prog X) (fun _ => True) n recipeP.ready Q m l := by
  refine wp_seq (wp_hold hp (fun F => .refl hI F) hd hx (by decide) fun m₁ G₁ l₁ S₁ K₁ f₁ => ?_)
  refine wp_seq (wp_hold hp S₁ hd (v := 1) (x := y) (by rw [f₁ 1 (by decide)]; exact hy.grow K₁) (by decide) fun m₂ G₂ l₂ S₂ K₂ f₂ => ?_)
  refine wp_seq (wp_hold hp S₂ hd (v := 2) (x := w) (by rw [f₂ 2 (by decide), f₁ 2 (by decide)]; exact (hw.grow K₁).grow K₂) (by decide)
    fun m₃ G₃ l₃ S₃ K₃ f₃ => ?_)
  have f : ∀ y, y ≠ 20 → l₃ y = l y := fun y h => (f₃ y h).trans ((f₂ y h).trans (f₁ y h))
  have K := (S₃ 0).grow
  refine wp_seq (wp_mono (Q' := fun m₄ l₄ => ∃ x' y', (∀ F, Step m G B m₄ G₃ F) ∧ IsNum m₄ G₃ (l₄ 0) x' ∧ IsNum m₄ G₃ (l₄ 1) y' ∧
    IsNum m₄ G₃ (l₄ 2) w ∧ opval o x' y' w = opval o x y w ∧ l₄ 18 = o ∧ l₄ 19 = l 19) ?_ ?_)
  · refine wp_when (fun h5 => wp_seq (wp_room (by rw [show prog X .fewer = fewerP from hf]; exact fewer_only) S₃ fun m₄ k S₄ K₄ => ?_)) fun _ => ?_
    · have h5 : l₃ 18 = 5 := h5
      rw [f 18 (by decide), ho] at h5
      subst h5
      have K := K.trans K₄
      refine wp_when (fun _ => wp_seq (wp_set (wp_seq (wp_set (wp_set ?_))))) fun _ => ?_ <;> evloc [f 0 (by decide), f 1 (by decide)]
      · refine ⟨y, x, S₄, hy.grow K, hx.grow K, ?_, opval_swap .., ?_, ?_⟩ <;> evloc [f 2 (by decide), f 18 (by decide), f 19 (by decide)]
        · exact hw.grow K
        · exact ho
      · refine ⟨x, y, S₄, ?_, ?_, ?_, rfl, ?_, ?_⟩ <;> first | rw [f 2 (by decide)] | rw [f 18 (by decide)] | rw [f 19 (by decide)] | skip
        · exact hx.grow K
        · exact hy.grow K
        · exact hw.grow K
        · exact ho
    · refine ⟨x, y, S₃, ?_, ?_, ?_, rfl, ?_, f 19 (by decide)⟩
      · rw [f 0 (by decide)]; exact hx.grow K
      · rw [f 1 (by decide)]; exact hy.grow K
      · rw [f 2 (by decide)]; exact hw.grow K
      · rw [f 18 (by decide)]; exact ho
  rintro m₄ l₄ ⟨x', y', S₄, hx', hy', hw', e, e18, e19⟩
  refine wp_seq (wp_room (by rw [show prog X .place = placeP from hp]; exact place_only) S₄ fun m₅ s S₅ K₅ => ?_)
  refine wp_seq (wp_letGo hp S₅ fun m₆ l₆ S₆ K₆ f₆ => wp_seq (wp_letGo hp S₆ fun m₇ l₇ S₇ K₇ f₇ => wp_seq (wp_letGo hp S₇ fun m₈ l₈ S₈ K₈ f₈ =>
    wp_seq (wp_set (wp_seq (wp_set ?_))))))
  have g : ∀ y, y ≠ 20 → y ≠ 21 → l₈ y = l₄ y := fun y h h' => by
    rw [f₈ y h, f₇ y h, f₆ y h]; simp only [set, h', ite_false]
  have K' := ((K₅.trans K₆).trans K₇).trans K₈
  have h0 := hx'.grow K'; have h1 := hy'.grow K'; have h2 := hw'.grow K'
  rw [← g 0 (by decide) (by decide)] at h0; rw [← g 1 (by decide) (by decide)] at h1; rw [← g 2 (by decide) (by decide)] at h2
  rw [← g 18 (by decide) (by decide)] at e18; rw [← g 19 (by decide) (by decide)] at e19
  refine wp_when (fun hs => wp_store ?_) fun hs => ?_
  · evloc at hs ⊢
    generalize hs' : l₈ 21 % 2 ^ 11 = s at hs ⊢
    have eo : ((15 * 2 ^ 28 + 2 ^ 27) + s) % 2 ^ 64 = ownerOf s := by unfold ownerOf; omega
    rw [eo]
    have hn := (S₈ 0).inv.nav
    have q : ∀ c i, c ≠ .av ∨ i % 2 ^ 32 ≠ ownerOf s → rd (wr m₈ .av (ownerOf s) 0) c i = rd m₈ c i := fun c i h => by
      rw [rd_wr, ite_eq_right]; rintro ⟨rfl, h'⟩
      exact h.elim (· rfl) fun h => h (by unfold ownerOf at h' ⊢; omega)
    have own : rd (wr m₈ .av (ownerOf s) 0) .av (ownerOf s) = 0 := by rw [rd_wr_same]; decide
    have S₉ := free_step (S₈ 0).inv (m' := wr m₈ .av (ownerOf s) 0) ⟨fun c i h _ _ => q c i (by
        by_cases hc : c = .av
        · exact .inr (by have := h hc; unfold ownerOf; omega)
        · exact .inl hc), fun s' hs' => by
          by_cases e : s' = s
          · subst e; exact .inl own
          · exact .inr (.inr ⟨q _ _ (.inr (by unfold ownerOf; omega)), fun i hi => q _ _ (.inr (by unfold ownerOf placeOf; omega))⟩),
      Nat.le_of_eq (q .gl 1 (.inl (by decide))).symm, Nat.le_trans (Nat.le_of_eq (q .gl 1 (.inl (by decide)))) hn⟩
    have K₉ := (S₉ 0).grow
    refine hQ _ G₃ _ x' y' (fun F => (S₈ F).trans (S₉ F) (Nat.le_refl _)) ?_ ?_ ?_ e ?_ ?_ ?_ <;> evloc
    · exact h0.grow K₉
    · exact h1.grow K₉
    · exact h2.grow K₉
    · exact e18
    · exact e19
    · exact fun _ => own
  · evloc at hs
    refine hQ _ G₃ _ x' y' S₈ ?_ ?_ ?_ e ?_ ?_ ?_ <;> evloc
    · exact h0
    · exact h1
    · exact h2
    · exact e18
    · exact e19
    · exact fun h => absurd h hs

/-! ### The result in free cells -/

/-- `v` stands in the cells 10 from 9 on, free cells or those of place 21; `m` is the store before. -/
structure Result (m : Mem) (l : Loc) (v : Nat) (m' : Mem) (l' : Loc) : Prop where
  same : ∀ c i, (c = .av → i % 2 ^ 32 < nav m) → rd m' c i = rd m c i
  keeps : PlacesKept 0 m m'
  pos : 0 < l' 10
  place : l' 21 < 1024 ∧ l' 9 = placeOf (l' 21) ∧ l' 10 ≤ 2 ^ 17 ∨ 1024 ≤ l' 21 ∧ nav m ≤ l' 9 ∧ l' 9 + l' 10 ≤ TOP
  eq : digits (cells m' (l' 9)) (l' 10) = v
  room : l' 16 = nav m ∧ nav m + 3 ≤ TOP
  rest : ∀ y, y < 3 ∨ 17 < y → l' y = l y

theorem Upto.keeps {z N : Nat} (h : Upto z N m m') (h' : z + N ≤ TOP) : PlacesKept 0 m m' := fun s hs =>
  .inr (.inr ⟨h _ _ fun _ => .inr (by unfold ownerOf; omega), fun i hi => h _ _ fun _ => .inr (by unfold placeOf; omega)⟩)

theorem Result.digits (h : ∀ c i, (c = .av → i % 2 ^ 32 < nav m) → rd m' c i = rd m c i) (hk : PlacesKept 0 m m') (hn : nav m ≤ TOP) :
    Digits 0 m m' :=
  have e : nav m' = nav m := h _ _ (by simp)
  ⟨fun c i h1 _ _ => h c i h1, hk, Nat.le_of_eq e.symm, by rw [e]; exact hn⟩

theorem wp_max {a : Nat} (ha : a ≠ 10) (hQ : ∀ l', (∀ y, y ≠ 10 → l' y = l y) → l 10 ≤ l' 10 → l a ≤ l' 10 → l' 10 = l 10 ∨ l' 10 = l a → Q m l') :
    wp (prog X) (fun _ => True) n (recipeP.max a) Q m l := by
  refine wp_when (fun h => wp_set (hQ _ (fun y h => by simp only [set, h, ite_false]) ?_ ?_ ?_)) fun h => hQ _ (fun _ _ => rfl) (Nat.le_refl _) ?_ (.inl rfl) <;>
    evloc [ha] at h ⊢ <;> first | omega | exact .inr trivial

/-- The length suffices for the operation. -/
def Fits (o y kx ky kw N : Nat) : Prop := 0 < N ∧ if o = 5 then kx + ky < N ∧ kw ≤ N else if o = 10 then ky = 1 ∧ kx ≤ y / 32 + N
  else kx < N ∧ ky < N

theorem wp_size {y : Nat} (hy : l 6 = 1 → rd m .av (l 5) = y) (h4 : l 4 ≤ 2 ^ 32 ∧ l 5 < 2 ^ 64) (h6 : l 6 ≤ 2 ^ 32) (h8 : l 8 ≤ 2 ^ 32)
    (hQ : ∀ l', (∀ y, y ≠ 10 → y ≠ 12 → l' y = l y) → Fits (l 18) y (l 4) (l 6) (l 8) (l' 10) → Q m l') :
    wp (prog X) (fun _ => True) n recipeP.size Q m l := by
  refine wp_ite (fun h5 => wp_seq (wp_set (wp_seq (wp_max (by decide) fun l₁ f a1 a2 a3 => wp_set (hQ _ (fun y h _ => ?_) ?_))))) fun h5 =>
    wp_ite (fun h10 => wp_seq (wp_set (wp_seq (wp_need fun h => wp_seq (wp_set (wp_when (fun h' => wp_set (hQ _ (fun y h1 h2 => ?_) ?_)) fun h' => hQ _ (fun y h1 h2 => ?_) ?_)))))) fun h10 =>
    wp_seq (wp_set (wp_seq (wp_max (by decide) fun l₁ f a1 a2 a3 => wp_set (hQ _ (fun y h _ => ?_) ?_)))) <;> evloc at *
  · simp only [set, h, ite_false]; rw [f y h]; simp only [set, h, ite_false]
  · unfold Fits; rw [ite_eq_left h5]; omega
  · simp only [set, h1, h2, ite_false]
  · rw [hy h] at h' ⊢
    unfold Fits; rw [ite_eq_right h5, ite_eq_left h10]; omega
  · simp only [set, h1, h2, ite_false]
  · rw [hy h] at h'
    unfold Fits; rw [ite_eq_right h5, ite_eq_left h10]; omega
  · simp only [set, h, ite_false]; rw [f y h]; simp only [set, h, ite_false]
  · unfold Fits; rw [ite_eq_right h5, ite_eq_right h10]; omega

theorem wp_compute (hI : Inv m G B) {x y w o : Nat} (hx : IsNum m G (l 0) x) (hy : IsNum m G (l 1) y) (hw : IsNum m G (l 2) w)
    (ho : l 18 = o) (hs : l 21 < 1024 → rd m .av (ownerOf (l 21)) = 0)
    (hQ : ∀ m' l', Result m l (opval o x y w) m' l' → Q m' l') : wp (prog X) (fun _ => True) n recipeP.compute Q m l := by
  have hn := hI.nav
  refine wp_seq (wp_set (wp_seq (wp_need fun hc => ?_)))
  have hc : (nav m + 3) % 2 ^ 64 < TOP := hc
  have ht : nav m + 3 ≤ TOP := by omega
  refine wp_seq (wp_getNum hI (x := x) (s := nav m) hx (.refl _ _ _) (by omega) ht
    (fun _ l' h => h 16 (by decide) (by decide)) (by decide) (by decide) (by decide) fun m₁ l₁ u₁ f₁ o₁ w₁ => ?_)
  have r₁ : l₁ 16 = nav m := f₁ 16 (by decide) (by decide)
  have v₁ : Upto (nav m) 3 m m₁ := u₁.wide (Nat.le_refl _) (by omega)
  refine wp_seq (wp_getNum hI (x := y) (s := nav m + 1) (by rw [f₁ 1 (by decide) (by decide)]; exact hy) v₁ (by omega) ht
    (fun _ l' h => by evloc; rw [h 16 (by decide) (by decide), r₁]; omega) (by decide) (by decide) (by decide) fun m₂ l₂ u₂ f₂ o₂ w₂ => ?_)
  have r₂ : l₂ 16 = nav m := (f₂ 16 (by decide) (by decide)).trans r₁
  have v₂ := v₁.trans (u₂.wide (z' := nav m) (N' := 3) (by omega) (by omega))
  refine wp_seq (wp_getNum hI (x := w) (s := nav m + 2) (by rw [f₂ 2 (by decide) (by decide), f₁ 2 (by decide) (by decide)]; exact hw)
    v₂ (by omega) ht (fun _ l' h => by evloc; rw [h 16 (by decide) (by decide), r₂]; omega) (by decide) (by decide) (by decide)
    fun m₃ l₃ u₃ f₃ o₃ w₃ => ?_)
  have v₃ := v₂.trans (u₃.wide (z' := nav m) (N' := 3) (by omega) (by omega))
  have o₂ := o₂.upto u₃ (by omega)
  have o₁ := (o₁.upto u₂ (by omega)).upto u₃ (by omega)
  rw [← f₃ 5 (by decide) (by decide), ← f₃ 6 (by decide) (by decide)] at o₂
  rw [← f₂ 3 (by decide) (by decide), ← f₂ 4 (by decide) (by decide), ← f₃ 3 (by decide) (by decide),
    ← f₃ 4 (by decide) (by decide)] at o₁
  have g : ∀ y, y < 3 ∨ 17 < y → l₃ y = l y := fun y h => by
    rw [f₃ y (by omega) (by omega), f₂ y (by omega) (by omega), f₁ y (by omega) (by omega), set, ite_eq_right (by omega)]
  have r₃ : l₃ 16 = nav m := (f₃ 16 (by decide) (by decide)).trans r₂
  clear f₁ f₂ f₃ w₁ w₂ w₃ u₁ u₂ u₃ v₁ v₂ r₁ r₂
  have k1 := o₁.le; have k2 := o₂.le; have k3 := o₃.le
  refine wp_seq (wp_size (y := y) (fun h => ?_) (by omega) (by omega) (by omega) fun l₄ f₄ fit => ?_)
  · have := o₂.eq; rw [h] at this; simpa [digits, cells] using this
  rw [g 18 (by omega), ho] at fit
  have r₄ : l₄ 16 = nav m := (f₄ 16 (by decide) (by decide)).trans r₃
  have e21 : l₄ 21 = l 21 := (f₄ 21 (by decide) (by decide)).trans (g 21 (by omega))
  have p1 := fit.1
  refine wp_seq (wp_mono (Q' := fun m₅ l₅ => m₅ = m₃ ∧ (∀ y, y ≠ 9 → l₅ y = l₄ y) ∧
    (l 21 < 1024 ∧ l₅ 9 = placeOf (l 21) ∧ l₄ 10 ≤ 2 ^ 17 ∨ 1024 ≤ l 21 ∧ l₅ 9 = nav m + 3)) ?_ ?_)
  · refine wp_ite (fun h => wp_seq (wp_set (wp_need fun h' => ⟨rfl, fun y h => by simp only [set, h, ite_false], .inl ?_⟩))) fun h =>
      wp_set ⟨rfl, fun y h => by simp only [set, h, ite_false], .inr ?_⟩ <;> evloc [e21] at h ⊢
    · evloc at h'; unfold placeOf; omega
    · rw [r₄]; omega
  rintro m₅ l₅ ⟨rfl, f₅, h9⟩
  refine wp_seq (wp_need fun hb => wp_seq (wp_need fun ha => ?_))
  have hb : l₅ 10 < 2 ^ 22 := hb.1
  have j : ∀ y, y ≠ 9 → y ≠ 10 → y ≠ 12 → l₅ y = l₃ y := fun y h1 h2 h3 => (f₅ y h1).trans (f₄ y h2 h3)
  have e10 := f₅ 10 (by decide)
  let q : Lay := ⟨l₃ 3, l₃ 4, l₃ 5, l₃ 6, l₃ 7, l₃ 8, l₅ 9, l₅ 10, l₅⟩
  have hz : l₅ 9 ≤ TOP + 2 ^ 27 ∧ nav m + 3 ≤ l₅ 9 := by unfold placeOf at h9; omega
  obtain ⟨ht', ha1, ha2, ha3⟩ := ha
  simp only [recipeP.apart] at ha1 ha2 ha3
  evloc [j 3 (by decide) (by decide) (by decide), j 4 (by decide) (by decide) (by decide), j 5 (by decide) (by decide) (by decide),
    j 6 (by decide) (by decide) (by decide), j 7 (by decide) (by decide) (by decide), j 8 (by decide) (by decide) (by decide),
    (f₅ 21 (by decide)).trans e21] at ht' ha1 ha2 ha3
  have pre : q.Pre m₅ x y w :=
    ⟨o₁, o₂, o₃, by show l₃ 3 + l₃ 4 ≤ l₅ 9 ∨ l₅ 9 + l₅ 10 ≤ l₃ 3; omega,
      by show l₃ 5 + l₃ 6 ≤ l₅ 9 ∨ l₅ 9 + l₅ 10 ≤ l₃ 5; omega,
      by show l₃ 7 + l₃ 8 ≤ l₅ 9 ∨ l₅ 9 + l₅ 10 ≤ l₃ 7; omega, by show l₅ 9 + l₅ 10 < _; omega⟩
  have hq : q.At l₅ := ⟨j 3 (by decide) (by decide) (by decide), j 4 (by decide) (by decide) (by decide), j 5 (by decide) (by decide) (by decide),
    j 6 (by decide) (by decide) (by decide), j 7 (by decide) (by decide) (by decide), j 8 (by decide) (by decide) (by decide), rfl, rfl, fun _ _ => rfl⟩
  have e18 : l₅ 18 = o := by rw [j 18 (by decide) (by decide) (by decide), g 18 (by omega), ho]
  have fin : ∀ m' l', q.Res m₅ (opval o x y w) m' l' → Q m' l' := fun m' l' r => by
    have hu := r.upto
    have r9 : l' 9 = l₅ 9 := r.z
    have r10 : 0 < l' 10 ∧ l' 10 ≤ l₅ 10 := r.N
    have r21 : l' 21 = l 21 := (r.rest 21 (by omega)).trans ((f₅ 21 (by decide)).trans e21)
    have hu : Upto (l₅ 9) (l₅ 10) m₅ m' := hu
    have s1 : ∀ i, TOP ≤ i → i < 2 ^ 32 → i < l₅ 9 ∨ l₅ 9 + l₅ 10 ≤ i → rd m' .av i = rd m .av i := fun i h1 h2 h3 =>
      (hu _ _ fun _ => by omega).trans (v₃ _ _ fun _ => by omega)
    refine hQ _ _ ⟨fun c i h => (hu c i fun e => ?_).trans (v₃ c i fun e => .inl (h e)), fun s hs' => ?_, r10.1, ?_, ?_,
      ⟨(r.rest 16 (by omega)).trans ((f₅ 16 (by decide)).trans r₄), ht⟩, fun y h => (r.rest y (by omega)).trans ((j y (by omega) (by omega) (by omega)).trans (g y h))⟩
    · have := h e; omega
    · by_cases e : s = l 21
      · subst e
        refine .inl ((s1 _ ?_ ?_ ?_).trans (hs hs')) <;> unfold ownerOf <;> unfold placeOf at h9 <;> omega
      · refine .inr (.inr ⟨s1 _ ?_ ?_ ?_, fun i hi => s1 _ ?_ ?_ ?_⟩) <;> unfold ownerOf placeOf at * <;> omega
    · rw [r9, r21]; omega
    · rw [r9]; exact r.eq
  refine wp_ite (fun h5 => ?_) fun h5 => wp_ite (fun h10 => ?_) fun h10 => ?_ <;> evloc [e18] at h5 <;> try evloc [e18] at h10
  · unfold Fits at fit; rw [ite_eq_left h5] at fit
    exact wp_product pre hq (by show l₃ 4 + l₃ 6 < l₅ 10; omega) (by show l₃ 8 ≤ l₅ 10; omega) (by simpa only [opval, h5, ite_true] using fin)
  · unfold Fits at fit; rw [ite_eq_right h5, ite_eq_left h10] at fit
    have e : opval o x y w = x >>> y := by rw [opval, ite_eq_right h5, ite_eq_left h10]
    rw [e] at fin
    exact wp_shift pre hq fit.2.1 (by show 0 < l₅ 10; omega) (by show l₃ 4 ≤ _ + l₅ 10; omega) fin
  · unfold Fits at fit; rw [ite_eq_right h5, ite_eq_right h10] at fit
    have e : opval o x y w = opv (q.loc 18) x y := by rw [opval, ite_eq_right h5, ite_eq_right h10]; show _ = opv (l₅ 18) x y; rw [e18]
    rw [e] at fin
    exact wp_cols pre hq (by show l₃ 4 < l₅ 10; omega) (by show l₃ 6 < l₅ 10; omega) fin

/-! ### The result becomes a number -/

theorem wp_trim {z v : Nat} (h9 : l 9 = z) (hz : z + l 10 < 2 ^ 64) (h0 : 0 < l 10) (hv : digits (cells m z) (l 10) = v)
    (hQ : ∀ l', (∀ y, y ≠ 10 → l' y = l y) → 0 < l' 10 → l' 10 ≤ l 10 → digits (cells m z) (l' 10) = v → Q m l') :
    wp (prog X) (fun _ => True) n trim Q m l := by
  let J (m' : Mem) (l' : Loc) : Prop := m' = m ∧ (∀ y, y ≠ 10 → l' y = l y) ∧ 0 < l' 10 ∧ l' 10 ≤ l 10 ∧ digits (cells m z) (l' 10) = v
  refine wp_seq (wp_loop J ⟨rfl, fun _ _ => rfl, h0, Nat.le_refl _, hv⟩ ?_ fun m' l' a _ => wp_loop J a ?_ fun m' l' ⟨e, a1, a2, a3, a4⟩ _ => e ▸ hQ l' a1 a2 a3 a4)
  · rintro k - m' l' ⟨rfl, a1, a2, a3, a4⟩ ⟨c1, c2⟩
    have c1 : 4 < l' 10 := c1
    have c2 := zero4_zero c2
    have e : (l' 10 + 2 ^ 64 - 4) % 2 ^ 64 = l' 10 - 4 := by omega
    refine wp_set ⟨rfl, fun y h => by simp only [set, h, ite_false]; exact a1 y h, ?_, ?_, ?_⟩ <;> evloc [e]
    · omega
    · omega
    · refine Eq.trans ?_ a4
      rw [show l' 10 = l' 10 - 4 + 4 by omega, Nat.add_sub_cancel]
      refine (digits_skip 4 fun k hk => ?_).symm
      have h := c2 (3 - k) (by omega)
      evloc [a1 9 (by decide), h9] at h
      rw [show ((z + l' 10) % 2 ^ 64 + 2 ^ 64 - (3 - k + 1)) % 2 ^ 64 = z + (l' 10 - 4 + k) by omega] at h
      exact h
  rintro k - m' l' ⟨rfl, a1, a2, a3, a4⟩ ⟨c1, c2⟩
  evloc [a1 9 (by decide), h9] at c1 c2
  have e : (l' 10 + 2 ^ 64 - 1) % 2 ^ 64 = l' 10 - 1 := by omega
  refine wp_set ⟨rfl, fun y h => by simp only [set, h, ite_false]; exact a1 y h, ?_, ?_, ?_⟩ <;> evloc [e]
  · omega
  · omega
  · rw [← a4, show l' 10 = l' 10 - 1 + 1 by omega, digits, Nat.add_sub_cancel]
    have : ((z + l' 10) % 2 ^ 64 + 2 ^ 64 - 1) % 2 ^ 64 = z + (l' 10 - 1) := by omega
    rw [this] at c2
    rw [show cells m' z (l' 10 - 1) = 0 from c2, Nat.zero_mul, Nat.add_zero]

theorem isNumC.num (hI : Inv m G B) {v : Nat} {l : Loc} (h : (isNumC v).holds m l) : ∃ x, IsNum m G (l v) x := by
  obtain ⟨h1, h2, h3⟩ := h
  have h3 : kind m (l v) = 2 := h3
  have hv : Is m (l v) := ⟨h1, h2⟩
  cases (hI.vals _ hv).shape with
  | leaf _ _ h4 =>
    rw [h3] at h4
    cases hI.nums _ _ _ h4 with
    | own _ h5 => exact ⟨_, hv, h3, h5 ▸ h4⟩
    | made _ h5 => exact ⟨_, hv, h3, h5 ▸ h4⟩
  | _ => omega

theorem IsNum.only {v x y : Nat} (h : IsNum m G v x) (h' : IsNum m G v y) : x = y := by
  have := h.leaf.symm.trans h'.leaf; simpa using this

theorem NumPost.is {v : Nat} {m' : Mem} {r : Nat} (S : ∀ F, Step m G B m₁ G₁ F) : NumPost B m₁ G₁ v m' r → NumPost B m G v m' r :=
  fun ⟨G', S', h⟩ => ⟨G', fun F => (S F).trans (S' F) (Nat.le_refl _), h⟩

theorem wp_ownnum (hi : ∀ j < n, InternSpec B (prog X) j) (hI : Inv m G B) {v : Nat} (hz : nav m ≤ l 9 ∧ l 9 < 2 ^ 32) (h0 : l 10 ≠ 0)
    (hv : digits (cells m (l 9)) (l 10) = v) : wp (prog X) (fun _ => True) n ownP (fun m' l' => NumPost B m G v m' (l' 0)) m l := by
  have hn := hI.nav
  refine wp_seq (wp_need fun ht => wp_seq (wp_need fun hb => wp_seq (wp_store ?_)))
  evloc at ht hb ⊢
  refine call_of (R := NumPost B m G v) (fun k hk' => ?_) fun _ _ h => h
  evloc
  generalize he : (l 9 + l 10) % 2 ^ 64 = e at *
  generalize hm' : wr m .gl 1 e = m₃
  have g : ∀ c i, (c = .gl → i % 2 ^ 32 ≠ 1) → rd m₃ c i = rd m c i := fun c i h => by
    rw [← hm', rd_wr, ite_eq_right]; rintro ⟨rfl, h2⟩; exact h rfl h2
  have e1 : nav m₃ = e := by rw [← hm', R.nav, rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  have e2 : v = num m₃ (l 9) (l 10) := by
    rw [← hv, num, ite_eq_right h0]; exact digits_congr fun i _ => (g _ _ (by simp)).symm
  rw [e2]
  exact mknum (hi k hk') hI ⟨fun c i _ h2 _ => g c i h2, fun s _ => .inr (.inr ⟨g _ _ (by simp), fun i _ => g _ _ (by simp)⟩),
    by omega, by omega⟩ (fun _ => by omega) hz.2 hb

theorem wp_samenum {a : Nat} (h12 : l 12 = a) (ha : a + l 10 < 2 ^ 64) (hz : l 9 + l 10 ≤ 2 ^ 32)
    (hQ : ∀ l', (∀ y, y ≠ 11 → y ≠ 22 → l' y = l y) →
      (l' 22 ≠ 0 → l' 22 = l 22 ∧ digits (cells m a) (l 10) = digits (cells m (l 9)) (l 10)) → Q m l') :
    wp (prog X) (fun _ => True) n newP.same Q m l := by
  let J (m' : Mem) (l' : Loc) : Prop := m' = m ∧ (∀ y, y ≠ 11 → l' y = l y) ∧ ∃ i ≤ l 10, l' 11 = i ∧
    ∀ j < i, cells m a j = cells m (l 9) j
  refine wp_seq (wp_set (wp_seq (wp_loop J ?_ ?_ fun _ _ b _ => wp_seq (wp_loop J b ?_ ?_))))
  rotate_left
  · rintro k - m' l' ⟨rfl, f, i, hi, e, h⟩ ⟨c1, c2⟩
    evloc [e, f 10 (by decide)] at c1
    have c1 : i + 3 < l 10 := by omega
    refine wp_set ⟨rfl, fun y h => by simp only [set, h, ite_false]; exact f y h, i + 4, by omega, by evloc [e]; omega, fun j hj => ?_⟩
    by_cases h' : j < i
    · exact h j h'
    · have z := xor_zero (zero4_zero c2 (j - i) (by omega))
      evloc [e, f 12 (by decide), f 9 (by decide), h12] at z
      rw [show ((a + i) % 2 ^ 64 + (j - i)) % 2 ^ 64 = a + j by omega, show ((l 9 + i) % 2 ^ 64 + (j - i)) % 2 ^ 64 = l 9 + j by omega] at z
      exact z
  rotate_right
  · exact ⟨rfl, fun y h => by simp only [set, h, ite_false], 0, Nat.zero_le _, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · rintro k - m' l' ⟨rfl, f, i, hi, e, h⟩ ⟨c1, c2⟩
    evloc [e, f 10 (by decide), f 12 (by decide), f 9 (by decide), h12] at c1 c2
    rw [Nat.mod_eq_of_lt (by omega : a + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : l 9 + i < 2 ^ 64)] at c2
    refine wp_set ⟨rfl, fun y h => by simp only [set, h, ite_false]; exact f y h, i + 1, c1, ?_, fun j hj => ?_⟩
    · evloc [e]; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h j hj
      · exact c2
  · rintro m' l' ⟨rfl, f, i, hi, e, h⟩ -
    refine wp_when (fun _ => wp_set (hQ _ (fun y h1 h2 => by simp only [set, h2, ite_false]; exact f y h1) fun h => ?_)) fun c =>
      hQ _ (fun y h1 _ => f y h1) fun _ => ⟨f 22 (by decide), ?_⟩
    · exact absurd (by evloc) h
    · evloc [e, f 10 (by decide)] at c
      obtain rfl : i = l 10 := by omega
      exact digits_congr h

theorem wp_findnum (hp : X .place = placeP) (S : ∀ F, Step m G B m₁ G₁ F) {v : Nat} (h0 : 1 < l 10) (hz : l 9 + l 10 ≤ 2 ^ 32)
    (hv : digits (cells m₁ (l 9)) (l 10) = v)
    (hQ : ∀ m₂ l', (∀ F, Step m G B m₂ G₁ F) → Grow m₁ G₁ m₂ G₁ → Off .dg m₁ m₂ →
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 22 → l' y = l y) → digits (cells m₂ (l 9)) (l 10) = v → (l' 22 ≠ 0 → IsNum m₂ G₁ (l' 22) v) → Q m₂ l') :
    wp (prog X) (fun _ => True) n newP.find Q m₁ l := by
  refine wp_seq (wp_off (by rw [show prog X .place = placeP from hp]; exact place_only) S fun m₂ c S₂ K e => ?_)
  have eav : ∀ i, rd m₂ .av i = rd m₁ .av i := e _ (by decide)
  have hv' : digits (cells m₂ (l 9)) (l 10) = v := by rw [← hv]; exact digits_congr fun i _ => eav _
  have I₂ := (S₂ 0).inv
  have hn := I₂.nav
  have none : ∀ l', (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 22 → l' y = l y) → wp (prog X) (fun _ => True) n (22 ≔ #0) Q m₂ l' := fun l' f =>
    wp_set (hQ _ _ S₂ K e (fun y h1 h2 h3 => by simp only [set, h3, ite_false]; exact f y h1 h2 h3) hv' fun h => absurd (by evloc) h)
  refine wp_ite (fun ⟨h1, h2⟩ => ?_) fun _ => none _ fun y _ _ h => by simp only [set, h, ite_false]
  obtain ⟨x, hx⟩ := isNumC.num I₂ h1
  have hx : IsNum m₂ G₁ c x := hx
  have h2 : rd m₂ .vb c % 2 ^ 31 = l 10 := h2
  have lb : rd m₂ .vb c < 2 ^ 32 := rd_lt m₂ .vb _
  have go : ∀ l', (∀ y, y ≠ 12 → y ≠ 22 → l' y = l y) → l' 22 = c → l' 12 < 2 ^ 32 → digits (cells m₂ (l' 12)) (l 10) = x →
      wp (prog X) (fun _ => True) n newP.same Q m₂ l' := fun l' f e22 h12 hd =>
    wp_samenum rfl (by rw [f 10 (by decide) (by decide)]; omega) (by rw [f 10 (by decide) (by decide), f 9 (by decide) (by decide)]; omega) fun l₂ f₂ h => by
      rw [f 10 (by decide) (by decide), f 9 (by decide) (by decide)] at h
      refine hQ _ _ S₂ K e (fun y h1 h2 h3 => (f₂ y h1 h3).trans (f y h2 h3)) hv' fun h22 => ?_
      obtain ⟨h4, h5⟩ := h h22
      rw [h4, e22]
      rw [hd, hv'] at h5
      exact h5 ▸ hx
  refine wp_seq (wp_set (wp_ite (fun hb => wp_seq (wp_set (wp_ite (fun hs => ?_) fun _ => none _ fun y h1 h2 h3 => ?_))) fun hb => ?_))
  · simp only [standC, ownerE] at hs
    evloc at hs
    have hb : ¬ rd m₂ .vb c < 2 ^ 31 := hb
    obtain ⟨s1, s2, s3⟩ := hs
    refine go _ (fun y h1 h2 => by simp only [set, h1, h2, ite_false]) (by evloc) (by evloc; exact rd_lt m₂ .vm _) ?_
    evloc
    exact (hx.stands I₂ (n := l 10) (by omega) s1 s2 s3).2
  · simp only [set, h2, h3, ite_false]
  · have hb : rd m₂ .vb c < 2 ^ 31 := Classical.not_not.mp hb
    refine go _ (fun y h1 h2 => by simp only [set, h1, h2, ite_false]) (by evloc) (by evloc; exact rd_lt m₂ .va _) ?_
    have e10 : rd m₂ .vb c = l 10 := by omega
    evloc
    rw [(hx.value I₂ hb).1, e10, num, ite_eq_right (by omega)]; rfl

/-- What `s` has to do for a number that no old one is. -/
theorem wp_newnum {s : Stmt} (hp : X .place = placeP) (hi : ∀ j < n, InternSpec B (prog X) j) (S : ∀ F, Step m G B m₁ G₁ F) {v : Nat}
    (h0 : 0 < l 10) (hz : l 9 + l 10 ≤ 2 ^ 32) (hv : digits (cells m₁ (l 9)) (l 10) = v)
    (hs : ∀ m₂ l', (∀ F, Step m G B m₂ G₁ F) → Grow m₁ G₁ m₂ G₁ → Off .dg m₁ m₂ → (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 22 → l' y = l y) →
      1 < l 10 → digits (cells m₂ (l 9)) (l 10) = v → wp (prog X) (fun _ => True) n s (fun m' l' => NumPost B m G v m' (l' 0)) m₂ l')
    (hQ : ∀ m' l', NumPost B m G v m' (l' 0) → Q m' l') : wp (prog X) (fun _ => True) n (newP s) Q m₁ l := by
  refine wp_ite (fun hc => ?_) fun hc => ?_
  · have hc : l 10 = 1 := hc
    refine call_of (R := NumPost B m G v) (fun k hk => ?_) fun m' r h => hQ _ _ (by simpa only [set, ite_true] using h)
    have e : rd m₁ .av (l 9) = v := by rw [← hv, hc]; simp [digits, cells]
    refine wp_mono (mksmall (hi k hk) (S 0).inv (k := v) (e ▸ rd_lt m₁ .av _) |> fun h => ?_) fun _ _ h => NumPost.is S h
    evloc [e]; exact h
  have hc : ¬ l 10 = 1 := hc
  refine wp_seq (wp_findnum hp S (by omega) hz hv fun m₂ l₂ S₂ K o f hv₂ hf => wp_ite (fun _ => ?_) fun h => wp_set ?_)
  · refine wp_seq (wp_mono (hs m₂ l₂ S₂ K o f (by omega) hv₂) fun m₃ l₃ ⟨G₃, S₃, h⟩ => ?_)
    refine wp_room (by rw [show prog X .place = placeP from hp]; exact place_only) S₃ fun m₄ _ S₄ K₄ => hQ _ _ ⟨G₃, S₄, ?_⟩
    evloc; exact h.grow K₄
  · exact hQ _ _ ⟨G₁, S₂, by evloc; exact hf h⟩

/-- Number `r` gets the digits at `z`, in place `s` or in cells of its own. -/
theorem owns_step (hI : Inv m G B) {r k n z : Nat} (hr : IsNum m G r k) (hb : rd m .vb r = 2 ^ 31 + n) (hd : digits (cells m z) n = k)
    (h : (∃ s < 1024, z = placeOf s ∧ n ≤ 2 ^ 17 ∧ m' = wr (wr m .av (ownerOf s) r) .vm r z) ∨
      nav m ≤ z ∧ z + n ≤ TOP ∧ m' = wr (wr m .gl 1 (z + n)) .vm r z) : ∀ F, Step m G B m' G F := by
  have hn := hI.nav
  have r31 := hI.is_lt hr.is
  have same : ∀ c i, c ≠ .av → c ≠ .gl → c ≠ .vm → rd m' c i = rd m c i := fun c i h1 h2 h3 => by
    rcases h with ⟨s, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · rw [rd_wr_col h3, rd_wr_col h1]
    · rw [rd_wr_col h3, rd_wr_col h2]
  have zl : z < 2 ^ 32 := by
    rcases h with ⟨s, h1, h2, _⟩ | h
    · unfold placeOf at h2; omega
    · omega
  have vm : rd m' .vm r = z := by
    rcases h with ⟨s, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rw [rd_wr_same] <;> exact Nat.mod_eq_of_lt zl
  have at_ : (∀ i < n, cells m' z i = cells m z i) → (z + n ≤ nav m' ∨ ∃ s < 1024, z = placeOf s ∧ n ≤ 2 ^ 17) → DigsAt m' G r := fun e p _ n' k' h2 h3 => by
    rw [same .vb r (by decide) (by decide) (by decide)] at h2 h3
    rw [same .va r (by decide) (by decide) (by decide), hr.leaf] at h3
    obtain rfl : n' = n := by omega
    cases h3
    have d : digits (fun i => rd m' .av (rd m' .vm r + i)) n' = k := by rw [vm, ← hd]; exact digits_congr e
    rw [vm] at d ⊢
    exact .inr (p.imp (⟨·, d⟩) fun ⟨s, a, b, c⟩ => ⟨s, a, b, c, fun _ => d⟩)
  rcases h with ⟨s, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩
  · have q : ∀ c i, (c = .av → i % 2 ^ 32 ≠ ownerOf s) → (c = .vm → i % 2 ^ 32 ≠ r) → rd (wr (wr m .av (ownerOf s) r) .vm r z) c i = rd m c i := fun c i a b => by
      rw [rd_wr, ite_eq_right (by rintro ⟨rfl, h⟩; exact b rfl (by omega)), rd_wr, ite_eq_right]
      rintro ⟨rfl, h⟩; exact a rfl (by unfold ownerOf at h ⊢; omega)
    refine digit_step hI (r := r) ⟨fun c i a _ b => ?_, fun s' hs' => ?_, ?_, ?_⟩ (.refl G) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ _ => .inl)
      fun _ => ⟨hr.kind, at_ (fun i hi => q _ _ (fun _ => ?_) (by simp)) (.inr ⟨s, h1, h2, h3⟩)⟩
    rotate_right
    · have : z + i < 2 ^ 32 := by unfold placeOf at h2; omega
      rw [Nat.mod_eq_of_lt this]; unfold placeOf at h2; unfold ownerOf; omega
    · by_cases hc : c = .vm
      · subst hc
        exact q _ _ (by simp) b
      · exact q _ _ (fun e => by have := a e; unfold ownerOf; omega) (absurd · hc)
    · by_cases e : s' = s
      · subst e; refine .inr (.inl ?_)
        rw [rd_wr_col (by decide), rd_wr_same]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
      · exact .inr (.inr ⟨q _ _ (fun _ => by unfold ownerOf; omega) (by simp), fun i hi => q _ _ (fun _ => by unfold ownerOf placeOf; omega) (by simp)⟩)
    · exact Nat.le_of_eq (q .gl 1 (by simp) (by simp)).symm
    · exact Nat.le_trans (Nat.le_of_eq (q .gl 1 (by simp) (by simp))) hn
  · have q : ∀ c i, (c = .gl → i % 2 ^ 32 ≠ 1) → (c = .vm → i % 2 ^ 32 ≠ r) → rd (wr (wr m .gl 1 (z + n)) .vm r z) c i = rd m c i := fun c i a b => by
      rw [rd_wr, ite_eq_right (by rintro ⟨rfl, h⟩; exact b rfl (by omega)), rd_wr, ite_eq_right]
      rintro ⟨rfl, h⟩; exact a rfl h
    have en : nav (wr (wr m .gl 1 (z + n)) .vm r z) = z + n := by
      rw [R.nav, rd_wr_col (by decide), rd_wr_same]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)
    refine digit_step hI (r := r) (.free (fun c i _ a b => ?_) (by omega) (by omega) fun i _ _ => q _ _ (by simp) (by simp))
      (.refl G) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ _ => .inl) fun _ => ⟨hr.kind, at_ (fun i hi => q _ _ (by simp) (by simp)) (.inl (Nat.le_of_eq en.symm))⟩
    by_cases hc : c = .vm
    · subst hc
      exact q _ _ (by simp) b
    · exact q _ _ a (absurd · hc)

theorem wp_placednum (hi : ∀ j < n, InternSpec B (prog X) j) (hI : Inv m G B) {x y w o v : Nat} (hx : IsNum m G (l 0) x)
    (hy : IsNum m G (l 1) y) (hw : IsNum m G (l 2) w) (h18 : l 18 = o) (ho : o < 2 ^ 32) (hv : opval o x y w = v) (h16 : l 16 = nav m)
    (hs : l 21 < 1024) (h9 : l 9 = placeOf (l 21)) (h10 : l 10 ≤ 2 ^ 17) (hd : digits (cells m (l 9)) (l 10) = v) :
    wp (prog X) (fun _ => True) n recipeP.placed (fun m' l' => NumPost B m G v m' (l' 0)) m l := by
  have hn := hI.nav
  refine wp_seq (wp_need fun h => ?_)
  evloc [h16] at h
  iterate 6 refine wp_seq (wp_store ?_)
  evloc [h16]
  have m1 : (nav m + 1) % 2 ^ 64 = nav m + 1 := by omega
  have m2 : (nav m + 2) % 2 ^ 64 = nav m + 2 := by omega
  have m3 : (nav m + 3) % 2 ^ 64 = nav m + 3 := by omega
  have m4 : (nav m + 4) % 2 ^ 64 = nav m + 4 := by omega
  have m5 : (nav m + 5) % 2 ^ 64 = nav m + 5 := by omega
  rw [m1, m2, m3, m4, m5]
  generalize hm : wr (wr (wr (wr (wr (wr m .av _ _) .av _ _) .av _ _) .av _ _) .av _ _) .gl _ _ = m₃
  have q : ∀ c i, (c = .gl → i % 2 ^ 32 ≠ 1) → (c = .av → i % 2 ^ 32 < nav m ∨ nav m + 5 ≤ i % 2 ^ 32) → rd m₃ c i = rd m c i := fun c i a b => by
    subst hm
    rw [rd_wr, ite_eq_right (by rintro ⟨rfl, h⟩; exact a rfl h)]
    iterate 5 rw [rd_wr, ite_eq_right (by rintro ⟨rfl, h⟩; have := b rfl; omega)]
  have x31 := hI.is_lt hx.is; have y31 := hI.is_lt hy.is; have w31 := hI.is_lt hw.is
  have v0 : rd m₃ .av (nav m) = o := by
    subst hm; rw [rd_wr_col (by decide)]
    iterate 4 rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]
    rw [rd_wr_same, h18]; exact Nat.mod_eq_of_lt ho
  have v1 : rd m₃ .av (nav m + 1) = l 0 := by
    subst hm; rw [rd_wr_col (by decide)]
    iterate 3 rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]
    rw [rd_wr_same]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
  have v2 : rd m₃ .av (nav m + 2) = l 1 := by
    subst hm; rw [rd_wr_col (by decide)]
    iterate 2 rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]
    rw [rd_wr_same]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
  have v3 : rd m₃ .av (nav m + 3) = l 2 := by
    subst hm; rw [rd_wr_col (by decide)]
    rw [rd_wr, ite_eq_right (by rintro ⟨-, h⟩; omega)]
    rw [rd_wr_same]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
  have en : nav m₃ = nav m + 5 := by subst hm; rw [R.nav, rd_wr_same]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)
  have D : Digits 0 m m₃ := ⟨fun c i h1 h2 _ => q c i h2 fun e => .inl (h1 e), fun s hs => .inr (.inr
    ⟨q _ _ (by simp) fun _ => by unfold ownerOf; omega, fun i hi => q _ _ (by simp) fun _ => by unfold placeOf; omega⟩), by omega, by omega⟩
  have m6 : (2 ^ 31 + l 10) % 2 ^ 64 = 2 ^ 31 + l 10 := by omega
  have R₃ := recipe_step hI (b := 2 ^ 31 + l 10) D (by omega) (by omega) hx hy hw v1 v2 v3
  rw [v0, hv] at R₃
  refine wp_seq (call_of (R := fun m₄ r => ∃ G₄, (∀ F, Step m G B m₄ G₄ F) ∧ IsNum m₄ G₄ r v ∧
    rd m₄ .vb r = 2 ^ 31 + l 10 ∧ Tops m₃ m₄) (fun j hj => by
    simp only [List.map_cons, List.map_nil, Exp.eval, h16, m6]
    exact wp_mono (mkleaf (hi j hj) R₃ (Ghost.num_leaf ..) (by omega) (by omega)) fun _ _ ⟨G₄, S₄, _, h⟩ => ⟨G₄, S₄, h⟩) fun m₄ r ⟨G₄, S₄, hr, hb, T⟩ => wp_seq (wp_store (wp_store ?_)))
  evloc
  have eo : ((15 * 2 ^ 28 + 2 ^ 27) + l 21) % 2 ^ 64 = ownerOf (l 21) := by unfold ownerOf; omega
  rw [eo, h9]
  have S₅ := owns_step (m' := wr (wr m₄ .av (ownerOf (l 21)) r) .vm r (placeOf (l 21))) (S₄ 0).inv hr hb (z := placeOf (l 21)) (by
    rw [← hd, h9]
    refine digits_congr fun i hi => (T _ ?_ ?_).trans (q _ _ (by simp) fun _ => ?_) <;> unfold placeOf <;> omega) (.inl ⟨_, hs, rfl, h10, rfl⟩)
  exact ⟨G₄, fun F => (S₄ F).trans (S₅ F) (Nat.le_refl _), hr.grow (S₅ 0).grow⟩

theorem recipe_ok (hX : X .recipe = recipeP) (hp : X .place = placeP) (hf : X .fewer = fewerP) (hi : ∀ j < n, InternSpec B (prog X) j)
    (hd : ∀ j < n, DigSpec B (prog X) j) : RecipeSpec B (prog X) n := by
  intro m G a b c x y w o v hI hx hy hw ho hv
  show wp (prog X) _ n (X .recipe) _ _ _
  rw [hX]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_ready hp hf hd hI (x := x) (y := y) (w := w) (o := o) hx hy hw rfl
    fun m₁ G₁ l₁ x' y' S₁ hx' hy' hw' e e18 e19 own => ?_)))))
  have e19 : l₁ 19 = v := e19
  have I₁ := (S₁ 0).inv
  have hn := I₁.nav
  refine wp_seq (wp_compute I₁ hx' hy' hw' e18 own fun m₂ l₂ d => ?_)
  rw [e] at d
  have pl := d.place
  refine wp_seq (wp_trim (z := l₂ 9) rfl (by unfold placeOf at pl; omega) d.pos d.eq fun l₃ f p1 p2 p3 => ?_)
  have f' : ∀ y, y < 3 ∨ 17 < y → l₃ y = l₁ y := fun y h => (f y (by omega)).trans (d.rest y h)
  have f9 := f 9 (by decide); have f16 := (f 16 (by decide)).trans d.room.1; have f21 := f 21 (by decide)
  have g19 : l₃ 19 = v := (f' 19 (by omega)).trans e19
  have hroom := d.room.2
  rw [← f9] at p3
  rw [← f9, ← f21] at pl
  have D := Result.digits d.same d.keeps hn
  refine wp_ite (fun h0 => ?_) fun h0 => wp_seq (wp_need fun hb => wp_seq (wp_set ?_)) <;> evloc [g19] at h0
  · subst h0
    have S₂ := free_step I₁ D
    refine wp_newnum hp hi (fun F => (S₁ F).trans (S₂ F) (Nat.le_refl _)) p1 (by unfold placeOf at pl; omega) p3 (fun m₃ l₄ S₃ K off g c0 p3 => ?_)
      fun m₄ l' ⟨G₄, S₄, h⟩ => ⟨G₄, S₄, fun _ => h⟩
    have K := (S₂ 0).grow.trans K
    have en : nav m₃ = nav m₁ := (off .gl (by decide) 1).trans (d.same _ _ (by simp))
    have g9 := g 9 (by decide) (by decide) (by decide); have g10 := g 10 (by decide) (by decide) (by decide)
    have g21 := g 21 (by decide) (by decide) (by decide)
    have g' : ∀ y, y < 3 ∨ 17 < y ∧ y < 22 → l₄ y = l₁ y := fun y h => (g y (by omega) (by omega) (by omega)).trans (f' y (by omega))
    rw [← g9, ← g10] at p3
    refine wp_mono (Q' := fun m' l' => NumPost B m₃ G₁ (opval o x y w) m' (l' 0)) ?_ fun _ _ h => NumPost.is S₃ h
    refine wp_ite (fun hs => ?_) fun hs => ?_ <;> evloc [g21] at hs
    · obtain ⟨-, z1, z2⟩ := pl.resolve_right (by omega)
      refine wp_placednum hi (S₃ 0).inv (o := o) ?_ ?_ ?_ ((g' 18 (by omega)).trans e18) ho e ((g 16 (by decide) (by decide) (by decide)).trans (f16.trans en.symm))
        (by omega) (by rw [g9, g21]; exact z1) (by omega) p3
      · rw [g' 0 (by omega)]; exact hx'.grow K
      · rw [g' 1 (by omega)]; exact hy'.grow K
      · rw [g' 2 (by omega)]; exact hw'.grow K
    · exact wp_ownnum hi (S₃ 0).inv (by unfold placeOf at pl; omega) (by omega) p3
  · have hv := ((hv h0).grow (S₁ 0).grow)
    have S₂ := free_step I₁ D
    have hv := hv.grow (S₂ 0).grow
    have hb' : rd m₂ .vb v = 2 ^ 31 + l₃ 10 := by evloc [g19] at hb; rw [hb]; unfold placeOf at pl; omega
    have en : nav m₂ = nav m₁ := d.same _ _ (by simp)
    refine wp_ite (fun hs => wp_seq (wp_store (wp_store ?_))) fun hs => wp_seq (wp_store (wp_store ?_)) <;> evloc [g19] at hs ⊢
    · obtain ⟨-, z1, z2⟩ := pl.resolve_right (by omega)
      have eo : ((15 * 2 ^ 28 + 2 ^ 27) + l₃ 21) % 2 ^ 64 = ownerOf (l₃ 21) := by unfold ownerOf; omega
      rw [eo]
      have S₃ := owns_step (S₂ 0).inv hv hb' p3 (.inl ⟨_, hs, z1, Nat.le_trans p2 z2, rfl⟩)
      exact ⟨G₁, fun F => ((S₁ F).trans (S₂ F) (Nat.le_refl _)).trans (S₃ F) (Nat.le_refl _), fun h => absurd h h0⟩
    · obtain ⟨-, z1, z2⟩ := pl.resolve_left (by omega)
      rw [Nat.mod_eq_of_lt (by omega : l₃ 9 + l₃ 10 < 2 ^ 64)]
      have S₃ := owns_step (S₂ 0).inv hv hb' p3 (.inr ⟨by omega, by omega, rfl⟩)
      exact ⟨G₁, fun F => ((S₁ F).trans (S₂ F) (Nat.le_refl _)).trans (S₃ F) (Nat.le_refl _), fun h => absurd h h0⟩

theorem dig_ok (hX : X .dig = digP) (hm : ∀ j < n, RecipeSpec B (prog X) j) : DigSpec B (prog X) n := by
  intro m G v k hI hv
  show wp (prog X) _ n (X .dig) _ _ _
  rw [hX]
  refine wp_when (fun hb => ?_) fun _ => ⟨G, fun F => .refl hI F⟩
  have hb : 2 ^ 31 ≤ rd m .vb v := Nat.not_lt.mp hb
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_when (fun _ => ?_) fun _ => ⟨G, fun F => .refl hI F⟩))))))
  obtain ⟨h1, x, y, w, hx, hy, hw, e⟩ := hv.recipe hI hb
  have hn := hI.nav
  refine call_of (R := fun m' _ => ∃ G', ∀ F, Step m G B m' G' F) (fun j hj => ?_) fun _ _ h => h
  evloc
  rw [Nat.mod_eq_of_lt (by omega : rd m .va v + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rd m .va v + 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rd m .va v + 3 < 2 ^ 64)]
  exact wp_mono (hm j hj m G _ _ _ x y w _ v hI hx hy hw (rd_lt m .av _) fun _ => e ▸ hv) fun _ _ ⟨G', S, _⟩ => ⟨G', S⟩

/-- The programs of long numbers are in place. -/
structure LongFns (X : Fn → Stmt) : Prop where
  recipe : X .recipe = recipeP
  dig : X .dig = digP
  place : X .place = placeP
  fewer : X .fewer = fewerP

theorem digs_ok (h : LongFns X) (hi : ∀ j < n, InternSpec B (prog X) j) : DigSpec B (prog X) n ∧ RecipeSpec B (prog X) n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have ih := fun j hj => ih j hj fun k hk => hi k (by omega)
    exact ⟨dig_ok h.dig fun j hj => (ih j hj).2, recipe_ok h.recipe h.place h.fewer hi fun j hj => (ih j hj).1⟩

theorem mac_ok (hX : X .mac = macP) (h : LongFns X) (hi : ∀ j < n, InternSpec B (prog X) j) : MacSpec B (prog X) n := by
  intro m G a b c x y w hI hx hy hw
  have sm : ∀ {v k}, IsNum m G v k → rd m .vb v = 0 → k = rd m .va v ∧ k < 2 ^ 32 := fun hv h => by
    have h1 := (hv.value hI (by omega)).1
    rw [num, ite_eq_left h] at h1; exact ⟨h1, h1 ▸ rd_lt m .va _⟩
  show wp (prog X) _ n (X .mac) _ _ _
  rw [hX]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun hc => ?_) fun _ => ?_))))
  · evloc at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    obtain ⟨e1, l1⟩ := sm hx c1
    obtain ⟨e2, l2⟩ := sm hy c2
    obtain ⟨e3, l3⟩ := sm hw c3
    have b : x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [← e1, ← e2, ← e3, show (x * y % 2 ^ 64 + w) % 2 ^ 64 = x * y + w by omega] at c4
    refine call_of (fun k hk => ?_) (R := NumPost B m G (x * y + w)) fun m₂ r h => by simpa only [set, ite_true] using h
    evloc
    rw [← e1, ← e2, ← e3, show (x * y % 2 ^ 64 + w) % 2 ^ 64 = x * y + w by omega]
    exact mksmall (hi k hk) hI c4
  · refine call_of (fun k hk => (digs_ok h fun j hj => hi j (by omega)).2 m G a b c x y w 5 0 hI hx hy hw (by decide) (absurd rfl))
      fun m₂ r ⟨G₂, S, h⟩ => ?_
    have h := h rfl
    simp only [opval, ite_true] at h
    exact ⟨G₂, S, by simpa only [set, ite_true] using h⟩

end Soulgem.R
