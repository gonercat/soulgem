module

public import Soulgem.Checker.Evaluate.Spec

/-! Numbers of any size. A number is a literal leaf: its field, its digits in the argument cells, or how it was made. -/

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' m'' : Mem} {G G' : Ghost}

omit [Tabs B] in
theorem IsNum.fill {w : Named B} {v k : Nat} (h : IsNum m G v k) : Fill m G w v (.lit (.nat k)) :=
  .leaf (by rw [h.kind]; decide) (by rw [h.kind]; decide) (h.kind.symm ▸ h.leaf) fun _ h => h

theorem IsNum.value (h : Inv m G B) {v k : Nat} (hv : IsNum m G v k) (h2 : rd m .vb v < 2 ^ 31) :
    k = num m (rd m .va v) (rd m .vb v) ∧ (rd m .vb v ≠ 0 → rd m .va v + rd m .vb v ≤ nav m) := by
  cases h.nums _ _ _ hv.leaf with
  | own _ h3 h4 => exact ⟨by simpa using h3, h4⟩
  | made h3 => omega

theorem IsNum.recipe (h : Inv m G B) {v k : Nat} (hv : IsNum m G v k) (h2 : 2 ^ 31 ≤ rd m .vb v) : Recipe m G (rd m .va v) k := by
  cases h.nums _ _ _ hv.leaf with
  | own h3 => omega
  | made _ h3 h4 => cases h3; exact h4

/-- The number at `a`, `k` becomes a leaf; its cells are in use from now on. -/
def Ghost.num (G : Ghost) (a k v : Nat) : Ghost :=
  { G with leaf := fun q i j => if q = 2 ∧ i = a ∧ j = k then some (.lit (.nat v)) else G.leaf q i j }

/-- Every place is left alone, or its owner is nobody or `r`. -/
def PlacesKept (r : Nat) (m m' : Mem) : Prop := ∀ s < 1024, rd m' .av (ownerOf s) = 0 ∨ rd m' .av (ownerOf s) = r ∨
  rd m' .av (ownerOf s) = rd m .av (ownerOf s) ∧ ∀ i < 2 ^ 17, rd m' .av (placeOf s + i) = rd m .av (placeOf s + i)

/-- `m'` differs in free cells of arguments, their count, and the cell `vm` of number `r`. -/
structure Digits (r : Nat) (m m' : Mem) : Prop where
  same : ∀ c i, (c = .av → i % 2 ^ 32 < nav m) → (c = .gl → i % 2 ^ 32 ≠ 1) → (c = .vm → i % 2 ^ 32 ≠ r) → rd m' c i = rd m c i
  places : PlacesKept r m m'
  nav : R.nav m ≤ R.nav m' ∧ R.nav m' ≤ TOP

theorem digit_grow (hI : Inv m G B) {r : Nat} (D : Digits r m m') (L : G.Le G') : Grow m G m' G' := by
  have e : ∀ c, c ≠ .av → c ≠ .gl → c ≠ .vm → ∀ i, rd m' c i = rd m c i := fun c h1 h2 h3 i =>
    D.same c i (absurd · h1) (absurd · h2) (absurd · h3)
  have ne : ∀ {c : Col} {L : List Col}, c ∈ L → Col.av ∉ L → Col.gl ∉ L → Col.vm ∉ L → ∀ i, rd m' c i = rd m c i :=
    fun hc h h' h'' => e _ (by rintro rfl; exact h hc) (by rintro rfl; exact h' hc) (by rintro rfl; exact h'' hc)
  exact ⟨L, Nat.le_of_eq (D.same .gl 0 (by simp) (by simp) (by simp)).symm, D.nav.1, fun _ c hc => ne hc (by decide) (by decide) (by decide) _,
    fun h => D.same _ _ (fun _ => by have := hI.nav; omega) (by simp) (by simp),
    fun c hc => ne hc (by decide) (by decide) (by decide), fun _ => e _ (by decide) (by decide) (by decide) _⟩

theorem digit_step (hI : Inv m G B) {r : Nat} (D : Digits r m m') (L : G.Le G') (hG : G.Same G') (hh : G'.hist = G.hist)
    (hl : ∀ a b t, G'.leaf 2 a b = some t → G.leaf 2 a b = some t ∨ NumLeaf m' G' a b t)
    (hr : Is m r → kind m r = 2 ∧ DigsAt m' G' r) : ∀ F, Step m G B m' G' F := by
  have K := digit_grow hI D L
  have e : ∀ c, c ≠ .av → c ≠ .gl → c ≠ .vm → ∀ i, rd m' c i = rd m c i := fun c h1 h2 h3 i =>
    D.same c i (absurd · h1) (absurd · h2) (absurd · h3)
  have g : ∀ i < 2 ^ 32, i ≠ 1 → rd m' .gl i = rd m .gl i := fun i h h' => D.same _ i (by simp) (fun _ => by omega) (by simp)
  have ne : ∀ {c : Col} {L : List Col}, c ∈ L → Col.av ∉ L → Col.gl ∉ L → Col.vm ∉ L → ∀ i, rd m' c i = rd m c i :=
    fun hc h h' h'' => e _ (by rintro rfl; exact h hc) (by rintro rfl; exact h' hc) (by rintro rfl; exact h'' hc)
  have e0 : nv m' = nv m := g 0 (by decide) (by decide)
  have e2 : ser m' = ser m := g 2 (by decide) (by decide)
  have e3 : vsp m' = vsp m := g 3 (by decide) (by decide)
  have e4 : epoch m' = epoch m := g 4 (by decide) (by decide)
  have is : ∀ v, Is m' v → Is m v := fun v hv => ⟨hv.1, e0 ▸ hv.2⟩
  have at_ : ∀ v, Is m v → DigsAt m' G' v := fun v hv => by
    have h31 := hI.is_lt hv
    by_cases hvr : v = r
    · subst hvr; exact (hr hv).2
    intro h2 n k hn hk
    have hvm : rd m' .vm v = rd m .vm v := D.same _ v (by simp) (by simp) fun _ => by omega
    have k2 := h2
    rw [K.kind hv] at h2; rw [K.vb hv] at hn hk; rw [K.va hv] at hk
    have hk' : G.leaf 2 (rd m .va v) (rd m .vb v) = some (.lit (.nat k)) := by
      cases (hI.vals v hv).shape with
      | leaf _ _ h4 => rw [h2] at h4; rw [h4, ← K.ghost.leaf h4, hk]
      | _ => omega
    rw [hvm]
    have hnav := hI.nav
    refine (hI.digs v hv h2 n k hn hk').imp id fun h => h.imp (fun ⟨a, b⟩ => ⟨Nat.le_trans a D.nav.1, ?_⟩)
      fun ⟨s, a, b, c, d⟩ => ⟨s, a, b, c, fun o => ?_⟩
    · rw [← b]; exact digits_congr fun i hi => K.arg (by omega)
    · rcases D.places s a with p | p | ⟨p, p'⟩
      · exact absurd (o.symm.trans p) (Nat.pos_iff_ne_zero.mp hv.1)
      · exact absurd (o.symm.trans p) hvr
      · rw [← d (p.symm.trans o)]; exact digits_congr fun i hi => by rw [b]; exact p' i (by omega)
  have q : Quiet m m' := ⟨fun c hc => e c (by rintro rfl; exact hc (by decide)) (by rintro rfl; exact hc (by decide)) (by rintro rfl; exact hc (by decide)),
    fun i h1 h2 => g i h2 (by omega), fun c hc v hv => .inl ⟨is v hv, ne hc (by decide) (by decide) (by decide) v⟩⟩
  exact fun F => ⟨hI.next K hG e4 q ⟨Nat.le_of_eq e2.symm, fun _ _ h => .inl (hh ▸ h)⟩ <|
    hI.toCore.step K hG hl (fun v hv => at_ v (is v hv)) (e _ (by decide) (by decide) (by decide)) (e _ (by decide) (by decide) (by decide) 0) (fun v hv => .inl (is v hv))
      (fun _ _ h => .inl (hh ▸ h)) ⟨Nat.le_of_eq e2.symm, e2 ▸ hI.ser⟩ e4 (fun i h1 h2 => g i (by omega) (by omega))
      (fun i => .inl fun c hc => ne hc (by decide) (by decide) (by decide) i)
      (fun v hv => by
        by_cases hvr : v = r
        · subst hvr
          refine .inr fun h => ?_
          have := (hr (is v hv)).1; rw [K.kind (is v hv)] at h; omega
        · exact .inl ⟨is v hv, D.same _ v (by simp) (by simp) fun _ => by have := hI.is_lt (is v hv); omega⟩)
      (fun i => .inl fun c hc => ne hc (by decide) (by decide) (by decide) i)
      (.inl fun c hc => ne hc (by decide) (by decide) (by decide)) D.nav.2 (by rw [e0, g 5 (by decide) (by decide)]; exact hI.nv) (e3 ▸ hI.vsp),
    K, fun i _ => e _ (by decide) (by decide) (by decide) i, fun i _ => e _ (by decide) (by decide) (by decide) i, e3, e4⟩

theorem Digits.free {r : Nat} (h : ∀ c i, (c = .av → i % 2 ^ 32 < R.nav m) → (c = .gl → i % 2 ^ 32 ≠ 1) → (c = .vm → i % 2 ^ 32 ≠ r) → rd m' c i = rd m c i)
    (h1 : R.nav m ≤ R.nav m') (h2 : R.nav m' ≤ TOP) (T : Tops m m') : Digits r m m' :=
  ⟨h, fun s hs => .inr (.inr ⟨T _ (by unfold ownerOf; omega) (by unfold ownerOf; omega),
    fun i hi => T _ (by unfold placeOf; omega) (by unfold placeOf; omega)⟩), h1, h2⟩

/-- Free cells and places change, nothing else. -/
theorem free_step (hI : Inv m G B) (D : Digits 0 m m') : ∀ F, Step m G B m' G F :=
  digit_step hI D (.refl G) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ _ => .inl) fun h => absurd h.1 (Nat.lt_irrefl 0)

theorem Ghost.num_leaf (G : Ghost) (a b k : Nat) : (G.num a b k).leaf 2 a b = some (.lit (.nat k)) := by simp [Ghost.num]

/-- The leaf `a`, `b` is the number `k`; if it was one before, the same. -/
theorem leaf_step (hI : Inv m G B) {a b k : Nat} (D : Digits 0 m m') (ho : ∀ t, G.leaf 2 a b = some t → t = .lit (.nat k))
    (hl : G.Le (G.num a b k) → Grow m G m' (G.num a b k) → NumLeaf m' (G.num a b k) a b (.lit (.nat k))) :
    ∀ F, Step m G B m' (G.num a b k) F := by
  have L : G.Le (G.num a b k) := by
    refine ⟨id, rfl, id, fun {q i j x} h => ?_, id, id, id⟩
    unfold Ghost.num; dsimp only; split
    · next hq => obtain ⟨rfl, rfl, rfl⟩ := hq; rw [ho x h]
    · exact h
  refine digit_step hI D L ⟨rfl, rfl, rfl, rfl, by funext i j; simp [Ghost.num]⟩ rfl (fun i j t h => ?_) fun h => absurd h.1 (Nat.lt_irrefl 0)
  unfold Ghost.num at h; dsimp only at h; split at h
  · next hq => obtain ⟨-, rfl, rfl⟩ := hq; cases h; exact .inr (hl L (digit_grow hI D L))
  · exact .inl h

/-- Digits below the new end. -/
theorem num_step (hI : Inv m G B) {a k : Nat} (D : Digits 0 m m') (h3 : k ≠ 0 → a + k ≤ nav m') (hk : k < 2 ^ 31) :
    ∀ F, Step m G B m' (G.num a k (num m' a k)) F := by
  refine leaf_step hI D (fun t h => ?_) fun _ _ => .own hk rfl h3
  cases hI.nums _ _ _ h with
  | own _ h1 h2 =>
    rw [h1, num_congr fun h0 i hi => D.same _ _ (fun _ => by have := h2 h0; have := hI.nav; omega) (by simp) (by simp)]
  | made h1 => omega

/-- How it was made, in the first free cells. -/
theorem recipe_step (hI : Inv m G B) {b x y w ix iy iw : Nat} (D : Digits 0 m m') (h3 : nav m + 5 ≤ nav m') (hb : 2 ^ 31 ≤ b)
    (hx : IsNum m G ix x) (hy : IsNum m G iy y) (hw : IsNum m G iw w) (c1 : rd m' .av (nav m + 1) = ix)
    (c2 : rd m' .av (nav m + 2) = iy) (c3 : rd m' .av (nav m + 3) = iw) :
    ∀ F, Step m G B m' (G.num (nav m) b (opval (rd m' .av (nav m)) x y w)) F := by
  refine leaf_step hI D (fun t h => ?_) fun _ K => .made hb rfl ⟨h3, x, y, w, c1 ▸ hx.grow K, c2 ▸ hy.grow K, c3 ▸ hw.grow K, rfl⟩
  cases hI.nums _ _ _ h with
  | own h1 => omega
  | made _ _ h1 => have := h1.1; omega

/-- Header of a literal leaf. -/
abbrev litH : Nat := 2 * 2 ^ 28

/-- The value of a number that is a leaf: `intern` with the leaf's fields. -/
theorem mkleaf (hi : InternSpec B (prog X) n) (S : ∀ F, Step m G B m' G' F) {a b k : Nat}
    (hl : G'.leaf 2 a b = some (.lit (.nat k))) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Runs (prog X) n .intern [litH, a, b, 0, 0] m' fun m'' r => ∃ G'', (∀ F, Step m G B m'' G'' F) ∧ Grow m' G' m'' G'' ∧
      IsNum m'' G'' r k ∧ rd m'' .vb r = b ∧ Tops m' m'' := by
  refine wp_mono (hi m' _ litH a b 0 0 (S 0).inv (by decide) (by decide) (by decide) ha hb (by decide)
    (fun j hj => absurd hj (Nat.not_lt_zero j)) fun m₂ v K e1 e2 e3 e4 _ _ => ?_) ?_
  · have e1 : kind m₂ v = 2 := e1
    refine .leaf (by omega) (by omega) (t := .lit (.nat k)) ?_ fun _ h => h
    rw [e1, e3, e4]; exact hl
  · rintro m₂ l₂ ⟨G₂, S₂, h4, h5, -, h6, h7, -, h8⟩
    exact ⟨G₂, fun F => (S F).trans (S₂ F) (Nat.le_refl F), (S₂ 0).grow, ⟨h4, h5, by rw [h6, h7]; exact (S₂ 0).grow.ghost.leaf hl⟩, h7, h8⟩

/-- The value of a number whose digits are written. -/
theorem mknum (hi : InternSpec B (prog X) n) (hI : Inv m G B) {a k : Nat} (D : Digits 0 m m')
    (h3 : k ≠ 0 → a + k ≤ nav m') (ha : a < 2 ^ 32) (hk : k < 2 ^ 31) :
    Runs (prog X) n .intern [litH, a, k, 0, 0] m' fun m'' r => ∃ G', (∀ F, Step m G B m'' G' F) ∧
      IsNum m'' G' r (num m' a k) :=
  wp_mono (mkleaf hi (num_step hI D h3 hk) (Ghost.num_leaf ..) ha (by omega)) fun _ _ ⟨G', S, _, h, _⟩ => ⟨G', S, h⟩

theorem Digits.refl (hI : Inv m G B) (r : Nat) : Digits r m m :=
  .free (fun _ _ _ _ _ => rfl) (Nat.le_refl _) hI.nav fun _ _ _ => rfl

/-- A small number. -/
theorem mksmall (hi : InternSpec B (prog X) n) (hI : Inv m G B) {k : Nat} (hk : k < 2 ^ 32) :
    Runs (prog X) n .intern [litH, k, 0, 0, 0] m fun m'' r => ∃ G', (∀ F, Step m G B m'' G' F) ∧ IsNum m'' G' r k :=
  mknum hi hI (.refl hI 0) (absurd rfl) hk (by decide)

end Soulgem.R
