module

@[expose] public section

namespace Soulgem

inductive Lv
  | zero
  | succ (a : Lv)
  | max (a b : Lv)
  | imax (a b : Lv)
  | param (i : Nat)
  deriving DecidableEq

namespace Lv

def val (ν : Nat → Nat) : Lv → Nat
  | zero => 0
  | succ a => a.val ν + 1
  | max a b => Nat.max (a.val ν) (b.val ν)
  | imax a b => if b.val ν = 0 then 0 else Nat.max (a.val ν) (b.val ν)
  | param i => ν i

def Occ (i : Nat) : Lv → Prop
  | zero => False
  | succ a => a.Occ i
  | max a b | imax a b => a.Occ i ∨ b.Occ i
  | param j => j = i

def depth : Lv → Nat
  | zero => 0
  | succ a => a.depth + 1
  | max a b | imax a b => Nat.max a.depth b.depth
  | param _ => 1

variable {ν μ : Nat → Nat} {a b : Lv}

theorem val_congr : ∀ {a : Lv}, (∀ i, a.Occ i → ν i = μ i) → a.val ν = a.val μ
  | zero, _ => rfl
  | param _, h => h _ rfl
  | succ a, h => congrArg (· + 1) (val_congr (a := a) h)
  | max a b, h | imax a b, h => by
    simp only [val, val_congr fun i hi => h i (.inl hi), val_congr fun i hi => h i (.inr hi)]

theorem val_mono (h : ∀ i, ν i ≤ μ i) : ∀ a : Lv, a.val ν ≤ a.val μ
  | zero => Nat.le_refl _
  | param _ => h _
  | succ a => Nat.succ_le_succ (val_mono h a)
  | max a b | imax a b => by
    have := val_mono h a; have := val_mono h b
    simp only [val, Nat.max_def]; grind

theorem val_zero (h : ∀ i, ν i = 0 ↔ μ i = 0) : ∀ b : Lv, b.val ν = 0 ↔ b.val μ = 0
  | zero => Iff.rfl
  | param _ => h _
  | succ _ => by simp [val]
  | max a b | imax a b => by
    have := val_zero h a; have := val_zero h b
    simp only [val, Nat.max_def]; grind

def put (u : Nat → Nat) (p x i : Nat) : Nat := if i = p then x else u i

theorem val_put {u : Nat → Nat} {p x N : Nat} (hu : ∀ i, u i ≤ 1) (hx : x ≠ 0) (hN : N ≠ 0) :
    ∀ b : Lv, b.val (put u p N) + x ≤ Nat.max (b.depth + x) (b.val (put u p x) + N)
  | zero => by simp only [val, depth, Nat.max_def]; grind
  | param j => by have := hu j; simp only [val, depth, put, Nat.max_def]; split <;> split <;> omega
  | succ b => by
    have := val_put (p := p) hu hx hN b
    simp only [val, depth, Nat.max_def] at *; grind
  | max a b => by
    have := val_put (p := p) hu hx hN a; have := val_put (p := p) hu hx hN b
    simp only [val, depth, Nat.max_def] at *; grind
  | imax a b => by
    have := val_put (p := p) hu hx hN a; have := val_put (p := p) hu hx hN b
    have z := val_zero (ν := put u p N) (μ := put u p x) (fun i => by simp only [put]; grind) b
    simp only [val, depth, Nat.max_def] at *; grind

def Below (u : Nat → Nat) (a : Lv) (k : Nat) (b : Lv) : Prop := ∀ ν, (∀ i, u i ≤ ν i) → a.val ν + k ≤ b.val ν

def Unless (u : Nat → Nat) (y a : Lv) (k : Nat) (b : Lv) : Prop :=
  ∀ ν, (∀ i, u i ≤ ν i) → y.val ν ≠ 0 → a.val ν + k ≤ b.val ν

section
variable {u : Nat → Nat} {k N : Nat} {x y c : Lv}

theorem below_zero : Below u zero k b ↔ k ≤ b.val u :=
  ⟨fun h => by simpa [val] using h u fun _ => Nat.le_refl _,
    fun h ν hν => by simpa [val] using Nat.le_trans h (val_mono hν b)⟩

theorem below_succ : Below u (succ a) k b ↔ Below u a (k + 1) b := by
  simp only [Below, val, Nat.add_assoc, Nat.add_comm 1 k]

theorem below_max : Below u (max x y) k b ↔ Below u y k b ∧ Below u x k b := by
  constructor
  · intro h; constructor <;> intro ν hν <;> have := h ν hν <;> simp only [val, Nat.max_def] at this <;> grind
  · intro ⟨h1, h2⟩ ν hν
    have := h1 ν hν; have := h2 ν hν
    simp only [val, Nat.max_def]; grind

theorem below_imax : Below u (imax x y) k b ↔ Below u y k b ∧ Unless u y x k b := by
  constructor
  · intro h; constructor <;> intro ν hν <;> have := h ν hν <;> simp only [val, Nat.max_def] at this <;> grind
  · intro ⟨h1, h2⟩ ν hν
    have := h1 ν hν; have := h2 ν hν
    simp only [val, Nat.max_def]; grind

theorem below_param {p : Nat} (hb : b.depth < N) (hu : ∀ i, u i ≤ 1) :
    Below u (param p) k b ↔ (u p = 0 → k ≤ b.val u) ∧ N + k ≤ b.val (put u p N) := by
  constructor
  · refine fun h => ⟨fun h0 => ?_, ?_⟩
    · have := h u fun _ => Nat.le_refl _
      simp only [val, h0] at this; omega
    · have := h (put u p N) fun i => by have := hu i; simp only [put]; split <;> omega
      simpa [val, put] using this
  · intro ⟨h1, h2⟩ ν hν
    by_cases h0 : ν p = 0
    · have := h1 (by have := hν p; omega)
      have := val_mono hν b
      simp only [val]; omega
    · have h3 := val_put (p := p) hu h0 (N := N) (by omega) b
      have h4 := val_mono (ν := put u p (ν p)) (μ := ν) (fun i => by
        simp only [put]; split
        · next h => rw [h]; exact Nat.le_refl _
        · exact hν i) b
      simp only [val, Nat.max_def] at *; grind

theorem unless_of_ne (h : y.val u ≠ 0) : Unless u y x k b ↔ Below u x k b :=
  ⟨fun h' ν hν => h' ν hν (by have := val_mono hν y; omega), fun h' ν hν _ => h' ν hν⟩

theorem unless_zero : Unless u zero x k b := fun _ _ h => absurd rfl h

theorem unless_max : Unless u (max y c) x k b ↔ Unless u y x k b ∧ Unless u c x k b := by
  constructor
  · intro h; constructor <;> intro ν hν h0 <;> refine h ν hν ?_ <;> simp only [val, Nat.max_def] <;> grind
  · intro ⟨h1, h2⟩ ν hν h0
    have := h1 ν hν; have := h2 ν hν
    simp only [val, Nat.max_def] at h0; grind

theorem unless_imax : Unless u (imax y c) x k b ↔ Unless u c x k b := by
  refine forall_congr' fun ν => imp_congr_right fun _ => imp_congr_left (not_congr ?_)
  simp only [val, Nat.max_def]; grind

theorem unless_param {p : Nat} (h : u p = 0) : Unless u (param p) x k b ↔ Below (put u p 1) x k b := by
  constructor
  · intro h' ν hν
    have h1 := hν p
    refine h' ν (fun i => ?_) (by simp only [put, ite_true] at h1; simp only [val]; omega)
    have := hν i
    by_cases e : i = p
    · subst e; omega
    · simpa [put, e] using this
  · intro h' ν hν h0
    refine h' ν fun i => ?_
    simp only [put]; split
    · next e => subst e; simp only [val] at h0; omega
    · exact hν i

end

end Lv

end Soulgem
