module

public import Soulgem.Theory.Typing.Close
public import Soulgem.Checker.Read.Template

/-! With bit 30 clear, bits 0 to 29 of a mask are the loose variables. With bit 30 set, bits 14 to 29 bound them and
bits 0 to 13 mark those of the first 14 that occur. Bit 31: there may be level parameters. -/

@[expose] public section

namespace Soulgem.R

structure Vars (k : Nat) (P : Nat → Prop) (Q : Prop) : Prop where
  lt : k < 2 ^ 32
  mask : k.testBit 30 = false → ∀ i, P i ↔ i < 30 ∧ k.testBit i
  wide : k.testBit 30 = true → ∀ i, P i → i < k / 2 ^ 14 % 2 ^ 16 ∧ (i < 14 → k.testBit i)
  plain : k.testBit 31 = false → Q

abbrev Noted (k : Nat) (t : Tree) : Prop := Vars k t.reads (∀ ps us, t.instL ps us = t)

variable {a b k r q : Nat} {P P' : Nat → Prop} {Q Q' : Prop}

theorem Vars.imp (h : Vars k P Q) (hp : ∀ i, P' i ↔ P i) (hq : Q → Q') : Vars k P' Q' :=
  ⟨h.lt, fun e i => (hp i).trans (h.mask e i), fun e i hi => h.wide e i ((hp i).mp hi), fun e => hq (h.plain e)⟩

/-- The number of binary digits. -/
def width (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

theorem width_le {n i : Nat} : width n ≤ i ↔ n < 2 ^ i := by
  unfold width; split
  · next h => exact ⟨fun _ => h ▸ Nat.two_pow_pos i, fun _ => Nat.zero_le _⟩
  · next h => exact Nat.log2_lt h

theorem lt_width {n i : Nat} : i < width n ↔ 2 ^ i ≤ n := by
  rw [← Nat.not_le, width_le, Nat.not_lt]

def range (k : Nat) : Nat := if k.testBit 30 then k / 2 ^ 14 % 2 ^ 16 else width (k % 2 ^ 30)

theorem Vars.range {i : Nat} (h : Vars k P Q) (hi : P i) : i < range k := by
  cases e : k.testBit 30
  · obtain ⟨h1, h2⟩ := (h.mask e i).mp hi
    rw [R.range, e, ite_eq_right (by decide), lt_width]
    exact Nat.ge_two_pow_of_testBit (by rw [Nat.testBit_mod_two_pow, h2, decide_eq_true h1]; rfl)
  · rw [R.range, e, ite_eq_left rfl]; exact (h.wide e i hi).1

theorem range_lt : range k < 2 ^ 16 := by
  unfold range; split
  · omega
  · have : width (k % 2 ^ 30) ≤ 30 := width_le.mpr (by omega)
    omega

theorem Vars.low {i : Nat} (h : Vars k P Q) (hi : P i) (h16 : i < 14) : k.testBit i := by
  cases e : k.testBit 30
  · exact ((h.mask e i).mp hi).2
  · exact (h.wide e i hi).2 h16

def wideMask (b r q : Nat) : Nat := b * 2 ^ 31 + (2 ^ 30 + (r * 2 ^ 14 + q))

theorem Vars.wideMask (hb : b < 2) (hr : r < 2 ^ 16) (hq : q < 2 ^ 14) (h : ∀ i, P i → i < r ∧ (i < 14 → q.testBit i))
    (hp : b = 0 → Q) : Vars (wideMask b r q) P Q := by
  unfold R.wideMask
  refine ⟨by omega, fun e => ?_, fun _ i hi => ?_, fun e => hp ?_⟩
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at e; omega
  · obtain ⟨h1, h2⟩ := h i hi
    refine ⟨by omega, fun h16 => ?_⟩
    have h2 := h2 h16
    have e : (b * 2 ^ 31 + (2 ^ 30 + (r * 2 ^ 14 + q))) % 2 ^ 14 = q := by omega
    rw [← e, Nat.testBit_mod_two_pow, Bool.and_eq_true] at h2; exact h2.2
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at e; omega

theorem Vars.or (hx : Vars a P Q) (hy : Vars b P' Q') (h : (a ||| b).testBit 30 = false) :
    Vars (a ||| b) (fun i => P i ∨ P' i) (Q ∧ Q') := by
  have h' := h
  simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h'
  refine ⟨Nat.or_lt_two_pow hx.lt hy.lt, fun _ i => ?_, fun e => absurd (h.symm.trans e) (by decide), fun e => ?_⟩
  · rw [hx.mask h'.1, hy.mask h'.2, Nat.testBit_or, Bool.or_eq_true, and_or_left]
  · simp only [Nat.testBit_or, Bool.or_eq_false_iff] at e; exact ⟨hx.plain e.1, hy.plain e.2⟩

theorem Vars.same (hx : Vars a P Q) (hy : Vars a P' Q') : Vars a (fun i => P i ∨ P' i) (Q ∧ Q') :=
  ⟨hx.lt, fun e i => by rw [hx.mask e, hy.mask e, or_self], fun e i h => h.elim (hx.wide e i) (hy.wide e i),
    fun e => ⟨hx.plain e, hy.plain e⟩⟩

theorem Vars.wideOr (hx : Vars a P Q) (hy : Vars b P' Q') (h1 : R.range a ≤ r) (h2 : R.range b ≤ r) (hr : r < 2 ^ 16) :
    Vars (R.wideMask ((a ||| b) / 2 ^ 31) r ((a ||| b) % 2 ^ 14)) (fun i => P i ∨ P' i) (Q ∧ Q') := by
  have lt := Nat.or_lt_two_pow hx.lt hy.lt
  refine .wideMask (by omega) hr (by omega) (fun i h => ⟨?_, fun h16 => ?_⟩) fun e => ?_
  · rcases h with h | h
    · exact Nat.lt_of_lt_of_le (hx.range h) h1
    · exact Nat.lt_of_lt_of_le (hy.range h) h2
  · rw [Nat.testBit_mod_two_pow, decide_eq_true h16, Bool.true_and, Nat.testBit_or, Bool.or_eq_true]
    exact h.imp (hx.low · h16) (hy.low · h16)
  · have : (a ||| b).testBit 31 = false := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega
    simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
    exact ⟨hx.plain this.1, hy.plain this.2⟩

def down (k : Nat) : Nat := k % 2 ^ 30 / 2 ^ 1 ||| k / 2 ^ 30 * 2 ^ 30

theorem down_low {i : Nat} (h : i < 30) : (down k).testBit i = (decide (i + 1 < 30) && k.testBit (i + 1)) := by
  rw [down, Nat.testBit_or, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow,
    decide_eq_false (by omega : ¬ 30 ≤ i), Bool.false_and, Bool.or_false]

theorem down_high {i : Nat} (h : 30 ≤ i) : (down k).testBit i = k.testBit i := by
  rw [down, Nat.testBit_or, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow,
    decide_eq_false (by omega : ¬ i + 1 < 30), Bool.false_and, Bool.false_or, decide_eq_true h, Bool.true_and,
    Nat.testBit_div_two_pow, Nat.sub_add_cancel h]

theorem Vars.down (h : Vars k P Q) (hk : k.testBit 30 = false) : Vars (R.down k) (fun i => P (i + 1)) Q := by
  refine ⟨Nat.or_lt_two_pow (by have := h.lt; omega) (by have := h.lt; omega), fun _ i => ?_, fun e => ?_, fun e => ?_⟩
  · rw [h.mask hk]
    by_cases hi : i < 30
    · rw [down_low hi, Bool.and_eq_true, decide_eq_true_eq]; simp only [hi, true_and]
    · exact iff_of_false (fun h => hi (by omega)) fun h => hi h.1
  · rw [down_high (Nat.le_refl 30), hk] at e; cases e
  · rw [down_high (by decide)] at e; exact h.plain e

theorem Vars.none (h : Vars k P Q) (hk : k.testBit 30) (hr : k / 2 ^ 14 % 2 ^ 16 < 2) :
    Vars (k / 2 ^ 31 * 2 ^ 31) (fun i => P (i + 1)) Q := by
  have lt := h.lt
  have z : ∀ i < 31, (k / 2 ^ 31 * 2 ^ 31).testBit i = false := fun i hi => by
    rw [Nat.testBit_mul_two_pow, decide_eq_false (by omega), Bool.false_and]
  refine ⟨by omega, fun _ i => iff_of_false (fun hi => ?_) fun h => ?_, fun e => ?_, fun e => h.plain ?_⟩
  · have := (h.wide hk _ hi).1; omega
  · rw [z i (by omega)] at h; exact absurd h.2 (by decide)
  · rw [z 30 (by decide)] at e; cases e
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at e ⊢; omega

theorem Vars.wideDown (h : Vars k P Q) (hk : k.testBit 30) (hr : k / 2 ^ 14 % 2 ^ 16 = r + 1) (hq : q < 2 ^ 14)
    (hb : ∀ i < 14, i < r → (k % 2 ^ 14 / 2 ^ 1 ||| 2 ^ 13).testBit i → q.testBit i) :
    Vars (R.wideMask (k / 2 ^ 31) r q) (fun i => P (i + 1)) Q := by
  have lt := h.lt
  refine .wideMask (by omega) (by omega) hq (fun i hi => ?_) fun e => h.plain ?_
  · obtain ⟨h1, h2⟩ := h.wide hk _ hi
    refine ⟨by omega, fun h16 => hb i h16 (by omega) ?_⟩
    rw [Nat.testBit_or, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases e : i = 13
    · simp [e]
    · simp [h2 (by omega), show i + 1 < 14 by omega]
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega

variable {c : Nat} {x y z : Tree}

theorem Noted.proj {S : Name} {i : Nat} (hx : Noted a x) : Noted a (.proj S i x) :=
  hx.imp (fun _ => .rfl) fun h ps us => by rw [Tree.instL, h]

theorem Noted.app (h : Vars k (fun i => x.reads i ∨ y.reads i) ((∀ ps us, x.instL ps us = x) ∧ ∀ ps us, y.instL ps us = y)) :
    Noted k (.app x y) := h.imp (fun _ => .rfl) fun h ps us => by rw [Tree.instL, h.1, h.2]

theorem Noted.lam (h : Vars k (fun i => x.reads i ∨ y.reads (i + 1)) ((∀ ps us, x.instL ps us = x) ∧ ∀ ps us, y.instL ps us = y)) :
    Noted k (.lam x y) := h.imp (fun _ => .rfl) fun h ps us => by rw [Tree.instL, h.1, h.2]

theorem Noted.pi (h : Vars k (fun i => x.reads i ∨ y.reads (i + 1)) ((∀ ps us, x.instL ps us = x) ∧ ∀ ps us, y.instL ps us = y)) :
    Noted k (.pi x y) := h.imp (fun _ => .rfl) fun h ps us => by rw [Tree.instL, h.1, h.2]

theorem Noted.letE (h : Vars k (fun i => (x.reads i ∨ y.reads i) ∨ z.reads (i + 1))
    (((∀ ps us, x.instL ps us = x) ∧ ∀ ps us, y.instL ps us = y) ∧ ∀ ps us, z.instL ps us = z)) : Noted k (.letE x y z) :=
  h.imp (fun _ => by simp only [Tree.reads, or_assoc]) fun h ps us => by rw [Tree.instL, h.1.1, h.1.2, h.2]

end Soulgem.R
