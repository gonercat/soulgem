import Soulgem.Compiler.Ev
import Soulgem.Compiler.Quick

/-! Loops that end by their text: a variable goes up to a bound or down to zero in each round. -/

namespace Soulgem.R

/-- All its numbers have 64 bits. -/
def Exp.lits : Exp → Bool
  | lit n => Nat.blt n (2 ^ 64)
  | var _ => true
  | text k a => Nat.ble (8 * k) 64 && a.lits
  | load _ a | shl _ a | shr _ a | low _ a | ctz a | drop a | pop a => a.lits
  | add a b | sub a b | xor a b | mul a b | shrv a b | shlv a b | and a b | or a b => a.lits && b.lits

/-- Its value is below `2 ^ w`; `small`: the locals have 64 bits. -/
def Exp.fits (small : Bool) (w : Nat) : Exp → Bool
  | lit n => Nat.blt n (2 ^ w)
  | load c _ => Nat.ble c.size (2 ^ w)
  | low k a => Nat.ble k w || small && Nat.beq w 64 && a.lits
  | text k _ => Nat.ble (8 * k) w
  | e => small && Nat.beq w 64 && e.lits

def Stmt.changes (x : Nat) : Stmt → Bool
  | set y _ | call y _ _ => Nat.beq x y
  | seq a b | ite _ a b => a.changes x || b.changes x
  | loop _ s => s.changes x
  | _ => false

/-- What a condition with the value `b` says of its parts. -/
def Cnd.gives (p : Bool → Cnd → Bool) : Cnd → Bool → Bool
  | not a, b => a.gives p (!b)
  | and a c, true => a.gives p true || c.gives p true
  | or a c, false => a.gives p false || c.gives p false
  | c, b => p b c

/-- Changed by a number, bits lost or shifted out. -/
def Exp.moves (x : Nat) : Exp → Bool
  | .add (.var z) (.lit _) | .sub (.var z) (.lit _) | .low _ (.add (.var z) (.lit _)) | .low _ (.sub (.var z) (.lit _)) | .drop (.var z)
  | .shr _ (.var z) => Nat.beq z x
  | _ => false

/-- The variables that move in a round, outside its loops. -/
def Stmt.names : Stmt → List Nat
  | seq a b | ite _ a b => a.names.appK b.names
  | set x e => bif e.moves x then [x] else []
  | _ => []

/-- Does not come to its end. -/
def Stmt.dead : Stmt → Bool
  | refuse => true
  | seq a b => a.dead || b.dead
  | ite _ a b => a.dead && b.dead
  | _ => false

/-- The least and the most that a round adds to the lowest `w` bits of `x`, if they do not overflow. -/
def Stmt.adds (w x : Nat) : Stmt → Option (Nat × Nat)
  | set y e => bif Nat.beq x y then (match e with
      | .add (.var z) (.lit k) => bif Nat.beq z x then some (k, k) else none
      | .low v (.add (.var z) (.lit k)) => bif Nat.beq z x && Nat.beq v w then some (k, k) else none
      | _ => none) else some (0, 0)
  | call y _ _ => bif Nat.beq x y then none else some (0, 0)
  | seq a b => (a.adds w x).bind fun p => (b.adds w x).map fun q => (p.1 + q.1, p.2 + q.2)
  | ite _ a b => bif a.dead then b.adds w x else bif b.dead then a.adds w x else
    (a.adds w x).bind fun p => (b.adds w x).map fun q => (bif Nat.ble p.1 q.1 then p.1 else q.1, bif Nat.ble p.2 q.2 then q.2 else p.2)
  | loop _ s => bif s.changes x then none else some (0, 0)
  | _ => some (0, 0)

/-- The value of `x` after a round, if exactly one statement sets it, in every round. -/
def Stmt.sole (x : Nat) : Stmt → Option Exp
  | set y e => bif Nat.beq x y then some e else none
  | seq a b => bif a.changes x then bif b.changes x then none else a.sole x else b.sole x
  | _ => none

/-- `k ≤ x` whenever the condition holds. -/
def Cnd.least (c : Cnd) (x k : Nat) : Bool := c.gives (fun
  | true, .lt (.lit j) (.var z) => Nat.beq z x && Nat.ble k (j + 1)
  | true, .lt _ (.var z) => Nat.beq z x && Nat.ble k 1
  | false, .eq (.var z) (.lit 0) => Nat.beq z x && Nat.ble k 1
  | false, .lt (.var z) (.lit j) => Nat.beq z x && Nat.ble k j
  | _, _ => false) true

/-- The lowest `w` bits of `x` do not overflow with `k` whenever the condition holds. -/
def Cnd.room (small : Bool) (c : Cnd) (x k w : Nat) : Bool := c.gives (fun
  | true, .lt (.lit 0) (.shrv a (.var z)) => Nat.beq z x && Nat.beq w 6 && Nat.blt k 64 && a.fits small (64 - k)
  | true, .lt (.low v (.var z)) (.lit j) => Nat.beq z x && Nat.beq v w && Nat.ble (j + k) (2 ^ w)
  | true, .lt (.var z) (.lit j) => Nat.beq z x && Nat.ble (j + k) (2 ^ w)
  | true, .lt (.var z) e => Nat.beq z x && (Nat.beq k 1 && e.fits small w || Nat.blt k (2 ^ (w - 1)) && e.fits small (w - 1))
  | false, .lt e (.var z) => Nat.beq z x && Nat.blt k (2 ^ (w - 1)) && e.fits small (w - 1)
  | _, _ => false) true

/-- Holds at the start of a statement that comes to its end. -/
def Stmt.first : Stmt → Cnd
  | seq a _ => a.first
  | ite c .skip .refuse => c
  | ite c .refuse .skip => .not c
  | _ => .eq (.lit 0) (.lit 0)

def Cnd.has : Cnd → Cnd → Bool
  | .and a b, d => a.has d || b.has d || C.eqC (.and a b) d
  | c, d => C.eqC c d

/-- Does `x := e` make `x` smaller? `c` holds before the round, `f` before the step. -/
def nearer (c f : Cnd) (x : Nat) : Exp → Bool
  | .sub (.var z) (.lit k) | .low _ (.sub (.var z) (.lit k)) => Nat.beq z x && Nat.blt 0 k && Nat.blt k (2 ^ 64) && (c.least x k || f.least x k)
  | .drop (.var z) => Nat.beq z x && (c.least x 1 || f.least x 1)
  | .shr k (.var z) => Nat.beq z x && Nat.blt 0 k && (c.least x 1 || f.least x 1)
  | _ => false

/-- In every round `x` goes up below a bound, or down. -/
def Stmt.nears (c : Cnd) (s : Stmt) (x : Nat) : Bool :=
  (s.sole x).any (nearer c s.first x) || [64, 32, 6].anyK fun w => (s.adds w x).any fun p =>
    Nat.blt 0 p.1 && (c.room true x p.2 w || s.first.room false x p.2 w)

/-- A round that goes on to another one ends with a step. -/
def Stmt.last (c : Cnd) (x : Nat) : Stmt → Bool
  | seq a b => !a.changes x && b.last c x
  | ite c' t skip => c.has c' && t.nears c x
  | _ => false

def ends (c : Cnd) (s : Stmt) : Bool := s.names.anyK fun x => s.nears c x || s.last c x

end Soulgem.R

namespace Soulgem.C

open R (Exp Cnd Stmt Fn Mem Loc Out)

variable {P : Fn → Stmt} {m m' : Mem} {l l' : Loc}

theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]

/-! ### Rounds that come nearer to the end -/

def Small (l : Loc) : Prop := ∀ x, l x < 2 ^ 64

theorem Small.set (h : Small l) {x v : Nat} (hv : v < 2 ^ 64) : Small (R.set l x v) := fun y => by unfold R.set; split; exact hv; exact h y

theorem Small.exp (h : Small l) : ∀ {e : Exp}, e.lits = true → e.eval m l < 2 ^ 64
  | .lit n, he => Nat.blt_eq.mp he
  | .var x, _ => h x
  | .load c i, _ => Nat.lt_of_lt_of_le (R.rd_lt m c _) (by cases c <;> decide)
  | .shl .., _ | .add .., _ | .sub .., _ | .mul .., _ | .shlv .., _ => Nat.mod_lt _ (Nat.two_pow_pos 64)
  | .shr k a, he => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (h.exp (e := a) he)
  | .low k a, he => Nat.lt_of_le_of_lt (Nat.mod_le ..) (h.exp (e := a) he)
  | .shrv a b, he => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (h.exp (e := a) (Bool.and_eq_true_iff.mp he).1)
  | .and a b, he => Nat.lt_of_le_of_lt Nat.and_le_left (h.exp (e := a) (Bool.and_eq_true_iff.mp he).1)
  | .or a b, he => Nat.or_lt_two_pow (h.exp (e := a) (Bool.and_eq_true_iff.mp he).1) (h.exp (e := b) (Bool.and_eq_true_iff.mp he).2)
  | .xor a b, he => Nat.xor_lt_two_pow (h.exp (e := a) (Bool.and_eq_true_iff.mp he).1) (h.exp (e := b) (Bool.and_eq_true_iff.mp he).2)
  | .ctz a, _ => Nat.lt_of_le_of_lt (ctz_le _) (by decide)
  | .drop a, he => Nat.xor_lt_two_pow (h.exp (e := a) he) (Nat.mod_lt _ (Nat.two_pow_pos 64))
  | .pop a, _ => Nat.lt_of_le_of_lt (List.length_filter_le ..) (by simp)
  | .text k a, he => Nat.lt_of_lt_of_le (word_lt _ k) (Nat.pow_le_pow_right (by decide) (Nat.ble_eq.mp (Bool.and_eq_true_iff.mp he).1))
where
  ctz_le (a : Nat) : R.ctz a ≤ 64 := by
    unfold R.ctz; cases e : (List.range 64).find? (a.testBit ·) with
    | none => exact Nat.le_refl _
    | some k => have := List.mem_range.mp (List.mem_of_find?_eq_some e); simp; omega
  word_lt (i : Nat) : ∀ k, R.word m i k < 2 ^ (8 * k)
    | 0 => Nat.one_pos
    | k + 1 => by
      have h1 := word_lt i k
      have h2 : m .tx (i % 2 ^ 32 + k) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
      rw [Nat.pow_mul, show 2 ^ 8 = 256 from rfl] at *
      have h3 := Nat.mul_le_mul_right (256 ^ k) (Nat.succ_le_of_lt h2)
      show R.word m i k + m .tx (i % 2 ^ 32 + k) % 256 * 256 ^ k < _
      have h4 : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h4]; rw [Nat.succ_mul] at h3; exact Nat.lt_of_lt_of_le (by omega) h3

theorem Small.fits {small : Bool} (h : small = true → Small l) {w : Nat} {e : Exp} (he : e.fits small w = true) : e.eval m l < 2 ^ w := by
  unfold Exp.fits at he
  split at he
  · exact Nat.blt_eq.mp he
  · exact Nat.lt_of_lt_of_le (R.rd_lt ..) (Nat.ble_eq.mp he)
  · next k a =>
    rcases Bool.or_eq_true_iff.mp he with he | he
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by decide) (Nat.ble_eq.mp he))
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h1
      rw [beq_iff.mp h1]; exact (h h0).exp (e := .low k a) h2
  · exact Nat.lt_of_lt_of_le (Small.exp.word_lt _ _) (Nat.pow_le_pow_right (by decide) (Nat.ble_eq.mp he))
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h1
    rw [beq_iff.mp h1]; exact (h h0).exp h2

theorem gives_ok {p : Bool → Cnd → Bool} {Q : Prop} (hp : ∀ b c, p b c = true → (c.holds m l ↔ b = true) → Q) :
    ∀ {c : Cnd} {b : Bool}, c.gives p b = true → (c.holds m l ↔ b = true) → Q := by
  intro c
  induction c with
  | not a ih => intro b h hc; exact ih (b := !b) h (by cases b <;> simp_all [Cnd.holds])
  | and a c iha ihc =>
    intro b h hc
    cases b with
    | false => exact hp _ _ h hc
    | true =>
      obtain ⟨h1, h2⟩ := hc.mpr rfl
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact iha h (iff_of_true h1 rfl)
      · exact ihc h (iff_of_true h2 rfl)
  | or a c iha ihc =>
    intro b h hc
    cases b with
    | true => exact hp _ _ h hc
    | false =>
      have hn : ¬ _ := fun e => Bool.false_ne_true (hc.mp e)
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact iha h (iff_of_false (fun e => hn (.inl e)) nofun)
      · exact ihc h (iff_of_false (fun e => hn (.inr e)) nofun)
  | _ => intro b h hc; exact hp _ _ h hc

theorem least_ok {c : Cnd} {x k : Nat} (h : c.least x k = true) (hc : c.holds m l) : k ≤ l x := by
  refine gives_ok (fun b c h hc => ?_) h (iff_of_true hc rfl)
  split at h <;> simp only [Bool.and_eq_true, beq_iff, Nat.ble_eq, Cnd.holds, Exp.eval, Bool.false_eq_true, iff_true, iff_false] at h hc <;>
    first | (obtain ⟨rfl, h⟩ := h; omega) | cases h

theorem room_ok {small : Bool} {c : Cnd} {x k w : Nat} (hs : small = true → Small l) (h : c.room small x k w = true) (h0 : 0 < w) (hc : c.holds m l) : l x % 2 ^ w + k < 2 ^ w := by
  have two : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩; rw [Nat.pow_succ]; simp; omega
  refine gives_ok (fun b c h hc => ?_) h (iff_of_true hc rfl)
  split at h <;> simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff, Nat.blt_eq, Cnd.holds, Exp.eval, Bool.false_eq_true, iff_true, iff_false] at h hc
  · obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h'⟩ := h
    have h2 := Small.fits (m := m) hs h'
    rename_i a z
    have h3 : 2 ^ (l z % 64) ≤ a.eval m l := (Nat.div_pos_iff.mp hc).2
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt h3 h2)
    show l z % 64 + k < 64; omega
  · obtain ⟨⟨rfl, rfl⟩, h'⟩ := h; have := Nat.ble_eq.mp h'; omega
  · obtain ⟨rfl, h'⟩ := h; have := Nat.ble_eq.mp h'; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le ..) _) (by omega)
  · refine Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le ..) _) ?_
    obtain ⟨rfl, ⟨rfl, h'⟩ | ⟨h1, h'⟩⟩ := h <;> have := Small.fits (m := m) hs h' <;> omega
  · refine Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le ..) _) ?_
    obtain ⟨⟨rfl, h1⟩, h'⟩ := h; have := Small.fits (m := m) hs h'; omega

theorem Ev.kept {x : Nat} : ∀ {s : Stmt}, s.changes x = false → ∀ {k : Nat} {m : Mem} {l : Loc}, s.exec P k m l = .go m' l' → l' x = l x := by
  intro s
  induction s generalizing m' l' with
  | skip | refuse | store => intro _ k m l h; cases k <;> cases h <;> rfl
  | set y e | call y f as =>
    intro hs k m l h
    have : x ≠ y := fun e => by subst e; simp [Stmt.changes] at hs
    cases k with
    | zero => cases h
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at h
      first
        | (cases h; exact if_neg this)
        | (split at h <;> first | (cases h; exact if_neg this) | (next hr => exact absurd h (hr _ _)))
  | seq a b iha ihb =>
    intro hs k m l h
    have hs := Bool.or_eq_false_iff.mp hs
    cases k with
    | zero => cases h
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at h
      split at h
      · next e => exact (ihb hs.2 (k := k + 1) h).trans (iha hs.1 (k := k + 1) e)
      · next r hr => exact absurd h (hr _ _)
  | ite c a b iha ihb =>
    intro hs k m l h
    have hs := Bool.or_eq_false_iff.mp hs
    cases k with
    | zero => cases h
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at h
      split at h
      · exact iha hs.1 (k := k + 1) h
      · exact ihb hs.2 (k := k + 1) h
  | loop c a ih =>
    intro hs k
    induction k with
    | zero => intro m l h; cases h
    | succ k ihk =>
      intro m l h
      simp only [Stmt.exec, Stmt.step] at h
      split at h
      · split at h
        · next e => exact (ihk h).trans (ih hs (k := k + 1) e)
        · next r hr => exact absurd h (hr _ _)
      · cases h; rfl

theorem sole_ok {x : Nat} {e : Exp} : ∀ {s : Stmt}, s.sole x = some e → ∀ {k : Nat} {m : Mem} {l : Loc}, s.exec P k m l = .go m' l' →
    ∃ m₁ l₁, l₁ x = l x ∧ l' x = e.eval m₁ l₁ := by
  intro s
  induction s generalizing m' l' with
  | set y a =>
    intro hs k m l h
    unfold Stmt.sole at hs
    cases hb : Nat.beq x y with
    | false => rw [hb] at hs; cases hs
    | true =>
      rw [hb] at hs; cases hs; cases beq_iff.mp hb
      cases k <;> cases h
      exact ⟨_, _, rfl, if_pos rfl⟩
  | seq a b iha ihb =>
    intro hs k m l h
    unfold Stmt.sole at hs
    cases k with
    | zero => cases h
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at h
      split at h
      · next e1 =>
        cases ha : a.changes x with
        | true =>
          rw [ha] at hs
          cases hb : b.changes x with
          | true => rw [hb] at hs; cases hs
          | false =>
            rw [hb] at hs
            obtain ⟨m₁, l₁, h1, h2⟩ := iha hs (k := k + 1) e1
            exact ⟨m₁, l₁, h1, (Ev.kept hb (k := k + 1) h).trans h2⟩
        | false =>
          rw [ha] at hs
          obtain ⟨m₁, l₁, h1, h2⟩ := ihb hs (k := k + 1) h
          exact ⟨m₁, l₁, h1.trans (Ev.kept ha (k := k + 1) e1), h2⟩
      · next r hr => exact absurd h (hr _ _)
  | _ => intro hs; cases hs

theorem first_ok : ∀ {s : Stmt} {k : Nat} {m m' : Mem} {l l' : Loc}, s.exec P k m l = .go m' l' → s.first.holds m l
  | .seq a b, k, m, m', l, l', h => by
    cases k with
    | zero => cases h
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at h
      split at h
      · next e => exact first_ok (s := a) (k := k + 1) e
      · next r hr => exact absurd h (hr _ _)
  | .ite c a b, k, m, m', l, l', h => by
    cases k with
    | zero => cases h
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at h
      unfold Stmt.first
      split <;> first
        | rfl
        | (next e => cases e; done)
        | (next e => cases e; simp only [Stmt.step] at h; split at h <;> simp_all [Cnd.holds])
  | .skip, _, _, _, _, _, _ | .refuse, _, _, _, _, _, _ | .set .., _, _, _, _, _, _ | .store .., _, _, _, _, _, _
  | .loop .., _, _, _, _, _, _ | .call .., _, _, _, _, _, _ => rfl

theorem drop_lt {a : Nat} (h0 : 0 < a) (h : a < 2 ^ 64) : a ^^^ (2 ^ R.ctz a % 2 ^ 64) < a := by
  have h0 : a % 2 ^ 64 ≠ 0 := by rw [Nat.mod_eq_of_lt h]; omega
  have h1 := R.drop_testBit h0
  have e : (a ^^^ (2 ^ R.ctz a % 2 ^ 64)) &&& a = a ^^^ (2 ^ R.ctz a % 2 ^ 64) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and]
    cases hj : (a ^^^ (2 ^ R.ctz a % 2 ^ 64)).testBit j with
    | false => rfl
    | true => rw [((h1 j).mp hj).1]; rfl
  refine Nat.lt_of_le_of_ne (e ▸ Nat.and_le_right) fun h => ?_
  exact ((h1 (R.ctz a)).mp (h.symm ▸ (R.ctz_spec h0).1)).2 rfl

theorem dead_ok : ∀ {s : Stmt}, s.dead = true → ∀ {k : Nat} {m m' : Mem} {l l' : Loc}, s.exec P k m l ≠ .go m' l' := by
  intro s
  induction s with
  | refuse => intro _ k m m' l l' h; cases k <;> cases h
  | seq a b iha ihb =>
    intro hs k m m' l l' h
    cases k with
    | zero => cases h
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at h
      split at h
      · next e => exact (Bool.or_eq_true_iff.mp hs).elim (fun h => iha h (k := k + 1) e) fun h' => ihb h' (k := k + 1) h
      · next r hr => exact absurd h (hr _ _)
  | ite c a b iha ihb =>
    intro hs k m m' l l' h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
    cases k with
    | zero => cases h
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at h
      split at h
      · exact iha h1 (k := k + 1) h
      · exact ihb h2 (k := k + 1) h
  | _ => intro hs; cases hs

theorem adds_ok {w x : Nat} (hw : w ≤ 64) : ∀ {s : Stmt} {p : Nat × Nat}, s.adds w x = some p → ∀ {k : Nat} {m m' : Mem} {l l' : Loc},
    s.exec P k m l = .go m' l' → l x % 2 ^ w + p.2 < 2 ^ w → ∃ d, p.1 ≤ d ∧ d ≤ p.2 ∧ l' x % 2 ^ w = l x % 2 ^ w + d := by
  have up {a k : Nat} (h : a % 2 ^ w + k < 2 ^ w) : (a + k) % 2 ^ 64 % 2 ^ w = a % 2 ^ w + k := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw), Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left ..) h), Nat.mod_eq_of_lt h]
  have zero {s : Stmt} (h : s.changes x = false) {p : Nat × Nat} (hp : some (0, 0) = some p) {k : Nat} {m m' : Mem} {l l' : Loc}
      (hr : s.exec P k m l = .go m' l') : ∃ d, p.1 ≤ d ∧ d ≤ p.2 ∧ l' x % 2 ^ w = l x % 2 ^ w + d := by
    cases hp; exact ⟨0, Nat.le_refl _, Nat.le_refl _, congrArg (· % 2 ^ w) (Ev.kept h hr)⟩
  intro s
  induction s with
  | skip | refuse | store => intro p hp k m m' l l' hr _; exact zero rfl hp hr
  | call y f as =>
    intro p hp k m m' l l' hr _
    unfold Stmt.adds at hp
    cases hb : Nat.beq x y with
    | true => rw [hb] at hp; cases hp
    | false => rw [hb] at hp; exact zero (s := .call y f as) hb hp hr
  | loop c s =>
    intro p hp k m m' l l' hr _
    unfold Stmt.adds at hp
    cases hb : s.changes x with
    | true => rw [hb] at hp; cases hp
    | false => rw [hb] at hp; exact zero (s := .loop c s) hb hp hr
  | set y e =>
    intro p hp k m m' l l' hr hl
    unfold Stmt.adds at hp
    cases hb : Nat.beq x y with
    | false => rw [hb] at hp; exact zero (s := .set y e) hb hp hr
    | true =>
      rw [hb] at hp; cases beq_iff.mp hb
      have hr : l' = R.set l x (e.eval m l) := by cases k <;> cases hr; rfl
      subst hr
      simp only [cond_true] at hp
      split at hp
      · next z k =>
        cases h1 : Nat.beq z x with
        | false => rw [h1] at hp; cases hp
        | true =>
          rw [h1] at hp; cases hp; cases beq_iff.mp h1
          exact ⟨k, Nat.le_refl _, Nat.le_refl _, by simp only [R.set, if_true, Exp.eval]; exact up hl⟩
      · next v z k =>
        cases h1 : Nat.beq z x && Nat.beq v w with
        | false => rw [h1] at hp; cases hp
        | true =>
          rw [h1] at hp; cases hp
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
          cases beq_iff.mp h1; cases beq_iff.mp h2
          exact ⟨k, Nat.le_refl _, Nat.le_refl _, by
            simp only [R.set, if_true, Exp.eval]
            rw [Nat.mod_mod, up hl]⟩
      · cases hp
  | seq a b iha ihb =>
    intro p hp k m m' l l' hr hl
    obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨r, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
    cases k with
    | zero => cases hr
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at hr
      split at hr
      · next e =>
        simp only at hl
        obtain ⟨d, d1, d2, d3⟩ := iha h1 (k := k + 1) e (by omega)
        obtain ⟨d', d4, d5, d6⟩ := ihb h3 (k := k + 1) hr (by omega)
        exact ⟨d + d', Nat.add_le_add d1 d4, Nat.add_le_add d2 d5, by omega⟩
      · next r hr' => exact absurd hr (hr' _ _)
  | ite c a b iha ihb =>
    intro p hp k m m' l l' hr hl
    unfold Stmt.adds at hp
    have arm : a.exec P k m l = .go m' l' ∨ b.exec P k m l = .go m' l' := by
      cases k with
      | zero => cases hr
      | succ k => simp only [Stmt.exec, Stmt.step] at hr ⊢; split at hr; exact .inl hr; exact .inr hr
    cases ha : a.dead with
    | true => rw [ha] at hp; exact ihb hp (arm.resolve_left (dead_ok ha)) hl
    | false =>
      cases hb : b.dead with
      | true => rw [ha, hb] at hp; exact iha hp (arm.resolve_right (dead_ok hb)) hl
      | false =>
        rw [ha, hb] at hp
        obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.mp hp
        obtain ⟨r, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
        have min : (bif Nat.ble q.1 r.1 then q.1 else r.1) ≤ q.1 ∧ (bif Nat.ble q.1 r.1 then q.1 else r.1) ≤ r.1 := by
          cases h : Nat.ble q.1 r.1 with
          | true => exact ⟨Nat.le_refl _, Nat.ble_eq.mp h⟩
          | false => have := mt Nat.ble_eq.mpr (Bool.eq_false_iff.mp h); simp only [cond_false]; omega
        have max : q.2 ≤ (bif Nat.ble q.2 r.2 then r.2 else q.2) ∧ r.2 ≤ (bif Nat.ble q.2 r.2 then r.2 else q.2) := by
          cases h : Nat.ble q.2 r.2 with
          | true => exact ⟨Nat.ble_eq.mp h, Nat.le_refl _⟩
          | false => have := mt Nat.ble_eq.mpr (Bool.eq_false_iff.mp h); simp only [cond_false]; omega
        rcases arm with h | h
        · obtain ⟨d, d1, d2, d3⟩ := iha h1 h (Nat.lt_of_le_of_lt (Nat.add_le_add_left max.1 _) hl)
          exact ⟨d, Nat.le_trans min.1 d1, Nat.le_trans d2 max.1, d3⟩
        · obtain ⟨d, d1, d2, d3⟩ := ihb h3 h (Nat.lt_of_le_of_lt (Nat.add_le_add_left max.2 _) hl)
          exact ⟨d, Nat.le_trans min.2 d1, Nat.le_trans d2 max.2, d3⟩

/-- A number that the step `s` makes smaller; `c` holds in `l`, before the round. -/
theorem nears_ok {c : Cnd} {s : Stmt} {x : Nat} (h : s.nears c x = true) :
    ∃ ν : Nat → Nat, ∀ {m l m₀ l₀ m' l'}, Small l → c.holds m l → l₀ x = l x → Ev P s m₀ l₀ (.go m' l') → ν (l' x) < ν (l x) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases he : s.sole x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have h : R.nearer c s.first x e = true := h
      suffices H : ∀ {m l m₀ l₀ m₁ l₁}, Small l → c.holds m l → s.first.holds m₀ l₀ → l₀ x = l x → l₁ x = l x → e.eval m₁ l₁ < l x from
        ⟨fun a => a, fun {m l m₀ l₀ m' l'} hs hc h0 ⟨_, k, hk⟩ => by
          obtain ⟨m₁, l₁, h1, h2⟩ := sole_ok he hk
          show l' x < l x
          rw [h2]; exact H (m₁ := m₁) hs hc (first_ok hk) h0 (h1.trans h0)⟩
      intro m l m₀ l₀ m₁ l₁ hs hc hf h0 h1
      have least {k : Nat} (h : (c.least x k || s.first.least x k) = true) : k ≤ l x :=
        (Bool.or_eq_true_iff.mp h).elim (fun h => least_ok h hc) fun h => h0 ▸ least_ok h hf
      have hx := hs x
      have sub {z k : Nat} (h : (Nat.beq z x && Nat.blt 0 k && Nat.blt k (2 ^ 64) && (c.least x k || s.first.least x k)) = true) :
          (Exp.sub (.var z) (.lit k)).eval m₁ l₁ < l x := by
        simp only [Bool.and_eq_true, beq_iff, Nat.blt_eq] at h
        obtain ⟨⟨⟨rfl, h2⟩, h64⟩, h⟩ := h
        have := least h
        simp only [Exp.eval, h1]; omega
      unfold R.nearer at h
      split at h
      · exact sub h
      · exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (sub h)
      · obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h
        cases beq_iff.mp h2
        have := least h3
        simp only [Exp.eval, h1]; exact drop_lt this hx
      · simp only [Bool.and_eq_true, beq_iff, Nat.blt_eq] at h
        obtain ⟨⟨rfl, h2⟩, h⟩ := h
        simp only [Exp.eval, h1]
        exact Nat.div_lt_self (least h) (Nat.one_lt_two_pow (by omega))
      · cases h
  · obtain ⟨w, hw, h⟩ := List.anyK_eq_true.mp h
    have hw : 0 < w ∧ w ≤ 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega
    cases ha : s.adds w x with
    | none => rw [ha] at h; cases h
    | some p =>
      rw [ha] at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (show (Nat.blt 0 p.1 && (c.room true x p.2 w || s.first.room false x p.2 w)) = true from h)
      refine ⟨fun a => 2 ^ w - a % 2 ^ w, fun {m l m₀ l₀ m' l'} hs hc h0 ⟨_, k, hk⟩ => ?_⟩
      have hl : l x % 2 ^ w + p.2 < 2 ^ w := (Bool.or_eq_true_iff.mp h2).elim (fun h => room_ok (fun _ => hs) h hw.1 hc)
        fun h => h0 ▸ room_ok (small := false) nofun h hw.1 (first_ok hk)
      obtain ⟨d, d1, d2, d3⟩ := adds_ok hw.2 ha hk (h0 ▸ hl)
      have := Nat.blt_eq.mp h1
      rw [h0] at d3
      show 2 ^ w - l' x % 2 ^ w < 2 ^ w - l x % 2 ^ w
      omega

theorem conj_ok {c' : Cnd} : ∀ {c : Cnd}, c.has c' = true → c.holds m l → c'.holds m l
  | .and a b, h, hc => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (Bool.or_eq_true_iff.mp h).elim (fun h => conj_ok h hc.1) fun h => conj_ok h hc.2
    · exact eqC_eq h ▸ hc
  | .eq _ _, h, hc | .lt _ _, h, hc | .or _ _, h, hc | .not _, h, hc => eqC_eq h ▸ hc

theorem last_ok {c : Cnd} {x : Nat} : ∀ {s : Stmt}, s.last c x = true → ∃ ν : Nat → Nat, ∀ {k m l m₀ l₀ m' l'}, Small l → c.holds m l →
    l₀ x = l x → s.exec P k m₀ l₀ = .go m' l' → c.holds m' l' → ν (l' x) < ν (l x)
  | .seq a b, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ν, hν⟩ := last_ok h2
    refine ⟨ν, fun {k m l m₀ l₀ m' l'} hs hc h0 hr hc' => ?_⟩
    cases k with
    | zero => cases hr
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at hr
      split at hr
      · next e => exact hν (k := k + 1) hs hc ((Ev.kept (Bool.not_eq_true' _ ▸ h1) (k := k + 1) e).trans h0) hr hc'
      · next r hr' => exact absurd hr (hr' _ _)
  | .ite c' t .skip, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ν, hν⟩ := nears_ok (P := P) h2
    refine ⟨ν, fun {k m l m₀ l₀ m' l'} hs hc h0 hr hc' => ?_⟩
    cases k with
    | zero => cases hr
    | succ k =>
      simp only [Stmt.exec, Stmt.step] at hr
      split at hr
      · exact hν hs hc h0 ⟨nofun, k + 1, hr⟩
      · next h => cases hr; exact absurd (conj_ok h1 hc') h

open Classical in
/-- A number that gets smaller in each round. -/
theorem ends_ok {c : Cnd} {s : Stmt} (h : R.ends c s = true) :
    ∃ μ : Mem → Loc → Nat, ∀ {m l m' l'}, Small l → c.holds m l → Ev P s m l (.go m' l') → μ m' l' < μ m l := by
  obtain ⟨x, -, h⟩ := List.anyK_eq_true.mp h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨ν, hν⟩ := nears_ok (P := P) h
    exact ⟨fun _ l => ν (l x), fun hs hc hv => hν hs hc rfl hv⟩
  · obtain ⟨ν, hν⟩ := last_ok (P := P) h
    refine ⟨fun m l => if c.holds m l then ν (l x) + 1 else 0, fun {m l m' l'} hs hc ⟨_, k, hk⟩ => ?_⟩
    simp only [if_pos hc]
    split
    · next hc' => have := hν hs hc rfl hk hc'; omega
    · exact Nat.succ_pos _

end Soulgem.C
