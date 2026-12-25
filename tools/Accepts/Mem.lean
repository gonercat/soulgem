import Accepts.Exec

/-! What a system call does to memory: numbers in, numbers out, fresh regions. -/

namespace Soulgem.Accepts

variable {m m' : Mem} {a b n l h : Nat}

theorem bits_shift {N a b w : Nat} : bits (N >>> a) b w = bits N (a + b) w := by
  show (N >>> a >>> b) % 2 ^ w = (N >>> (a + b)) % 2 ^ w; rw [← Nat.shiftRight_add]
theorem bits_below {N i n : Nat} (h : i < n) : bits (N % 2 ^ (8 * n)) (8 * i) 8 = bits N (8 * i) 8 := by
  rw [← Nat.shiftRight_zero (n := N)]; exact (bits_bits (n := N) (s := 0) (by omega)).trans (by rw [Nat.zero_add, Nat.shiftRight_zero])

section
variable {β : Type} {r : β}

def getNumC (m : Mem) : Nat → Nat → Nat → Option Nat
  | 0, n, a => if n ≤ 8 then load m (8 * n) a some else none
  | d + 1, n, a => let h := 8 * 2 ^ d; if n ≤ h then getNumC m d n a else do return 2 ^ (8 * h) * (← getNumC m d (n - h) (a + h)) + (← getNumC m d h a)
def putNumC : Nat → Nat → Nat → Nat → Mem → Option Mem
  | 0, n, a, v, m => if n ≤ 8 then store m (8 * n) a (bits v 0 (8 * n)) some else none
  | d + 1, n, a, v, m => let h := 8 * 2 ^ d; if n ≤ h then putNumC d n a v m else do putNumC d (n - h) (a + h) (v >>> (8 * h)) (← putNumC d h a (v % 2 ^ (8 * h)) m)
def getNumD (m : Mem) (d n a : Nat) (k : Nat → Option β) : Option β := (getNumC m d n a).bind k
def putNumD (d n a v : Nat) (m : Mem) (k : Mem → Option β) : Option β := (putNumC d n a v m).bind k

/-- The `n` bytes at `a` as a number, at most `8 * 2 ^ d`. By halves, so that long numbers are seldom copied. -/
@[implemented_by getNumD] def getNum (m : Mem) : Nat → Nat → Nat → (Nat → Option β) → Option β
  | 0, n, a, k => yes (Nat.ble n 8) (load m (Nat.mul 8 n) a k) none
  | d + 1, n, a, k => force (Nat.mul 8 (Nat.pow 2 d)) fun h => yes (Nat.ble n h) (getNum m d n a k)
    (getNum m d h a fun x => getNum m d (Nat.sub n h) (Nat.add a h) fun y => force (Nat.add (Nat.mul (Nat.pow 2 (Nat.mul 8 h)) y) x) k)
/-- Puts the `n` lowest bytes of `v` at `a`. -/
@[implemented_by putNumD] def putNum : Nat → Nat → Nat → Nat → Mem → (Mem → Option β) → Option β
  | 0, n, a, v, m, k => yes (Nat.ble n 8) (force (bits v 0 (Nat.mul 8 n)) fun v => store m (Nat.mul 8 n) a v k) none
  | d + 1, n, a, v, m, k => force (Nat.mul 8 (Nat.pow 2 d)) fun h => yes (Nat.ble n h) (putNum d n a v m k)
    (force (Nat.mod v (Nat.pow 2 (Nat.mul 8 h))) fun x => putNum d h a x m fun m => force (Nat.shiftRight v (Nat.mul 8 h)) fun y => putNum d (Nat.sub n h) (Nat.add a h) y m k)

theorem getNum_ok (ho : m.Ok 0 (2 ^ 64)) : ∀ {d n a : Nat} {k : Nat → Option β}, getNum m d n a k = some r →
    ∃ v, k v = some r ∧ v < 2 ^ (8 * n) ∧ a + n ≤ 2 ^ 64 ∧ ∀ i < n, m.byte (a + i) = some (.ofNat (bits v (8 * i) 8))
  | 0, n, a, k, h => by
    unfold getNum at h; rw [yes_eq] at h
    split at h
    · next h8 => exact load_num rfl (Nat.ble_eq.mp h8) ho h
    · cases h
  | d + 1, n, a, k, h => by
    unfold getNum at h; rw [force_eq, yes_eq] at h
    split at h
    · exact getNum_ok ho h
    · next h8 =>
      generalize Nat.mul 8 (Nat.pow 2 d) = c at h h8
      have h8 : ¬ n ≤ c := fun h => h8 (Nat.ble_eq.mpr h)
      obtain ⟨x, h1, h2, -, h4⟩ := getNum_ok ho h
      obtain ⟨y, h5, h6, h7, h9⟩ := getNum_ok ho h1
      rw [force_eq] at h5
      simp only [n_add, n_sub, n_mul, n_pow] at h5 h6 h7 h9
      refine ⟨_, h5, ?_, by omega, fun i hi => ?_⟩
      · rw [show 8 * n = 8 * c + 8 * (n - c) by omega, Nat.pow_add]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h6)
      · by_cases hc : i < c
        · rw [h4 i hc, ← bits_below (N := 2 ^ (8 * c) * y + x) hc, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
        · have := h9 (i - c) (by omega)
          rw [show a + c + (i - c) = a + i by omega] at this
          rw [this, show 8 * i = 8 * c + 8 * (i - c) by omega, ← bits_shift, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, Nat.add_zero]

theorem putNum_ok : ∀ {d n a v : Nat} {m : Mem} {k : Mem → Option β}, m.Ok 0 (2 ^ 64) → putNum d n a v m k = some r →
    ∃ m', k m' = some r ∧ m.Like m' ∧ (∀ b, ¬ (a ≤ b ∧ b < a + n) → m'.byte b = m.byte b) ∧ ∀ i < n, m'.byte (a + i) = some (.ofNat (bits v (8 * i) 8))
  | 0, n, a, v, m, k, ho, h => by
    unfold putNum at h; rw [yes_eq] at h
    split at h
    · next h8 =>
      rw [force_eq] at h
      obtain ⟨m', h1, h2, -, h3, h4⟩ := store_num rfl (Nat.ble_eq.mp h8) bits_lt ho h
      exact ⟨m', h1, h2, h3, fun i hi => by rw [(h4 i hi).2.2, bits_bits (by omega), Nat.zero_add]⟩
    · cases h
  | d + 1, n, a, v, m, k, ho, h => by
    unfold putNum at h; rw [force_eq, yes_eq] at h
    split at h
    · exact putNum_ok ho h
    · next h8 =>
      generalize Nat.mul 8 (Nat.pow 2 d) = c at h h8
      have h8 : ¬ n ≤ c := fun h => h8 (Nat.ble_eq.mpr h)
      rw [force_eq] at h
      obtain ⟨m₁, h1, h2, h3, h4⟩ := putNum_ok ho h
      rw [force_eq] at h1
      obtain ⟨m₂, h5, h6, h7, h9⟩ := putNum_ok (h2.ok ho) h1
      simp only [n_add, n_sub] at h7 h9
      refine ⟨m₂, h5, h2.trans h6, fun b hb => by rw [h7 b (by omega), h3 b (by omega)], fun i hi => ?_⟩
      by_cases hc : i < c
      · rw [h7 _ (by omega), h4 i hc]; exact congrArg (fun x => some (UInt8.ofNat x)) (bits_below hc)
      · have := h9 (i - c) (by omega)
        rw [show a + c + (i - c) = a + i by omega] at this
        rw [this, n_shr, bits_shift, n_mul, show 8 * c + 8 * (i - c) = 8 * i by omega]
end

def Mem.free : Mem → Nat → Nat → Prop
  | m, a, n => ∀ b, a ≤ b → b < a + n → m.byte b = Option.none

/-- A zeroed region at `a`, where nothing is known. -/
def Mem.add (a n : Nat) : Mem → Option Mem
  | .none => some (.region true a n .nil)
  | .region w lo len t => if lo + len ≤ a then some (.split a (.region w lo len t) (.region true a n .nil))
    else if a + n ≤ lo then some (.split lo (.region true a n .nil) (.region w lo len t)) else Option.none
  | .split s x y => if s ≤ a then match y.add a n with | some y => some (.split s x y) | _ => Option.none
    else if a + n ≤ s then match x.add a n with | some x => some (.split s x y) | _ => Option.none else Option.none

theorem Mem.Ok.out : ∀ {m : Mem} {l h b : Nat}, m.Ok l h → (b < l ∨ h ≤ b) → l ≤ h → m.byte b = Option.none ∧ m.writes b = false
  | .none, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .region .., _, _, _, ⟨h1, h2⟩, hb, _ => by rw [byte_region, writes_region]; exact ⟨ite_eq_right (by omega), by simp; omega⟩
  | .split s x y, l, h, b, ⟨h1, h2, h3, h4⟩, hb, _ => by
    rw [byte_split, writes_split]
    split
    · exact h4.out (by omega) h2
    · exact h3.out (by omega) h1

theorem zero_byte {o : Nat} : UInt8.ofNat (Trie.nil.byte o) = 0 := by
  have : Trie.nil.byte o = 0 := by unfold Trie.byte; rw [Trie.get_nil]; show (0 >>> _) % _ = 0; simp
  rw [this]; rfl

theorem Mem.add_ok : ∀ {m m' : Mem} {l h : Nat}, m.Ok l h → l ≤ a → a + n ≤ h → m.add a n = some m' →
    m'.Ok l h ∧ m.free a n ∧ ∀ b, m'.byte b = (if a ≤ b ∧ b < a + n then some 0 else m.byte b) ∧ m'.writes b = (if a ≤ b ∧ b < a + n then true else m.writes b)
  | .none, m', l, h, _, hl, hh, e => by
    cases e
    refine ⟨⟨hl, hh⟩, fun _ _ _ => rfl, fun b => ?_⟩
    rw [byte_region, writes_region]
    by_cases hb : a ≤ b ∧ b < a + n
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left (by omega), zero_byte]; exact ⟨rfl, by simp; omega⟩
    · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right (by omega)]; exact ⟨rfl, (decide_eq_false (by omega) : decide (a ≤ b ∧ b - a < n) = false)⟩
  | .region w lo len t, m', l, h, ⟨h1, h2⟩, hl, hh, e => by
    unfold add at e
    split at e
    · next h3 =>
      cases e
      refine ⟨⟨hl, by omega, ⟨h1, h3⟩, Nat.le_refl _, hh⟩, fun b hb _ => by rw [byte_region]; exact ite_eq_right (by omega), fun b => ?_⟩
      rw [byte_split, writes_split, byte_region, writes_region, byte_region, writes_region]
      by_cases hb : a ≤ b ∧ b < a + n
      · simp only [ite_eq_left hb, ite_eq_left hb.1, zero_byte, ite_eq_left (show a ≤ b ∧ b - a < n by omega)]; refine ⟨?_, ?_⟩ <;> simp <;> omega
      · simp only [ite_eq_right hb]
        by_cases hc : a ≤ b
        · simp only [ite_eq_left hc, ite_eq_right (show ¬ (a ≤ b ∧ b - a < n) by omega), ite_eq_right (show ¬ (lo ≤ b ∧ b - lo < len) by omega)]
          exact ⟨trivial, by rw [decide_eq_false (by omega), decide_eq_false (by omega)]; simp⟩
        · simp only [ite_eq_right hc]; exact ⟨trivial, trivial⟩
    · split at e
      · next h3 h4 =>
        cases e
        refine ⟨⟨h1, by omega, ⟨hl, h4⟩, Nat.le_refl _, h2⟩, fun b hb _ => by rw [byte_region]; exact ite_eq_right (by omega), fun b => ?_⟩
        rw [byte_split, writes_split, byte_region, writes_region, byte_region, writes_region]
        by_cases hb : a ≤ b ∧ b < a + n
        · simp only [ite_eq_left hb, ite_eq_right (show ¬ lo ≤ b by omega), zero_byte, ite_eq_left (show a ≤ b ∧ b - a < n by omega)]; refine ⟨?_, ?_⟩ <;> simp <;> omega
        · simp only [ite_eq_right hb]
          by_cases hc : lo ≤ b
          · simp only [ite_eq_left hc]; exact ⟨trivial, trivial⟩
          · simp only [ite_eq_right hc, ite_eq_right (show ¬ (a ≤ b ∧ b - a < n) by omega), ite_eq_right (show ¬ (lo ≤ b ∧ b - lo < len) by omega)]
            exact ⟨trivial, by rw [decide_eq_false (by omega), decide_eq_false (by omega)]; simp⟩
      · cases e
  | .split s x y, m', l, h, ⟨h1, h2, h3, h4⟩, hl, hh, e => by
    unfold add at e
    split at e
    · next hs =>
      split at e
      · next y' hy =>
        cases e
        obtain ⟨a1, a2, a3⟩ := add_ok h4 hs hh hy
        refine ⟨⟨h1, h2, h3, a1⟩, fun b hb hb' => by rw [byte_split, ite_eq_left (by omega)]; exact a2 b hb hb', fun b => ?_⟩
        rw [byte_split, writes_split, byte_split, writes_split]
        by_cases hc : s ≤ b
        · simp only [ite_eq_left hc]; exact a3 b
        · simp only [ite_eq_right hc, ite_eq_right (show ¬ (a ≤ b ∧ b < a + n) by omega)]; exact ⟨trivial, trivial⟩
      · cases e
    · split at e
      · next hs hs' =>
        split at e
        · next x' hx =>
          cases e
          obtain ⟨a1, a2, a3⟩ := add_ok h3 hl hs' hx
          refine ⟨⟨h1, h2, a1, h4⟩, fun b hb hb' => by rw [byte_split, ite_eq_right (by omega)]; exact a2 b hb hb', fun b => ?_⟩
          rw [byte_split, writes_split, byte_split, writes_split]
          by_cases hc : s ≤ b
          · simp only [ite_eq_left hc, ite_eq_right (show ¬ (a ≤ b ∧ b < a + n) by omega)]; exact ⟨trivial, trivial⟩
          · simp only [ite_eq_right hc]; exact a3 b
        · cases e
      · cases e

/-- `a` to `a + n` lies in one region that may be written. -/
def Mem.span (m : Mem) (a n : Nat) : Bool := m.find a (fun w lo len _ => w && Nat.ble (a - lo + n) len) false

theorem Mem.span_ok (ho : m.Ok 0 (2 ^ 64)) (h : m.span a n = true) : a ≤ 2 ^ 64 ∧ a + n ≤ 2 ^ 64 + 0 * a ∧ ∀ i < n, m.writes (a + i) = true ∧ (m.byte (a + i)).isSome := by
  unfold span at h
  by_cases hA : ∃ wr lo len t, m.At a wr lo len t
  · obtain ⟨wr, lo, len, t, hA⟩ := hA
    rw [hA.find, Bool.and_eq_true, Nat.ble_eq] at h
    have h1 := hA.le
    have h2 := hA.range ho
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    have := hA.same (b := a + i) (by omega) (by omega) ho
    rw [byte_at this, writes_at this, ite_eq_left (by omega), h.1]
    exact ⟨by simp; omega, rfl⟩
  · rw [find_no hA] at h; cases h

end Soulgem.Accepts
