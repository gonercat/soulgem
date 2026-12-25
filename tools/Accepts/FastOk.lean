import Accepts.Fast

/-! The evaluator does what `Soulgem/Machine/Cpu.lean` says: numbers, tries, memory. -/

namespace Soulgem.Accepts

@[simp] theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl
@[simp] theorem yes_eq {α : Type} (b : Bool) (t e : α) : yes b t e = if b then t else e := by cases b <;> rfl

section
variable (a b : Nat)
theorem n_add : Nat.add a b = a + b := rfl
theorem n_sub : Nat.sub a b = a - b := rfl
theorem n_mul : Nat.mul a b = a * b := rfl
theorem n_div : Nat.div a b = a / b := rfl
theorem n_mod : Nat.mod a b = a % b := rfl
theorem n_pow : Nat.pow a b = a ^ b := rfl
theorem n_shl : Nat.shiftLeft a b = a <<< b := rfl
theorem n_shr : Nat.shiftRight a b = a >>> b := rfl
end

theorem bits_lt {n s w : Nat} : bits n s w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

theorem bits_bit {n s w i : Nat} : (bits n s w).testBit i = (decide (i < w) && n.testBit (s + i)) := by
  show ((n >>> s) % 2 ^ w).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem putBits_bit {n s w v i : Nat} (hv : v < 2 ^ w) :
    (putBits n s w v).testBit i = if s ≤ i ∧ i < s + w then v.testBit (i - s) else n.testBit i := by
  show (n ^^^ ((bits n s w ^^^ v) <<< s)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor, bits_bit]
  by_cases h : s ≤ i
  · by_cases h2 : i < s + w
    · rw [ite_eq_left ⟨h, h2⟩, show s + (i - s) = i by omega]
      simp [h, show i - s < w by omega]
    · rw [ite_eq_right (by omega)]
      have : v.testBit (i - s) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [show ¬ i - s < w by omega, this]
  · simp [h]

theorem bits_put {n s w v s' w' : Nat} (hv : v < 2 ^ w) (h : s' + w' ≤ s ∨ s + w ≤ s') : bits (putBits n s w v) s' w' = bits n s' w' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [bits_bit, bits_bit, putBits_bit hv]
  by_cases hi : i < w'
  · rw [ite_eq_right (by omega)]
  · simp [hi]

theorem bits_in {n s w v s' w' : Nat} (hv : v < 2 ^ w) (h : s ≤ s') (h' : s' + w' ≤ s + w) : bits (putBits n s w v) s' w' = bits v (s' - s) w' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [bits_bit, bits_bit, putBits_bit hv]
  by_cases hi : i < w'
  · rw [ite_eq_left (by omega), show s' + i - s = s' - s + i by omega]
  · simp [hi]

theorem bits_all {v w : Nat} (hv : v < 2 ^ w) : bits v 0 w = v := Nat.mod_eq_of_lt hv

theorem bits_bits {n s w s' w' : Nat} (h : s' + w' ≤ w) : bits (bits n s w) s' w' = bits n (s + s') w' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [bits_bit, bits_bit, bits_bit]
  by_cases hi : i < w'
  · simp [hi, show s' + i < w by omega, Nat.add_assoc]
  · simp [hi]

theorem Trie.get_nil (k : Nat) : Trie.nil.get k = 0 := rfl
theorem Trie.get_node (v : Nat) (l r : Trie) (k : Nat) :
    (Trie.node v l r).get k = if k = 0 then v else if k % 2 = 1 then l.get (k / 2) else r.get (k / 2 - 1) := by
  have : (Trie.node v l r).get k = force k fun k => yes (Nat.beq k 0) v (yes (Nat.beq (Nat.mod k 2) 1) (l.get (Nat.div k 2)) (r.get (Nat.sub (Nat.div k 2) 1))) := rfl
  rw [this]; simp only [force_eq, yes_eq, Nat.beq_eq]; rfl

def Trie.step {α : Type} (n : Nat) (v0 : Nat) (l r : Trie) (k v : Nat) (go : Trie → α) (e : α) : α :=
  if k = 0 then go (.node v l r) else if k % 2 = 1 then l.set n (k / 2) v (fun l => go (.node v0 l r)) e else r.set n (k / 2 - 1) v (fun r => go (.node v0 l r)) e

theorem Trie.set_succ {α : Type} {go : Trie → α} {e : α} {n : Nat} {t : Trie} {k v : Nat} :
    t.set (n + 1) k v go e = match t with | .nil => step n 0 .nil .nil k v go e | .node v0 l r => step n v0 l r k v go e := by
  have h (v0 l r) : (force k fun k => yes (Nat.beq k 0) (go (.node v l r)) (yes (Nat.beq (Nat.mod k 2) 1) (l.set n (Nat.div k 2) v (fun l => go (.node v0 l r)) e)
      (r.set n (Nat.sub (Nat.div k 2) 1) v (fun r => go (.node v0 l r)) e))) = step n v0 l r k v go e := by
    simp only [force_eq, yes_eq, Nat.beq_eq]; rfl
  cases t with
  | nil => exact h 0 .nil .nil
  | node v0 l r => exact h v0 l r

theorem Trie.set_ok {α : Type} {e : α} (fuel : Nat) : ∀ {t : Trie} {k v : Nat} {go : Trie → α},
    t.set fuel k v go e = e ∨ ∃ t', t.set fuel k v go e = go t' ∧ ∀ i, t'.get i = if i = k then v else t.get i := by
  induction fuel with
  | zero => exact fun {_ _ _ _} => .inl rfl
  | succ n ih =>
    intro t k v go
    have key : ∀ v0 l r, (∀ i, t.get i = (Trie.node v0 l r).get i) →
        step n v0 l r k v go e = e ∨ ∃ t', step n v0 l r k v go e = go t' ∧ ∀ i, t'.get i = if i = k then v else t.get i := by
      intro v0 l r ht
      simp only [ht, get_node, step]
      split
      · next h => subst h; refine .inr ⟨_, rfl, fun i => ?_⟩; simp only [get_node]; split <;> simp_all
      split
      · next h h1 =>
        rcases ih (t := l) (k := k / 2) (v := v) (go := fun l => go (.node v0 l r)) with h2 | ⟨l', h2, h3⟩
        · exact .inl h2
        refine .inr ⟨_, h2, fun i => ?_⟩
        simp only [get_node, h3]
        by_cases hi : i = k
        · subst hi; simp [h, h1]
        · rw [ite_eq_right hi]; split; · rfl
          split
          · rw [ite_eq_right (by omega)]
          · rfl
      · next h h1 =>
        rcases ih (t := r) (k := k / 2 - 1) (v := v) (go := fun r => go (.node v0 l r)) with h2 | ⟨l', h2, h3⟩
        · exact .inl h2
        refine .inr ⟨_, h2, fun i => ?_⟩
        simp only [get_node, h3]
        by_cases hi : i = k
        · subst hi; simp [h, h1]
        · rw [ite_eq_right hi]; split; · rfl
          split
          · rfl
          · rw [ite_eq_right (by omega)]
    rw [set_succ]
    cases t with
    | nil => exact key 0 .nil .nil fun i => by rw [get_node]; simp [get_nil]
    | node v0 l r => exact key v0 l r fun i => rfl

def Mem.writes (m : Mem) (a : Nat) : Bool := m.find a (fun w lo len _ => w && decide (a - lo < len)) false

/-- `x` is the region that a search for `a` ends in. -/
def Mem.At : Mem → Nat → Bool → Nat → Nat → Trie → Prop
  | .none, _, _, _, _, _ => False
  | .region w lo len t, a, w', lo', len', t' => lo ≤ a ∧ w = w' ∧ lo = lo' ∧ len = len' ∧ t = t'
  | .split s l r, a, w, lo, len, t => if s ≤ a then r.At a w lo len t else l.At a w lo len t

/-- The regions lie between the numbers of the splits, all from `l` up to `h`. -/
def Mem.Ok : Mem → Nat → Nat → Prop
  | .none, _, _ => True
  | .region _ lo len _, l, h => l ≤ lo ∧ lo + len ≤ h
  | .split s x y, l, h => l ≤ s ∧ s ≤ h ∧ x.Ok l s ∧ y.Ok s h

section
variable {α : Type} {a b w lo len : Nat} {wr : Bool} {t : Trie} {l h : Nat}

theorem find_region {go : Bool → Nat → Nat → Trie → α} {e : α} : (Mem.region wr lo len t).find a go e = if lo ≤ a then go wr lo len t else e := by
  have : (Mem.region wr lo len t).find a go e = yes (Nat.ble lo a) (go wr lo len t) e := rfl
  rw [this]; simp
theorem find_split {go : Bool → Nat → Nat → Trie → α} {e : α} {s x y} : (Mem.split s x y).find a go e = if s ≤ a then y.find a go e else x.find a go e := by
  have : (Mem.split s x y).find a go e = yes (Nat.ble s a) (y.find a go e) (x.find a go e) := rfl
  rw [this]; simp

theorem Mem.At.le : ∀ {m : Mem}, m.At a wr lo len t → lo ≤ a
  | .region .., h => h.2.2.1 ▸ h.1
  | .split .., h => by unfold At at h; split at h <;> exact h.le

theorem Mem.At.find {go : Bool → Nat → Nat → Trie → α} {e : α} : ∀ {m : Mem}, m.At a wr lo len t → m.find a go e = go wr lo len t
  | .region .., ⟨h, rfl, rfl, rfl, rfl⟩ => by rw [find_region, ite_eq_left h]
  | .split .., h => by unfold At at h; rw [find_split]; split at h <;> simp only [*, ite_true, ite_false] <;> exact h.find

theorem Mem.find_no {go : Bool → Nat → Nat → Trie → α} {e : α} : ∀ {m : Mem}, (¬ ∃ wr lo len t, m.At a wr lo len t) → m.find a go e = e
  | .none, _ => rfl
  | .region wr lo len t, h => by rw [find_region]; exact ite_eq_right fun h' => h ⟨_, _, _, _, h', rfl, rfl, rfl, rfl⟩
  | .split s x y, h => by unfold At at h; rw [find_split]; split at h <;> simp only [*, ite_true, ite_false] <;> exact find_no h

theorem Mem.At.range : ∀ {m : Mem} {l h}, m.Ok l h → m.At a wr lo len t → l ≤ lo ∧ lo + len ≤ h
  | .region .., _, _, ⟨h1, h2⟩, ⟨_, rfl, rfl, rfl, rfl⟩ => ⟨h1, h2⟩
  | .split s x y, l, h, ⟨h1, h2, h3, h4⟩, ha => by
    unfold At at ha
    split at ha
    · have := ha.range h4; omega
    · have := ha.range h3; omega

/-- All of a region is found at the region. -/
theorem Mem.At.same (h1 : lo ≤ b) (h2 : b < lo + len) : ∀ {m : Mem} {l h}, m.Ok l h → m.At a wr lo len t → m.At b wr lo len t
  | .region .., _, _, _, ⟨_, rfl, rfl, rfl, rfl⟩ => ⟨h1, rfl, rfl, rfl, rfl⟩
  | .split s x y, l, h, ⟨_, _, h3, h4⟩, ha => by
    unfold At at ha ⊢
    split at ha
    · have := ha.range h4; rw [ite_eq_left (by omega)]; exact ha.same h1 h2 h4
    · have := ha.range h3; rw [ite_eq_right (by omega)]; exact ha.same h1 h2 h3

theorem Mem.byte_at {m : Mem} (h : m.At a wr lo len t) : m.byte a = if a - lo < len then some (.ofNat (t.byte (a - lo))) else Option.none := h.find
theorem Mem.writes_at {m : Mem} (h : m.At a wr lo len t) : m.writes a = (wr && decide (a - lo < len)) := h.find

theorem Mem.byte_split {s x y} : (Mem.split s x y).byte a = if s ≤ a then y.byte a else x.byte a := find_split
theorem Mem.writes_split {s x y} : (Mem.split s x y).writes a = if s ≤ a then y.writes a else x.writes a := find_split
theorem Mem.byte_region : (Mem.region wr lo len t).byte a = if lo ≤ a ∧ a - lo < len then some (.ofNat (t.byte (a - lo))) else Option.none := by
  unfold byte; rw [find_region]; by_cases h : lo ≤ a <;> simp [h]
theorem Mem.writes_region : (Mem.region wr lo len t).writes a = (wr && decide (lo ≤ a ∧ a - lo < len)) := by
  unfold writes; rw [find_region]; by_cases h : lo ≤ a <;> simp [h]

/-- Memory `m'` is `m` but for the bytes of one region, whose trie is now `t'`. -/
structure Mem.Changed (m m' : Mem) (wr : Bool) (lo len : Nat) (t' : Trie) : Prop where
  other : ∀ b, ¬ (lo ≤ b ∧ b < lo + len) → m'.byte b = m.byte b
  at_ : ∀ b, lo ≤ b → b < lo + len → m'.At b wr lo len t'
  writes : ∀ b, m'.writes b = m.writes b
  ok : ∀ {l h}, m.Ok l h → m'.Ok l h

theorem Mem.change_ok {β : Type} {f : Bool → Nat → Nat → Trie → (Trie → Option β) → Option β} {r : β} :
    ∀ {m : Mem} {k : Mem → Option β}, m.change a f Option.none k = some r → ∀ {l h}, m.Ok l h →
    ∃ wr lo len t go, m.At a wr lo len t ∧ f wr lo len t go = some r ∧ ∀ t', go t' = some r → ∃ m', k m' = some r ∧ m.Changed m' wr lo len t'
  | .none, k, hk, _, _, _ => by cases hk
  | .region wr lo len t, k, hk, l, h, ho => by
    have e : (Mem.region wr lo len t).change a f Option.none k = yes (Nat.ble lo a) (f wr lo len t fun t => k (.region wr lo len t)) Option.none := rfl
    rw [e] at hk; simp only [yes_eq, Nat.ble_eq] at hk
    split at hk
    · next h1 =>
      refine ⟨_, _, _, _, _, ⟨h1, rfl, rfl, rfl, rfl⟩, hk, fun t' h2 => ⟨_, h2, fun b hb => ?_, fun b h3 h4 => ⟨h3, rfl, rfl, rfl, rfl⟩, fun b => ?_, fun h => h⟩⟩
      · rw [byte_region, byte_region, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [writes_region, writes_region]
    · cases hk
  | .split s x y, k, hk, l, h, ⟨o1, o2, o3, o4⟩ => by
    have e : (Mem.split s x y).change a f Option.none k = yes (Nat.ble s a) (y.change a f Option.none fun r => k (.split s x r)) (x.change a f Option.none fun l => k (.split s l y)) := rfl
    rw [e] at hk; simp only [yes_eq, Nat.ble_eq] at hk
    split at hk
    · next h1 =>
      obtain ⟨wr, lo, len, t, go, h2, h3, h4⟩ := change_ok hk o4
      refine ⟨wr, lo, len, t, go, by unfold At; rwa [ite_eq_left h1], h3, fun t' h5 => ?_⟩
      obtain ⟨m', h6, h7⟩ := h4 t' h5
      refine ⟨_, h6, fun b hb => ?_, fun b h8 h9 => ?_, fun b => ?_, fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, h7.ok a4⟩⟩
      · rw [byte_split, byte_split, h7.other b hb]
      · have := h2.range o4; unfold At; rw [ite_eq_left (by omega)]; exact h7.at_ b h8 h9
      · rw [writes_split, writes_split, h7.writes]
    · next h1 =>
      obtain ⟨wr, lo, len, t, go, h2, h3, h4⟩ := change_ok hk o3
      refine ⟨wr, lo, len, t, go, by unfold At; rwa [ite_eq_right h1], h3, fun t' h5 => ?_⟩
      obtain ⟨m', h6, h7⟩ := h4 t' h5
      refine ⟨_, h6, fun b hb => ?_, fun b h8 h9 => ?_, fun b => ?_, fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, h7.ok a3, a4⟩⟩
      · rw [byte_split, byte_split, h7.other b hb]
      · have := h2.range o3; unfold At; rw [ite_eq_right (by omega)]; exact h7.at_ b h8 h9
      · rw [writes_split, writes_split, h7.writes]
end

/-- The same memory is known, and the same may be written. -/
structure Mem.Like (m m' : Mem) : Prop where
  known : ∀ a, (m'.byte a).isSome = (m.byte a).isSome
  writes : ∀ a, m'.writes a = m.writes a
  ok : m.Ok 0 (2 ^ 64) → m'.Ok 0 (2 ^ 64)

theorem Mem.Like.refl (m : Mem) : m.Like m := ⟨fun _ => rfl, fun _ => rfl, id⟩
theorem Mem.Like.trans {m m' m'' : Mem} (h : m.Like m') (h' : m'.Like m'') : m.Like m'' :=
  ⟨fun a => (h'.known a).trans (h.known a), fun a => (h'.writes a).trans (h.writes a), h'.ok ∘ h.ok⟩

/-! ### Loads and stores -/

theorem le_append (xs : List UInt8) (y : UInt8) : Cpu.le (xs ++ [y]) = Cpu.le xs + 256 ^ xs.length * y.toNat := by
  induction xs with
  | nil => simp [Cpu.le]
  | cons x xs ih => simp only [List.cons_append, Cpu.le, ih, List.length_cons, Nat.pow_succ]; rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (256 ^ _) 256, Nat.mul_assoc]

theorem bits_succ (N n : Nat) : bits N 0 (8 * (n + 1)) = bits N 0 (8 * n) + 256 ^ n * bits N (8 * n) 8 := by
  show N >>> 0 % 2 ^ (8 * (n + 1)) = N >>> 0 % 2 ^ (8 * n) + 256 ^ n * (N >>> (8 * n) % 2 ^ 8)
  rw [Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow, show 256 ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul], show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
  exact Nat.mod_mul ..

/-- The bytes of a number, read as a number. -/
theorem le_bits (N : Nat) (f : Nat → UInt8) : ∀ n, (∀ i < n, (f i).toNat = bits N (8 * i) 8) → Cpu.le ((List.range n).map f) = bits N 0 (8 * n)
  | 0, _ => (Nat.mod_one _).symm
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.map_singleton, le_append, le_bits N f n fun i hi => h i (by omega), h n (by omega), bits_succ]
    simp

section
variable {β : Type} {m : Mem} {w a v c : Nat} {r : β}

theorem cut_byte {o i : Nat} : (o + i) / 256 = o / 256 ∧ (o + i) % 256 = o % 256 + i ∨ 256 ≤ o % 256 + i := by omega

theorem load_num {k : Nat → Option β} (hw : w = 8 * c) (hc : c ≤ 8) (ho : m.Ok 0 (2 ^ 64)) (h : load m w a k = some r) :
    ∃ v, k v = some r ∧ v < 2 ^ w ∧ a + c ≤ 2 ^ 64 ∧ ∀ i < c, m.byte (a + i) = some (.ofNat (bits v (8 * i) 8)) := by
  have e8 : Nat.div w 8 = c := by subst hw; exact Nat.mul_div_cancel_left c (by decide)
  by_cases hA : ∃ wr lo len t, m.At a wr lo len t
  case neg => exact absurd h (by rw [show load m w a k = Option.none from Mem.find_no hA]; nofun)
  obtain ⟨wr, lo, len, t, hA⟩ := hA
  have h : (force (Nat.sub a lo) fun o => _) = _ := hA.find.symm.trans h
  simp only [force_eq, yes_eq, Nat.ble_eq, e8, n_add, n_sub, n_mul, n_div, n_mod, n_pow, n_shl] at h
  split at h
  case isFalse => cases h
  next h1 =>
  have hr := hA.range ho
  have hle := hA.le
  have by_ (i : Nat) (hi : i < c) : m.byte (a + i) = some (.ofNat (t.byte (a - lo + i))) := by
    rw [Mem.byte_at (hA.same (by omega) (by omega) ho), ite_eq_left (by omega), show a + i - lo = a - lo + i by omega]
  have hac : a + c ≤ 2 ^ 64 := by omega
  generalize a - lo = o at *
  have h2048 : o % 256 < 256 := Nat.mod_lt _ (by decide)
  split at h
  · next h2 =>
    refine ⟨_, h, bits_lt, hac, fun i hi => ?_⟩
    rw [by_ i hi, bits_bits (by omega)]
    show some (UInt8.ofNat (bits (t.get ((o + i) / 256)) (8 * ((o + i) % 256)) 8)) = some (UInt8.ofNat (bits (t.get (o / 256)) (8 * (o % 256) + 8 * i) 8))
    rw [show (o + i) / 256 = o / 256 by omega, show 8 * ((o + i) % 256) = 8 * (o % 256) + 8 * i by omega]
  · next h2 =>
    refine ⟨_, h, Nat.mod_lt _ (Nat.two_pow_pos w), hac, fun i hi => ?_⟩
    rw [by_ i hi]
    refine congrArg (fun n => some (UInt8.ofNat n)) (Nat.eq_of_testBit_eq fun j => ?_)
    show (bits (t.get ((o + i) / 256)) (8 * ((o + i) % 256)) 8).testBit j =
      (bits ((bits (t.get (o / 256)) (8 * (o % 256)) (2048 - 8 * (o % 256)) + (t.get (o / 256 + 1)) <<< (2048 - 8 * (o % 256))) % 2 ^ w) (8 * i) 8).testBit j
    rw [Nat.add_comm (bits _ _ _), Nat.shiftLeft_eq, Nat.mul_comm (t.get _) (2 ^ _), Nat.two_pow_add_eq_or_of_lt bits_lt, bits_bit, bits_bit, Nat.testBit_mod_two_pow, Nat.testBit_or, bits_bit, Nat.testBit_two_pow_mul]
    by_cases hj : j < 8
    · rcases Nat.lt_or_ge (o % 256 + i) 256 with h3 | h3
      · rw [show (o + i) / 256 = o / 256 by omega, show 8 * ((o + i) % 256) + j = 8 * (o % 256) + (8 * i + j) by omega]
        simp [hj, show 8 * i + j < w by omega, show 8 * i + j < 2048 - 8 * (o % 256) by omega, show ¬ 2048 - 8 * (o % 256) ≤ 8 * i + j by omega]
      · rw [show (o + i) / 256 = o / 256 + 1 by omega, show 8 * ((o + i) % 256) + j = 8 * i + j - (2048 - 8 * (o % 256)) by omega]
        simp [hj, show 8 * i + j < w by omega, show ¬ 8 * i + j < 2048 - 8 * (o % 256) by omega, show 2048 - 8 * (o % 256) ≤ 8 * i + j by omega]
    · simp [hj]

theorem store_num {k : Mem → Option β} (hw : w = 8 * c) (hc : c ≤ 8) (hv : v < 2 ^ w) (ho : m.Ok 0 (2 ^ 64)) (h : store m w a v k = some r) :
    ∃ m', k m' = some r ∧ m.Like m' ∧ a + c ≤ 2 ^ 64 ∧ (∀ b, ¬ (a ≤ b ∧ b < a + c) → m'.byte b = m.byte b) ∧
      ∀ i < c, m.writes (a + i) = true ∧ (m.byte (a + i)).isSome ∧ m'.byte (a + i) = some (.ofNat (bits v (8 * i) 8)) := by
  have e8 : Nat.div w 8 = c := by subst hw; exact Nat.mul_div_cancel_left c (by decide)
  obtain ⟨wr, lo, len, t, go, hA, hf, hgo⟩ := Mem.change_ok h ho
  simp only [force_eq, yes_eq, Nat.ble_eq, e8, n_add, n_sub, n_mul, n_div, n_mod, n_pow, n_shr] at hf
  split at hf
  case isFalse => cases hf
  next hwr =>
  split at hf
  case isFalse => cases hf
  next h1 =>
  have hr := hA.range ho
  have hle := hA.le
  suffices H : ∃ t', go t' = some r ∧ ∀ j, t'.byte j = if a - lo ≤ j ∧ j < a - lo + c then bits v (8 * (j - (a - lo))) 8 else t.byte j by
    obtain ⟨t', h2, h3⟩ := H
    obtain ⟨m', h4, h5⟩ := hgo t' h2
    have other : ∀ b, ¬ (a ≤ b ∧ b < a + c) → m'.byte b = m.byte b := fun b hb => by
      by_cases hb2 : lo ≤ b ∧ b < lo + len
      · rw [Mem.byte_at (h5.at_ b hb2.1 hb2.2), Mem.byte_at (hA.same hb2.1 hb2.2 ho), h3, ite_eq_right (show ¬ (a - lo ≤ b - lo ∧ b - lo < a - lo + c) by omega)]
      · exact h5.other b hb2
    have here : ∀ i < c, m.writes (a + i) = true ∧ (m.byte (a + i)).isSome ∧ m'.byte (a + i) = some (.ofNat (bits v (8 * i) 8)) := fun i hi => by
      have hs := hA.same (b := a + i) (by omega) (by omega) ho
      refine ⟨by rw [Mem.writes_at hs]; simp [hwr]; omega, by rw [Mem.byte_at hs, ite_eq_left (by omega)]; rfl, ?_⟩
      rw [Mem.byte_at (h5.at_ _ (by omega) (by omega)), ite_eq_left (by omega), h3, ite_eq_left (by omega), show a + i - lo - (a - lo) = i by omega]
    refine ⟨m', h4, ⟨fun b => ?_, h5.writes, fun _ => h5.ok ho⟩, by omega, other, here⟩
    by_cases hb : a ≤ b ∧ b < a + c
    · obtain ⟨-, x, y⟩ := here (b - a) (by omega)
      rw [show a + (b - a) = b by omega] at x y; rw [x, y]; rfl
    · rw [other b hb]
  clear hgo h
  generalize a - lo = o at *
  have h2048 : o % 256 < 256 := Nat.mod_lt _ (by decide)
  split at hf
  · next h2 =>
    rcases Trie.set_ok (e := (Option.none : Option β)) 40 (t := t) (k := o / 256) (v := putBits (t.get (o / 256)) (8 * (o % 256)) w v) (go := go) with h3 | ⟨t', h3, h4⟩
    · rw [h3] at hf; cases hf
    refine ⟨t', h3 ▸ hf, fun j => ?_⟩
    simp only [Trie.byte, h4]
    by_cases hj : j / 256 = o / 256
    · rw [ite_eq_left hj]
      split
      · rw [bits_in hv (by omega) (by omega), show 8 * (j % 256) - 8 * (o % 256) = 8 * (j - o) by omega]
      · rw [bits_put hv (by omega), hj]
    · rw [ite_eq_right hj, ite_eq_right (by omega)]
  · next h2 =>
    generalize hn : 2048 - 8 * (o % 256) = n at *
    have hv1 : v % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hv2 : v >>> n < 2 ^ (w - n) := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show n + (w - n) = w by omega]; exact hv)
    rcases Trie.set_ok (e := (Option.none : Option β)) 40 (t := t) (k := o / 256) (v := putBits (t.get (o / 256)) (8 * (o % 256)) n (v % 2 ^ n)) (go := fun t =>
      Trie.set 40 t (o / 256 + 1) (putBits (t.get (o / 256 + 1)) 0 (w - n) (v >>> n)) go Option.none) with h3 | ⟨t₁, h3, h4⟩
    · rw [h3] at hf; cases hf
    rw [h3] at hf
    rcases Trie.set_ok (e := (Option.none : Option β)) 40 (t := t₁) (k := o / 256 + 1) (v := putBits (t₁.get (o / 256 + 1)) 0 (w - n) (v >>> n)) (go := go) with h5 | ⟨t', h5, h6⟩
    · rw [h5] at hf; cases hf
    refine ⟨t', h5 ▸ hf, fun j => ?_⟩
    simp only [Trie.byte, h6, h4]
    rw [ite_eq_right (show ¬ o / 256 + 1 = o / 256 by omega)]
    by_cases hj : j / 256 = o / 256
    · rw [ite_eq_right (by omega), ite_eq_left hj]
      split
      · rw [bits_in hv1 (by omega) (by omega), show 8 * (j % 256) - 8 * (o % 256) = 8 * (j - o) by omega]
        exact (bits_bits (n := v) (s := 0) (s' := 8 * (j - o)) (w := n) (w' := 8) (by omega)).trans (by rw [Nat.zero_add])
      · rw [bits_put hv1 (by omega), hj]
    · by_cases hj2 : j / 256 = o / 256 + 1
      · rw [ite_eq_left hj2]
        split
        · rw [bits_in hv2 (by omega) (by omega)]
          show (v >>> n >>> _) % 2 ^ 8 = (v >>> _) % 2 ^ 8
          rw [← Nat.shiftRight_add, show n + (8 * (j % 256) - 0) = 8 * (j - o) by omega]
        · rw [bits_put hv2 (by omega), hj2]
      · rw [ite_eq_right hj2, ite_eq_right hj, ite_eq_right (by omega)]
end
end Soulgem.Accepts
