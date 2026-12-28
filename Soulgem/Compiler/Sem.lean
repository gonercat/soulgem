import Soulgem.Compiler.Chk

namespace Soulgem.C

open X86 X86.Ops
open R (Exp Cnd Stmt Fn Col Mem Loc rd wr)

variable {G : Glob} {A : Act} {dep : Nat} {fs fs' : List Fact} {m : Mem} {ls : Nat → Loc} {s : Cpu.State}

theorem has_ok {p : Pl} {x : Val} (h : has fs p x = true) (H : ∀ f ∈ fs, f.Ok A m ls s) : p.Is A s (x.num A m ls) := by
  unfold has at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact H _ (anyF.mp h)
  · split at h
    · exact (decide_eq_true_iff (p := _ = _)).mp h
    · cases h

theorem ctz_le (a : Nat) : R.ctz a ≤ 64 := by
  unfold R.ctz
  cases h : (List.range 64).find? (a.testBit ·) with
  | none => exact Nat.le_refl _
  | some k => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))

theorem word_lt (m : Mem) (i : Nat) : ∀ k, R.word m i k < 256 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    have h := word_lt m i k
    have h2 := Nat.mod_lt (m .tx (i % 2 ^ 32 + k)) (by decide : 0 < 2 ^ 8)
    simp only [R.word, Nat.pow_succ]
    generalize m .tx (i % 2 ^ 32 + k) % 2 ^ 8 = b at h2
    have : b * 256 ^ k ≤ 255 * 256 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega

theorem word_mod (m : Mem) (i : Nat) {k : Nat} : ∀ {n}, k ≤ n → R.word m i n % 256 ^ k = R.word m i k
  | n, h => by
    induction n with
    | zero => obtain rfl : k = 0 := by omega
              rfl
    | succ n ih =>
      rcases Nat.lt_or_ge n k with h1 | h1
      · obtain rfl : k = n + 1 := by omega
        exact Nat.mod_eq_of_lt (word_lt m i _)
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [R.word, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.add_mul_mod_self_right]
        exact ih h1

theorem bd_ok {v : Nat} (H : ∀ f ∈ fs, f.Ok A m ls s) : ∀ {e : Exp} {k : Nat}, bd fs v e k = true → e.eval m (ls v) < 2 ^ k := by
  have base : ∀ {e : Exp} {k : Nat},
      (fs.anyK fun | .lt j v' e' => decide (j ≤ k) && decide (v' = v) && decide (e' = e) | _ => false) = true →
        e.eval m (ls v) < 2 ^ k := by
    intro e k h
    obtain ⟨f, hf, h⟩ := List.anyK_eq_true.mp h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
      exact Nat.lt_of_lt_of_le (H _ hf) (Nat.pow_le_pow_right (by decide) h1)
    · cases h
  intro e
  induction e with
  | lit n => intro k h; exact of_decide_eq_true h
  | load c i =>
    intro k h
    have h : (wd c) ≤ k := of_decide_eq_true h
    refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) h)
    rw [← (size_wd c).1]
    exact Nat.mod_lt _ (by cases c <;> decide)
  | low j a ih =>
    intro k h
    simp only [bd, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos j)) (Nat.pow_le_pow_right (by decide) h)
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (ih h)
  | shr j a ih =>
    intro k h
    have := ih (k := k + j) h
    exact Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, Nat.add_comm])
  | and a b iha ihb =>
    intro k h
    simp only [bd, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (iha h)
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (ihb h)
  | pop a =>
    intro k h
    refine Nat.lt_of_le_of_lt (Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)) (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (of_decide_eq_true h)))
  | text j a =>
    intro k h
    refine Nat.lt_of_lt_of_le (word_lt m _ j) ?_
    rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (of_decide_eq_true h)
  | ctz a =>
    intro k h
    exact Nat.lt_of_le_of_lt (ctz_le _) (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (of_decide_eq_true h)))
  | _ => intro k h; exact base h

theorem Big.le {w : Nat} (h : Big w) : 2 ^ 32 ≤ 2 ^ w := by rcases h with rfl | rfl <;> decide

theorem V_lt (r : Gpr) : V s r < 2 ^ 64 := (s.get r).isLt
theorem ofV (r : Gpr) : BitVec.ofNat 64 (V s r) = s.get r := BitVec.ofNat_toNat ..

theorem pl_val {o : Opd} {p : Pl} {x : Nat} (h : Rel G A dep fs m ls s) (hA : A.r0 < 2 ^ 64) (hp : o.pl dep = some p) (hx : p.Is A s x) :
    o.val 64 s x ∧ x < 2 ^ 64 := by
  cases o with
  | r a => cases hp; cases hx; exact ⟨Nat.mod_eq_of_lt (V_lt a), V_lt a⟩
  | i n =>
    simp only [Opd.pl] at hp
    split at hp
    · next h => cases hp; cases hx; have h : x < 2 ^ 64 := Nat.lt_trans h (by decide); exact ⟨⟨h, Nat.mod_eq_of_lt h⟩, h⟩
    · cases hp
  | m a => cases hp
  | sl d =>
    simp only [Opd.pl] at hp
    split at hp
    · next hd =>
      cases hp
      have e : s.get .rsp + BitVec.ofNat 64 d = .ofNat 64 (A.r0 - 8 * ((dep - d) / 8)) := by
        have := h.sp
        rw [← ofV, ← BitVec.ofNat_add]; congr 1; omega
      exact ⟨by show Has _ _ _ _; rw [e]; exact hx.2, hx.2.1⟩
    · cases hp

theorem baseH_ok {b : Gpr} {n d : Nat} (h : baseH fs b n d = true) (H : ∀ f ∈ fs, f.Ok A m ls s) : V s b + d = n := by
  obtain ⟨f, hf, h⟩ := List.anyK_eq_true.mp h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    have := H _ hf
    simp only [Fact.Ok, Pl.Is, Val.num, Exp.eval] at this
    omega
  · cases h

theorem cellH_ok {L : Lay} {a : Ad} {c : Col} {v : Nat} {i : Exp} (h : cellH L fs a c v i = true) (H : ∀ f ∈ fs, f.Ok A m ls s) :
    a.at s = .ofNat 64 (L.pl c (i.eval m (ls v) % 2 ^ 32)) := by
  obtain ⟨b, x, d⟩ := a
  unfold Ad.at Lay.pl
  rcases x with _ | ⟨x, w⟩ <;> simp only [cellH] at h
  rotate_left
  · rw [Bool.and_eq_true] at h
    obtain ⟨hb, h⟩ := h
    have hb : V s b + d = _ := baseH_ok hb H
    have key : V s x * (w / 8) = L.step c * (i.eval m (ls v) % 2 ^ 32) := by
      rcases Bool.or_eq_true _ _ |>.mp h with h | h
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨h1, h⟩ := h
        rw [h1, Nat.mul_comm]; congr 1
        rcases h with ⟨h, h2⟩ | h
        · rw [Nat.mod_eq_of_lt (bd_ok H h2)]; exact has_ok h H
        · exact has_ok h H
      · obtain ⟨f, hf, h⟩ := List.anyK_eq_true.mp h
        split at h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hq⟩ := h
          have : V s x = 2 ^ _ * (Exp.eval m (ls _) _ % 2 ^ 32) := H _ hf
          rw [this, ← hq, Nat.mul_right_comm]
        · cases h
    simp only
    rw [← ofV, ← ofV, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add, key]
    congr 1; omega
  · split at h
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have : V s b + d = _ := baseH_ok h2 H
      unfold Lay.pl at this
      simp only [Exp.eval, Nat.mod_eq_of_lt (of_decide_eq_true h1)]
      rw [← ofV, show ∀ x : BitVec 64, x + 0 = x from BitVec.add_zero, ← BitVec.ofNat_add, this]
    · cases h

theorem opH_ok {w : Nat} (hw : Big w) {o : Opd} {v : Nat} {e : Exp} (hA : A.r0 < 2 ^ 64) (h : opH G.L dep fs w o v e = true)
    (hr : Rel G A dep fs m ls s) : o.val w s (e.eval m (ls v)) ∧ e.eval m (ls v) < 2 ^ w := by
  cases o with
  | m a =>
    simp only [opH] at h
    split at h
    · next c i =>
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl := of_decide_eq_true h1
      refine ⟨?_, ?_⟩
      · show Has _ _ _ _
        rw [cellH_ok h2 hr.fs]
        exact hr.mem c (i.eval m (ls v) % 2 ^ 32) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (cells_ge c).1)
      · rw [← (size_wd c).1]; exact Nat.mod_lt _ (by cases c <;> decide)
    · next c i =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      have hm := hr.mem c (i.eval m (ls v) % 2 ^ 32) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (cells_ge c).1)
      rw [h1, ← cellH_ok h2 hr.fs] at hm
      exact ⟨(Has.split (k := 4) (j := 4) hm).1, Nat.mod_lt _ (by decide)⟩
    · next c i =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, h1⟩, h0⟩, h2⟩ := h
      have hm := hr.mem c (i.eval m (ls v) % 2 ^ 32) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (cells_ge c).1)
      rw [h1, ← cellH_ok h2 hr.fs] at hm
      have hm := (Has.split (k := 4) (j := 4) hm).2
      have e : (Ad.at { a with d := a.d - 4 } s).plus 4 = a.at s := by
        simp only [Ad.at, BitVec.plus, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel h0]
      rw [e] at hm
      exact ⟨hm, hm.1⟩
    · next k i =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hb : k = w / 8 := by omega
      subst hb
      refine ⟨?_, ?_⟩
      · show Has _ _ _ _
        rw [cellH_ok h3 hr.fs]
        exact hr.mem.word h2 _ _ (by rcases hw with rfl | rfl <;> decide)
      · refine Nat.lt_of_lt_of_le (word_lt m _ _) (Nat.le_of_eq ?_)
        rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, h1]
    · cases h
  | sl d =>
    simp only [opH, Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    obtain rfl := of_decide_eq_true h1
    split at h
    · next p hp => exact pl_val hr hA hp (has_ok h hr.fs)
    · cases h
  | r a =>
    simp only [opH, Bool.or_eq_true] at h
    rcases h with h | h
    rotate_left
    · split at h
      · next x =>
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        obtain rfl := of_decide_eq_true h1
        have h2 : V s a = _ := has_ok h2 hr.fs
        exact ⟨congrArg (· % 2 ^ 32) h2, Nat.mod_lt _ (by decide)⟩
      · cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h⟩ := h
    have h1 : V s a = _ := has_ok h1 hr.fs
    have hl : V s a < 2 ^ w := by
      rcases h with h | h
      · obtain rfl := of_decide_eq_true h; exact V_lt a
      · rw [h1]; exact Nat.lt_of_lt_of_le (bd_ok hr.fs h) hw.le
    exact ⟨(Nat.mod_eq_of_lt hl).trans h1, (by have h2 : _ = _ := h1.symm; rw [show e.eval m (ls v) = V s a from h2]; exact hl)⟩
  | i n =>
    simp only [opH] at h
    split at h
    · next k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h, h.2 ▸ Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 : n = _ := has_ok h.2 hr.fs
      have h1 : n < 2 ^ w := Nat.lt_of_lt_of_le h.1 (by rcases hw with rfl | rfl <;> decide)
      exact ⟨⟨Nat.lt_trans h.1 (by decide), (Nat.mod_eq_of_lt h1).trans h2⟩, Nat.lt_of_le_of_lt (Nat.le_of_eq h2.symm) h1⟩

theorem ctz_spec {x : Nat} (h0 : x ≠ 0) (hx : x < 2 ^ 64) : ∃ q, x = 2 ^ R.ctz x * (2 * q + 1) ∧ R.ctz x < 64 := by
  cases h : (List.range 64).find? (x.testBit ·) with
  | none =>
    refine absurd (Nat.eq_of_testBit_eq fun i => ?_) h0
    rw [Nat.zero_testBit]
    by_cases hi : i < 64
    · have := List.find?_eq_none.mp h i (List.mem_range.mpr hi); simpa using this
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  | some k =>
    have e : R.ctz x = k := by unfold R.ctz; rw [h]; rfl
    obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.mp h
    have hk : k < 64 := List.mem_range.mp h2
    rw [e]
    have h1 : x / 2 ^ k % 2 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq] at h1; exact of_decide_eq_true h1
    have h4 : x % 2 ^ k = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hi : i < k
      · have := h3 i hi; simp_all
      · simp [hi]
    refine ⟨x / 2 ^ k / 2, ?_, hk⟩
    rw [show 2 * (x / 2 ^ k / 2) + 1 = x / 2 ^ k by omega]
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)).symm

theorem drop_eq {x : Nat} (h0 : x ≠ 0) (hx : x < 2 ^ 64) :
    x ^^^ (2 ^ R.ctz x % 2 ^ 64) = x &&& ((x + 2 ^ 64 - 1) % 2 ^ 64) := by
  obtain ⟨q, hq, hk⟩ := ctz_spec h0 hx
  generalize R.ctz x = k at hq hk
  have hp := Nat.two_pow_pos k
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk), show (x + 2 ^ 64 - 1) % 2 ^ 64 = x - 1 by omega]
  have h2 : x - 1 = 2 ^ k * (2 * q) + (2 ^ k - 1) := by rw [hq, Nat.mul_add]; omega
  rw [h2]
  have h3 : x = 2 ^ k * (2 * q + 1) + 0 := hq
  rw [h3]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hp, Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy j k with h | rfl | h
  · simp [h, Nat.ne_of_gt h]
  · simp [Nat.testBit_zero]
  · obtain ⟨t, rfl⟩ : ∃ t, j = k + (t + 1) := ⟨j - k - 1, by omega⟩
    simp only [show ¬ k + (t + 1) < k by omega, ite_false, Nat.add_sub_cancel_left, Nat.testBit_add_one,
      show (2 * q + 1) / 2 = q by omega, show 2 * q / 2 = q by omega, Bool.and_self]
    simp

theorem count_below (k n : Nat) (h : k ≤ n) : ((List.range n).filter (· < k)).length = k := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hk : k ≤ n
    · rw [ih hk]; simp [show ¬ n < k by omega]
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.2 fun x hx => by simpa using Nat.lt_succ_of_lt (List.mem_range.1 hx)]; simp

theorem zeros_ctz {v : BitVec 64} (hv : v ≠ 0) : zeros v = R.ctz v.toNat := by
  have mask (k i : Nat) : (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = (decide (i < 64) && decide (i < k)) := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  unfold R.ctz
  cases hf : (List.range 64).find? (v.toNat.testBit ·) with
  | none => exact absurd (BitVec.eq_of_getLsbD_eq fun i hi => (Bool.eq_false_iff.mpr (List.find?_eq_none.1 hf i (List.mem_range.2 hi))).trans BitVec.getLsbD_zero.symm) hv
  | some k =>
    obtain ⟨hb, hk, hl⟩ := List.find?_range_eq_some.1 hf
    have hk := List.mem_range.1 hk
    refine (congrArg List.length (List.filter_congr fun i hi => ?_)).trans (count_below k 64 (Nat.le_of_lt hk))
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    refine ⟨fun h0 => Nat.lt_of_not_le fun hle => ?_, fun hlt => BitVec.eq_of_getLsbD_eq fun j hj => ?_⟩
    · have := congrArg (·.getLsbD k) h0
      simp only [BitVec.getLsbD_and, mask, show v.getLsbD k = true from hb, hk, show k < i + 1 by omega] at this
      simp at this
    · rw [BitVec.getLsbD_and, mask]
      by_cases h : j < i + 1
      · have : v.getLsbD j = false := Bool.not_eq_true' _ |>.mp (hl j (by omega))
        simp [this]
      · simp [h]

def I.Val (s : Cpu.State) (v : BitVec 64) : I → Prop
  | .mov w _ o => Big w ∧ ∃ u, o.val w s u ∧ u < 2 ^ w ∧ v = .ofNat 64 u
  | .big _ n => v = .ofNat 64 n
  | .bin f d o => ∃ u, o.val 64 s u ∧ v = f.f (s.get d) (.ofNat 64 u)
  | .shi l d k => (0 < k ∧ k < 64) ∧ v = if l then s.get d <<< k else s.get d >>> k
  | .shx l _ a t => v = if l then s.get a <<< (V s t % 64) else s.get a >>> (V s t % 64)
  | .lea _ a => v = a.at s
  | .lea4 _ a => v = .ofNat 64 ((a.at s).toNat % 2 ^ 32)
  | .cnt _ a => v = .ofNat 64 (Cpu.count (s.get a).getLsbD 64)
  | .zx _ a => ∃ u, Has s.mem (a.at s) 1 u ∧ u < 256 ∧ v = .ofNat 64 u
  | .tz _ a => s.get a ≠ 0 ∧ v = .ofNat 64 (zeros (s.get a))
  | _ => False

theorem Opd.val_inj {o : Opd} {w : Nat} {u v : Nat} (h : o.val w s u) (h' : o.val w s v) : u = v := by
  cases o with
  | r a => exact h.symm.trans h'
  | i n => exact h.2.symm.trans h'.2
  | m | sl =>
    exact Has.inj h h'

theorem I.Val.inj {c : I} {u v : BitVec 64} (h : c.Val s u) (h' : c.Val s v) : u = v := by
  cases c with
  | mov w d o => obtain ⟨-, a, h1, -, rfl⟩ := h; obtain ⟨-, b, h2, -, rfl⟩ := h'; rw [Opd.val_inj h1 h2]
  | bin f d o => obtain ⟨a, h1, rfl⟩ := h; obtain ⟨b, h2, rfl⟩ := h'; rw [Opd.val_inj h1 h2]
  | big => exact Eq.trans h (Eq.symm h')
  | cnt => exact Eq.trans h (Eq.symm h')
  | zx d a =>
    obtain ⟨x, h1, -, rfl⟩ := h; obtain ⟨y, h2, -, rfl⟩ := h'
    rw [Opd.val_inj (o := .m a) (w := 8) h1 h2]
  | shx => exact Eq.trans h (Eq.symm h')
  | lea => exact Eq.trans h (Eq.symm h')
  | lea4 => exact Eq.trans h (Eq.symm h')
  | shi => exact h.2.trans h'.2.symm
  | tz => exact h.2.trans h'.2.symm
  | _ => exact h.elim

theorem run_ok {X : Ctx} {i : Nat} {c : I} {v : BitVec 64} {d : Gpr} {p : Option Pl} (h : At X i c) (hv : c.Val s v)
    (hd : c.dst dep = some (d, p)) (k : ∀ st, X.Sf (i + 1) (Ops.put s d v st)) : X.Sf i s := by
  cases c <;> cases hd
  case mov w o => obtain ⟨hw, u, h1, h2, rfl⟩ := hv; exact s_mov hw h h1 k h2
  case big n => cases hv; exact s_big h k
  case bin f o => obtain ⟨u, h1, rfl⟩ := hv; exact s_bin h h1 k
  case shi l t => obtain ⟨ht, rfl⟩ := hv; exact s_shi h ht k
  case shx l a t => cases hv; exact s_shx h k
  case lea a => cases hv; exact s_lea h k
  case lea4 a => cases hv; exact s_lea4 h k
  case tz a => obtain ⟨h0, rfl⟩ := hv; exact s_tz h h0 k
  case cnt a => cases hv; exact s_cnt h k
  case zx a => obtain ⟨u, h1, h2, rfl⟩ := hv; exact s_zx h h1 h2 k

theorem copy_ok {c : I} {d : Gpr} {p : Pl} {x : Val} (hA : A.r0 < 2 ^ 64) (hr : Rel G A dep fs m ls s)
    (hd : c.dst dep = some (d, some p)) (hx : .at p x ∈ fs) : ∃ v, c.Val s v ∧ x.num A m ls = v.toNat := by
  have hx : p.Is A s (x.num A m ls) := hr.fs _ hx
  cases c <;> simp only [I.dst, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at hd
  case mov w d' o =>
    obtain ⟨-, hd⟩ := hd
    split at hd
    · next hw =>
      subst hw
      obtain ⟨h1, h2⟩ := pl_val hr hA hd hx
      exact ⟨_, ⟨.inr rfl, _, h1, h2, rfl⟩, (num h2).symm⟩
    · cases hd
  case big d' n =>
    obtain ⟨-, hd⟩ := hd
    split at hd
    · next hn => cases hd; cases hx; exact ⟨_, rfl, (num hn).symm⟩
    · cases hd

theorem at_none {b : Gpr} {d : Nat} : (Ad.at ⟨b, none, d⟩ s).toNat = (V s b + d) % 2 ^ 64 := by
  simp only [Ad.at, ← ofV, show ∀ x : BitVec 64, x + 0 = x from BitVec.add_zero, ← BitVec.ofNat_add, BitVec.toNat_ofNat]

theorem sumH_ok {a : Ad} {v : Nat} {e : Exp} (h : sumH fs v a e = true) (H : ∀ f ∈ fs, f.Ok A m ls s) :
    (a.at s).toNat = e.eval m (ls v) := by
  have hg {r y} (h : has fs (.r r) (.e v y) = true) : V s r = y.eval m (ls v) := has_ok h H
  unfold sumH at h
  simp only at h
  split at h
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [at_none, hg h]; rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, rfl⟩, h⟩ := h
    rw [at_none, hg h, ← Nat.add_sub_assoc h1]; rfl
  · rw [Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h <;>
      simp only [Ad.at, ← ofV, hg h1, hg h2, Exp.eval, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.div_self (show 0 < 8 by decide), Nat.mul_one,
        Nat.add_zero, BitVec.toNat_ofNat]
      rw [Nat.add_comm]
    · split at h
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h <;>
        simp only [Ad.at, ← ofV, hg h1, hg h2, Exp.eval, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.div_self (show 0 < 8 by decide), Nat.mul_one, BitVec.toNat_ofNat] <;> omega
      · cases h
  · cases h

theorem just_ok {c : I} {x : Val} (hA : A.r0 < 2 ^ 64) (hr : Rel G A dep fs m ls s) (hj : just G.L dep fs c x = true) :
    ∃ v, c.Val s v ∧ x.num A m ls = v.toNat := by
  have hg {r y v} (h : has fs (.r r) (.e v y) = true) : V s r = y.eval m (ls v) := has_ok h hr.fs
  cases x with
  | old => cases hj
  | sc j v e =>
    have hh {r} (h : (has fs (.r r) (.e v e) && bd fs v e 32 || has fs (.r r) (.e v (.low 32 e))) = true) :
        V s r = e.eval m (ls v) % 2 ^ 32 := by
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h with ⟨h, h2⟩ | h
      · rw [Nat.mod_eq_of_lt (bd_ok hr.fs h2)]; exact hg h
      · exact hg h
    have hm := Nat.mod_lt (e.eval m (ls v)) (by decide : 0 < 2 ^ 32)
    unfold just at hj
    simp only at hj
    split at hj
    · next d k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := hj
      refine ⟨_, ⟨⟨h1, by omega⟩, rfl⟩, ?_⟩
      have h := hh h
      simp only [ite_true, Val.num, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      change _ = V s d * _ % _
      have hl : e.eval m (ls v) % 2 ^ 32 * 2 ^ j < 2 ^ 32 * 2 ^ 32 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos j))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h, Nat.mul_comm (2 ^ j)]
      exact (Nat.mod_eq_of_lt hl).symm
    · next d b i =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      obtain ⟨⟨rfl, rfl⟩, h⟩ := hj
      refine ⟨_, rfl, ?_⟩
      have h := hh h
      simp only [Val.num, Ad.at, ← ofV, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, h, BitVec.toNat_ofNat]
      omega
    · cases hj
  | e v e =>
    have ho {q y} (h : opH G.L dep fs 64 q v y = true) := opH_ok (.inr rfl) hA h hr
    unfold just at hj
    simp only at hj
    split at hj
    · next w d q =>
      rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hj
      obtain ⟨hw, (h | h) | h⟩ := hj
      · obtain ⟨h1, h2⟩ := opH_ok hw hA h hr
        exact ⟨_, ⟨hw, _, h1, h2, rfl⟩, (num (Nat.lt_of_lt_of_le h2 (by rcases hw with rfl | rfl <;> decide))).symm⟩
      · rw [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        split at h
        · next x a =>
          have hm := Nat.mod_lt (x.eval m (ls v)) (by decide : 0 < 2 ^ 32)
          refine ⟨_, ⟨hw, _, rfl, Nat.mod_lt _ (by decide), rfl⟩, ?_⟩
          rw [hg h]; exact (num (Nat.lt_trans hm (by decide))).symm
        · cases h
      · rw [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        split at h
        · next x a =>
          refine ⟨_, ⟨hw, _, rfl, Nat.mod_lt _ (by decide), rfl⟩, ?_⟩
          rw [num (Nat.mod_lt _ (by decide)), show V s a % 2 ^ 64 = V s a from Nat.mod_eq_of_lt (V_lt a)]
          simp only [Val.num, Exp.eval, Nat.pow_zero, Nat.mul_one, ← hg h]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
        · next x a =>
          refine ⟨_, ⟨hw, _, rfl, Nat.mod_lt _ (by decide), rfl⟩, ?_⟩
          rw [num (Nat.mod_lt _ (by decide)), show V s a % 2 ^ 64 = V s a from Nat.mod_eq_of_lt (V_lt a)]
          simp only [Val.num, Exp.eval, Nat.pow_zero, Nat.div_one, ← hg h]
        · cases h
    · next d n =>
      split at hj
      · next k =>
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hj
        obtain ⟨rfl, h⟩ := hj
        exact ⟨_, rfl, (num h).symm⟩
      · cases hj
    · next f d q =>
      have mk {y : Exp} (h : opH G.L dep fs 64 q v y = true) (ht : e.eval m (ls v) =
          (f.f (s.get d) (.ofNat 64 (y.eval m (ls v)))).toNat) : ∃ u, (I.bin f d q).Val s u ∧ e.eval m (ls v) = u.toNat :=
        ⟨_, ⟨_, (ho h).1, rfl⟩, ht⟩
      have nm {y : Exp} (h : opH G.L dep fs 64 q v y = true) : (BitVec.ofNat 64 (y.eval m (ls v))).toNat = y.eval m (ls v) :=
        num (ho h).2
      have hd {y : Exp} (h : has fs (.r d) (.e v y) = true) : (s.get d).toNat = y.eval m (ls v) := hg h
      split at hj <;> try rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hj
      · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine mk h2 ?_ <;> simp only [Bin.f, BitVec.toNat_add, hd h1, nm h2, Exp.eval]
        rw [Nat.add_comm]
      · rw [Bool.and_eq_true] at hj
        obtain ⟨h1, h2⟩ := hj
        refine mk h2 ?_
        simp only [Bin.f, BitVec.toNat_sub, hd h1, nm h2, Exp.eval]
        have := (ho h2).2; congr 1; omega
      · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine mk h2 ?_ <;> simp only [Bin.f, BitVec.toNat_and, hd h1, nm h2, Exp.eval]
        rw [Nat.and_comm]
      · next k x =>
        rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hj
        rcases hj with ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> refine mk h2 ?_ <;> rw [Bin.f, BitVec.toNat_and, hd h1, nm h2]
        · exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm
        · rw [Nat.and_comm]; exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm
      · next k x =>
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
        obtain ⟨⟨hk, h1⟩, h2⟩ := hj
        refine mk h2 ?_
        rw [Bin.f, BitVec.toNat_and, hd h1, nm h2]
        simp only [Exp.eval, Nat.and_two_pow_sub_one_eq_mod]
        rw [Nat.pow_mul]; exact (word_mod m _ hk).symm
      · next x =>
        rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hj
        obtain ⟨h0, hj⟩ := hj
        have h0 : x.eval m (ls v) ≠ 0 := hr.fs _ (anyF.mp h0)
        have hx : x.eval m (ls v) < 2 ^ 64 := by
          rcases hj with ⟨h1, -⟩ | ⟨-, h2⟩
          · rw [← hd h1]; exact BitVec.isLt _
          · exact (ho h2).2
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine mk h2 ?_ <;>
          simp only [Bin.f, BitVec.toNat_and, hd h1, nm h2] <;> refine (drop_eq h0 hx).trans ?_
        · rfl
        · rw [Nat.and_comm]; rfl
      · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine mk h2 ?_ <;> simp only [Bin.f, BitVec.toNat_xor, hd h1, nm h2, Exp.eval]
        rw [Nat.xor_comm]
      · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine mk h2 ?_ <;> simp only [Bin.f, BitVec.toNat_or, hd h1, nm h2, Exp.eval]
        rw [Nat.or_comm]
      · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine mk h2 ?_ <;> simp only [Bin.f, BitVec.toNat_mul, hd h1, nm h2, Exp.eval]
        rw [Nat.mul_comm]
      · cases hj
    · next d k =>
      split at hj
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := hj
        refine ⟨_, ⟨⟨h1, h2⟩, rfl⟩, ?_⟩
        simp only [ite_true, Val.num, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Exp.eval, ← hg h]; rfl
      · cases hj
    · next d k =>
      split at hj
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := hj
        refine ⟨_, ⟨⟨h1, h2⟩, rfl⟩, ?_⟩
        simp only [Bool.false_eq_true, ite_false, Val.num, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Exp.eval, ← hg h]; rfl
      · cases hj
    · next d a t =>
      split at hj
      · rw [Bool.and_eq_true] at hj
        refine ⟨_, rfl, ?_⟩
        simp only [ite_true, Val.num, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Exp.eval, ← hg hj.1, ← hg hj.2]; rfl
      · cases hj
    · next d a t =>
      split at hj
      · rw [Bool.and_eq_true] at hj
        refine ⟨_, rfl, ?_⟩
        simp only [Bool.false_eq_true, ite_false, Val.num, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Exp.eval,
          ← hg hj.1, ← hg hj.2]; rfl
      · cases hj
    · next d a => exact ⟨_, rfl, (sumH_ok hj hr.fs).symm⟩
    · next d a =>
      split at hj
      · next e =>
        refine ⟨_, rfl, ?_⟩
        rw [sumH_ok hj hr.fs, num (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 32 < 2 ^ 64))]; rfl
      · cases hj
    · next d a =>
      split at hj
      · next x =>
        rw [Bool.and_eq_true] at hj
        obtain ⟨h, h0⟩ := hj
        have h0 : x.eval m (ls v) ≠ 0 := hr.fs _ (anyF.mp h0)
        have h := hg h
        refine ⟨_, ⟨fun e => h0 ?_, rfl⟩, ?_⟩
        · rw [← h]; unfold V; rw [e]; rfl
        · have e : zeros (s.get a) = R.ctz (V s a) := zeros_ctz fun e => h0 (by rw [← h]; unfold V; rw [e]; rfl)
          rw [e, h]
          exact (num (Nat.lt_of_le_of_lt (ctz_le _) (by decide))).symm
      · cases hj
    · next d a =>
      split at hj
      · next x =>
        have h := hg hj
        refine ⟨_, rfl, ?_⟩
        have e : Cpu.count (s.get a).getLsbD 64 = ((List.range 64).filter ((V s a).testBit ·)).length := rfl
        rw [e, h]
        exact (num (Nat.lt_of_le_of_lt (Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)) (by decide))).symm
      · cases hj
    · next d a =>
      split at hj
      · next c i =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at hj
        obtain ⟨h1, h2⟩ := hj
        have h3 := hr.mem c (i.eval m (ls v) % 2 ^ 32) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (cells_ge c).1)
        rw [h1, ← cellH_ok h2 hr.fs] at h3
        have h4 := h3.1
        exact ⟨_, ⟨_, h3, h4, rfl⟩, (num (Nat.lt_trans h4 (by decide))).symm⟩
      · cases hj
    · cases hj

end Soulgem.C
