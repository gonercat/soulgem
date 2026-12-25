import Soulgem.Machine.CpuSimArg

set_option autoImplicit true

/-! Results and flags: the values of `Soulgem/Machine/Cpu.lean` in the words of Kraken. -/

namespace Soulgem.X86

theorem flags_eq {n : Nat} (v : BitVec n) (cf af of : Bool) : Cpu.flagsOf v cf of = toFlags (.from_result v { cf, af, of }) := rfl

section
variable (w : Width) (a b : BitVec w.bits)

theorem add_flags (c : Bool) :
    let v := a + b + .ofNat w.bits c.toNat
    Cpu.add b a c.toNat = (v, Cpu.flagsOf v (v.unsigned != a.unsigned + b.unsigned + (c.toNat : Nat))
      (v.signed != a.signed + b.signed + (c.toNat : Nat))) := by
  dsimp only
  have hv : b + a + .ofNat w.bits c.toNat = a + b + .ofNat w.bits c.toNat := by rw [BitVec.add_comm b]
  have hn : (a + b + .ofNat w.bits c.toNat).toNat = (a.toNat + b.toNat + c.toNat) % 2 ^ w.bits := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  have ha := a.isLt
  have hb := b.isLt
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  simp only [Cpu.add, hv]
  congr 2
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne]
    simp only [BitVec.unsigned, hn]
    generalize a.toNat = x at *; generalize b.toNat = y at *; generalize c.toNat = k at *
    cases w <;> simp only [Width.bits] at * <;> omega
  · rw [Int.add_comm a.signed]; rfl

theorem sub_flags (c : Bool) :
    let v := b - a - .ofNat w.bits c.toNat
    Cpu.sub b a c.toNat = (v, Cpu.flagsOf v (v.unsigned != b.unsigned - a.unsigned - (c.toNat : Nat))
      (v.signed != b.signed - a.signed - (c.toNat : Nat))) := by
  dsimp only
  have ha := a.isLt
  have hb := b.isLt
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have hn : (b - a - .ofNat w.bits c.toNat).toNat = (2 ^ w.bits + 2 ^ w.bits + b.toNat - a.toNat - c.toNat) % 2 ^ w.bits := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    generalize a.toNat = x at *; generalize b.toNat = y at *; generalize c.toNat = k at *
    cases w <;> simp only [Width.bits] at * <;> omega
  simp only [Cpu.sub]
  congr 2
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne]
    simp only [BitVec.unsigned, hn]
    generalize a.toNat = x at *; generalize b.toNat = y at *; generalize c.toNat = k at *
    cases w <;> simp only [Width.bits] at * <;> omega
end

section
variable {n : Nat} (a : BitVec n) (c : Bool)

theorem iterate_last {α} (f : α → α) (k : Nat) (x : α) : Nat.iterate f (k + 1) x = f (Nat.iterate f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Nat.iterate, ih]

theorem many_last (op : Cpu.Shift) (k : Nat) (x : BitVec n × Bool) : op.many (k + 1) x = op.once (op.many k x) := iterate_last _ k x

theorem many_shl (k : Nat) : Cpu.Shift.many .shl (k + 1) (a, c) = (a <<< (k + 1), (a <<< k).msb) := by
  induction k with
  | zero => simp [Cpu.Shift.many, Nat.iterate, Cpu.Shift.once]
  | succ k ih => rw [many_last, ih]; simp only [Cpu.Shift.once, BitVec.shiftLeft_add]

theorem many_shr (k : Nat) : Cpu.Shift.many .shr (k + 1) (a, c) = (a >>> (k + 1), a.getLsbD k) := by
  induction k with
  | zero => simp [Cpu.Shift.many, Nat.iterate, Cpu.Shift.once]
  | succ k ih => rw [many_last, ih]; simp [Cpu.Shift.once, BitVec.shiftRight_add]

theorem many_sar (k : Nat) : Cpu.Shift.many .sar (k + 1) (a, c) = (a.sshiftRight (k + 1), (a.sshiftRight k).getLsbD 0) := by
  induction k with
  | zero => simp [Cpu.Shift.many, Nat.iterate, Cpu.Shift.once]
  | succ k ih => rw [many_last, ih]; simp [Cpu.Shift.once, BitVec.sshiftRight_add]

theorem wrap {n k i : Nat} (hi : i < n) : (i + k) % n = if i < n - k % n then i + k % n else i - (n - k % n) := by
  have hk := Nat.mod_lt k (show 0 < n by omega)
  rw [show (i + k) % n = (i + k % n) % n from (Nat.add_mod_mod ..).symm]
  generalize k % n = r at *
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem ror_bit (x : BitVec n) (k : Nat) {i : Nat} (hi : i < n) : (x.rotateRight k).getLsbD i = x.getLsbD ((i + k) % n) := by
  rw [BitVec.getLsbD_rotateRight, wrap hi]
  split
  · rw [Nat.add_comm]
  · simp [hi]

theorem rol_bit (x : BitVec n) (k : Nat) {i : Nat} (hi : i < n) : (x.rotateLeft k).getLsbD ((i + k) % n) = x.getLsbD i := by
  have hk := Nat.mod_lt k (show 0 < n by omega)
  rw [BitVec.getLsbD_rotateLeft, wrap hi]
  generalize k % n = r at *
  by_cases h : i < n - r
  · rw [ite_eq_left h, ite_eq_right (by omega)]; simp [show i + r < n by omega]
  · rw [ite_eq_right h, ite_eq_left (by omega)]; congr 1; omega

theorem ror_ror (x : BitVec n) (j k : Nat) : (x.rotateRight j).rotateRight k = x.rotateRight (j + k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ror_bit _ _ hi, ror_bit _ _ (Nat.mod_lt _ (by omega)), ror_bit _ _ hi, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm j]

theorem ror_rol (x : BitVec n) (k : Nat) : (x.rotateLeft k).rotateRight k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ror_bit _ _ hi, rol_bit _ _ hi]

theorem rol_of_ror {x y : BitVec n} {k : Nat} (h : y.rotateRight k = x) : y = x.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hk := Nat.mod_lt k (show 0 < n by omega)
  have : j = ((j + (n - k % n)) % n + k) % n := by
    rw [Nat.mod_add_mod, show (j + (n - k % n) + k) % n = (j + (n - k % n) + k % n) % n from (Nat.add_mod_mod ..).symm,
      show j + (n - k % n) + k % n = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hi := Nat.mod_lt (j + (n - k % n)) (show 0 < n by omega)
  rw [this, rol_bit _ _ hi, ← h, ror_bit _ _ hi]

theorem rol_rol (x : BitVec n) (j k : Nat) : (x.rotateLeft j).rotateLeft k = x.rotateLeft (j + k) := by
  refine rol_of_ror ?_
  rw [Nat.add_comm, ← ror_ror, ror_rol, ror_rol]

theorem once_rol (hn : 1 < n) : Cpu.Shift.once .rol (a, c) = (a.rotateLeft 1, (a.rotateLeft 1).getLsbD 0) := by
  have h : a <<< 1 ||| BitVec.ofNat n a.msb.toNat = a.rotateLeft 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hn]
    by_cases h0 : i = 0
    · subst h0; cases h : a.msb <;> simp_all [BitVec.msb_eq_getLsbD_last]
    · cases a.msb <;> simp [hi, h0, BitVec.getLsbD_eq_getElem (show i - 1 < n by omega)]
  simp only [Cpu.Shift.once, h, Prod.mk.injEq, true_and]
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hn, BitVec.msb_eq_getLsbD_last]; simp

theorem many_rol (hn : 1 < n) (k : Nat) : Cpu.Shift.many .rol (k + 1) (a, c) = (a.rotateLeft (k + 1), (a.rotateLeft (k + 1)).getLsbD 0) := by
  induction k with
  | zero => exact once_rol a c hn
  | succ k ih => rw [many_last, ih, once_rol _ _ hn, rol_rol]

end

section
variable {n : Nat} (a b : BitVec n)

theorem mul_nat : (Cpu.multiply false a b).1.toNat = a.toNat * b.toNat := by
  have ha : a.toNat < 2 ^ (2 * n) := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b.toNat < 2 ^ (2 * n) := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have := BitVec.toNat_mul_toNat_lt (x := a) (y := b)
  simp only [Cpu.multiply, Bool.false_eq_true, ite_false, BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.mod_eq_of_lt (by rwa [Nat.mul_comm 2])

theorem mul_low (signed : Bool) : (Cpu.multiply signed a b).1.setWidth n = a * b := by
  cases signed <;> simp only [Cpu.multiply, Bool.false_eq_true, ite_false, ite_true]
  · rw [BitVec.setWidth_mul _ _ (by omega)]; simp [show n ≤ 2 * n by omega]
  · rw [BitVec.setWidth_mul _ _ (by omega)]
    have : ∀ x : BitVec n, (x.signExtend (2 * n)).setWidth n = x := by
      intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]; simp [hi, show i < 2 * n by omega]
    rw [this, this]

theorem ofInt_nat (k : Nat) (x : Nat) : BitVec.ofInt k (x : Int) = BitVec.ofNat k x := BitVec.ofInt_natCast ..

theorem mul_high : ((Cpu.multiply false a b).1 >>> n).setWidth n = BitVec.ofInt n ((a.unsigned * b.unsigned) >>> n) := by
  apply BitVec.eq_of_toNat_eq
  have : (a.unsigned * b.unsigned) >>> n = ((a.toNat * b.toNat) >>> n : Nat) := rfl
  rw [this, ofInt_nat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, mul_nat, BitVec.toNat_ofNat]

theorem mul_big : (Cpu.multiply false a b).2 = ((a * b).unsigned != a.unsigned * b.unsigned) := by
  have h : (Cpu.multiply false a b).2 = ((Cpu.multiply false a b).1 != ((Cpu.multiply false a b).1.setWidth n).setWidth (2 * n)) := rfl
  rw [h, mul_low, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Decidable.not_iff_not, ← BitVec.toNat_inj, mul_nat, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (a * b).isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp only [BitVec.unsigned]
  omega

theorem imul_int (hn : 0 < n) : (Cpu.multiply true a b).1.toInt = a.toInt * b.toInt := by
  have h : ∀ x : BitVec n, x.toInt.natAbs ≤ 2 ^ (n - 1) := by
    intro x
    have h1 := BitVec.toInt_lt (x := x); have h2 := BitVec.le_toInt x
    have : ((2 ^ (n - 1) : Nat) : Int) = 2 ^ (n - 1) := by simp
    omega
  have hm := Nat.mul_le_mul (h a) (h b)
  rw [← Int.natAbs_mul, ← Nat.pow_add] at hm
  have e : 2 ^ (2 * n) = 4 * 2 ^ (n - 1 + (n - 1)) := by rw [show 2 * n = 2 + (n - 1 + (n - 1)) by omega, Nat.pow_add]
  have pos : 0 < 2 ^ (n - 1 + (n - 1)) := Nat.two_pow_pos _
  simp only [Cpu.multiply, ite_true, BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (show n ≤ 2 * n by omega)]
  generalize a.toInt * b.toInt = v at *
  rw [e]
  generalize 2 ^ (n - 1 + (n - 1)) = q at *
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem imul_ofInt (hn : 0 < n) : (Cpu.multiply true a b).1 = BitVec.ofInt (2 * n) (a.toInt * b.toInt) := by
  rw [← imul_int a b hn, BitVec.ofInt_toInt]

theorem imul_low : BitVec.ofInt n (a.toInt * b.toInt) = a * b := by rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem imul_big (hn : 0 < n) : (Cpu.multiply true a b).2 = ((a * b).signed != a.signed * b.signed) := by
  have h : (Cpu.multiply true a b).2 = ((Cpu.multiply true a b).1 != ((Cpu.multiply true a b).1.setWidth n).signExtend (2 * n)) := rfl
  rw [h, mul_low, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Decidable.not_iff_not, ← BitVec.toInt_inj, imul_int a b hn,
    BitVec.toInt_signExtend_of_le (by omega)]
  exact eq_comm
end

end Soulgem.X86
