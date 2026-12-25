import Soulgem.Machine.CpuSim

set_option autoImplicit true

/-! Registers, addresses and operands: the translation of `Soulgem/Machine/Decode.lean` keeps their meaning. -/

namespace Soulgem.X86

variable {e : Elf} {g : List Range} {W : Cpu.World} {m : MachineData} {pc : Cpu.Word}

theorem width_eq {n : Nat} {w : Width} (h : width? n = some w) : n = w.bits := by
  unfold width? at h; split at h <;> cases h <;> rfl

theorem wide_eq {n : Nat} {w : Width} (h : wide? n = some w) : n = w.bits ∧ (w = .W32 ∨ w = .W64) := by
  unfold wide? at h; split at h <;> cases h <;> simp [Width.bits]

theorem bits_le (w : Width) : w.bits ≤ 64 := by cases w <;> decide

theorem reg64_inj : ∀ {a b : Cpu.Reg}, reg64 a = reg64 b ↔ a = b := by decide
theorem get64_set64 (s : Reg64s) (r q : Reg64) (v : BitVec 64) : (s.set64 r v).get64 q = if q = r then v else s.get64 q := by
  cases r <;> cases q <;> rfl

def upd (m : MachineData) (r : Cpu.Reg) (v : BitVec 64) : MachineData := { m with regs := m.regs.set64 (reg64 r) v }

theorem put_eq (r : Cpu.Reg) (v : BitVec 64) :
    Cpu.putReg r v W (abs m pc) = some ((), abs (upd m r v) pc) := by
  refine congrArg (fun s => some ((), s)) ?_
  simp only [abs, upd, Cpu.State.mk.injEq, and_true]
  funext q
  simp only [get64_set64, reg64_inj]

theorem replaceLow_eq (x : BitVec 64) (n : Nat) (hn : n ≤ 64) (v : BitVec n) : x.replaceLow v = x >>> n <<< n ||| v.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.append_eq, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h : i < n
  · simp [h]
  · simp [h, show i - n < 64 - n by omega, BitVec.getLsbD_of_ge v i (by omega)]

theorem take_drop_eq (x : BitVec 64) (k n : Nat) (h : k + n ≤ 64) : (x.drop k).take n = (x >>> k).setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, BitVec.drop, hi, show i < 64 - k by omega]

theorem high_eq (x : BitVec 64) (v : BitVec 8) :
    x.replaceLow (BitVec.append v ((x.drop 0).take 8)) = x &&& ~~~(0xff00 : BitVec 64) ||| v.setWidth 64 <<< 8 := by
  rw [take_drop_eq _ _ _ (by decide)]
  rw [replaceLow_eq _ _ (by decide)]
  have mask : ∀ i < 64, (0xff00 : BitVec 64).getLsbD i = (decide (8 ≤ i) && decide (i < 16)) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.append_eq, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_and, BitVec.getLsbD_not, mask i hi, hi,
    decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show ¬ 8 ≤ i by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show 8 ≤ i by omega, show i - 8 < 64 by omega]
    · simp [h8, h16, BitVec.getLsbD_of_ge v (i - 8) (by omega), show 16 + (i - 16) = i by omega]

theorem low_get (w : Width) (r : Cpu.Reg) : m.regs.get (low w r) = ((abs m pc).reg r).setWidth w.bits :=
  take_drop_eq _ 0 _ (by have := bits_le w; omega)

theorem low_set (w : Width) (r : Cpu.Reg) (v : w.type) : m.setReg (low w r) v = upd m r
    (if 32 ≤ w.bits then v.setWidth 64 else m.regs.get64 (reg64 r) >>> w.bits <<< w.bits ||| v.setWidth 64) := by
  have : (if 32 ≤ w.bits then v.setWidth 64 else m.regs.get64 (reg64 r) >>> w.bits <<< w.bits ||| v.setWidth 64) =
      match w, v with
      | .W64, v => v
      | .W32, v => v.zeroExtend 64
      | .W16, v => (m.regs.get64 (reg64 r)).replaceLow v
      | .W8, v => (m.regs.get64 (reg64 r)).replaceLow v := by
    cases w
    · exact (replaceLow_eq _ 8 (by decide) _).symm
    · exact (replaceLow_eq _ 16 (by decide) _).symm
    · rfl
    · exact BitVec.setWidth_eq v
  rw [this]; cases w <;> rfl

theorem getReg_eq (w : Width) (r : Cpu.Reg) : Cpu.getReg w.bits r W (abs m pc) = some (m.regs.get (low w r), abs m pc) := by
  rw [low_get (pc := pc)]; rfl

theorem setReg_eq (w : Width) (r : Cpu.Reg) (v : w.type) : Cpu.setReg r v W (abs m pc) = some ((), abs (m.setReg (low w r) v) pc) := by
  rw [low_set]; exact put_eq r _

theorem sim_get (w : Width) (r : Cpu.Reg) : Reads e g W m pc (Cpu.getReg w.bits r) (fun ret => ret (m.regs.get (low w r)) m) :=
  .of_eq (getReg_eq w r)

theorem sim_set (w : Width) (r : Cpu.Reg) (v : w.type) : Sim e g W m pc (Cpu.setReg r v) (fun ret => ret () (m.setReg (low w r) v)) :=
  .of_eq (setReg_eq w r v)

theorem ofInt_take (n : Nat) (x : BitVec 64) (h : n ≤ 64) : BitVec.ofInt n (x.take n).toInt = x.setWidth n := by
  rw [BitVec.ofInt_toInt]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, hi]

theorem ofInt_toInt_le (n : Nat) (x : BitVec 64) (h : n ≤ 64) : BitVec.ofInt n x.toInt = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  have hd : (2 : Nat) ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 h
  have : (x.toInt % (2 ^ n : Nat)) = (x.toNat : Int) % (2 ^ n : Nat) := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
    split
    · exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 hd)
    · rw [Int.sub_emod, Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 hd),
        Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.2 hd), Int.sub_zero, Int.emod_emod]
  rw [BitVec.toNat_ofInt, this, BitVec.toNat_setWidth]
  exact Int.toNat_natCast (x.toNat % 2 ^ n)

abbrev sizeOf (short : Bool) : AddressSize := ⟨if short then .W32 else .W64⟩

theorem interp_eq [labels : Labels] (short : Bool) (base : Option RegOrRip) (idx : Option AddrIndex) (d : Cpu.Word) (p : Std.Rco Int64) :
    (@AddrExpr.interp labels (sizeOf short) ⟨base, idx, Back.int d⟩ m.regs p).setWidth 64 =
      let sum := (match base with | none => 0 | some (.reg r) => m.regs.get64 r | some .rip => p.upper.toBitVec) +
        (match idx with | none => 0 | some ⟨r, c⟩ => m.regs.get64 r * .ofNat 64 c.bytes) + d
      if short then (sum.setWidth 32).setWidth 64 else sum := by
  have key : ∀ size : Width, size = .W64 ∨ size = .W32 → @AddrExpr.interp labels ⟨size⟩ ⟨base, idx, Back.int d⟩ m.regs p =
      ((match base with | none => 0 | some (.reg r) => m.regs.get64 r | some .rip => p.upper.toBitVec) +
        (match idx with | none => 0 | some ⟨r, c⟩ => m.regs.get64 r * .ofNat 64 c.bytes) + d).setWidth size.bits := by
    intro size hs
    have hb := bits_le size
    simp only [AddrExpr.interp, Back.int, ConstExpr.interp, BitVec.ofInt_add]
    rw [BitVec.setWidth_add _ _ hb, BitVec.setWidth_add _ _ hb]
    congr 1
    · congr 1
      · rcases base with _ | _ | r
        · simp
        · exact ofInt_take _ _ hb
        · exact ofInt_toInt_le _ _ hb
      · rcases idx with _ | ⟨r, c⟩
        · simp
        · simp only [BitVec.ofInt_mul, BitVec.setWidth_mul _ _ hb]
          congr 1
          · exact ofInt_take _ _ hb
          · cases c <;> rcases hs with rfl | rfl <;> rfl
    · exact ofInt_toInt_le _ _ hb
  cases short
  · exact (congrArg _ (key .W64 (.inl rfl))).trans ((BitVec.setWidth_eq _).trans (BitVec.setWidth_eq _))
  · exact congrArg _ (key .W32 (.inr rfl))

theorem addr_eq [labels : Labels] {short : Bool} {a : Cpu.Addr} {o : AddrExpr} (h : Back.mem short a = some o) (p : Std.Rco Int64) :
    (@AddrExpr.interp labels (sizeOf short) o m.regs p).setWidth 64 = a.at (abs m p.upper.toBitVec) := by
  obtain ⟨base, idx, disp, sh⟩ := a
  unfold Back.mem at h
  dsimp only at h
  split at h
  · next hsh =>
    subst hsh
    split at h <;> cases h <;> rw [interp_eq] <;> cases base <;> rfl
  · cases h

section
variable [labels : Labels] {short : Bool} {p : Std.Rco Int64}

theorem sim_read (hW : Fits e g W) {w : Width} {l : Cpu.Loc} {o : RegOrMem w} (h : Back.place short w l = some o) :
    Reads e g W m p.upper.toBitVec (l.read w.bits) (@RegOrMem.interp w labels (sizeOf short) o m p) := by
  unfold Back.place at h
  split at h
  · cases h; exact sim_get w _
  · next r =>
    split at h
    · obtain ⟨o', ho, rfl⟩ := Option.map_eq_some_iff.1 h
      have : m.regs.get o' = ((m.regs.get64 (reg64 r)).drop 8).take 8 := by unfold Back.high at ho; split at ho <;> cases ho <;> rfl
      apply Reads.of_eq
      show some (_, abs m p.upper.toBitVec) = some (m.regs.get o', _)
      rw [this, take_drop_eq _ 8 8 (by decide)]; rfl
    · cases h
  · next a =>
    obtain ⟨o', ho, rfl⟩ := Option.map_eq_some_iff.1 h
    refine (sim_load hW w (a.at (abs m p.upper.toBitVec))).congr rfl ?_
    rw [← addr_eq ho]; rfl

theorem sim_write (hW : Fits e g W) {w : Width} {l : Cpu.Loc} {o : RegOrMem w} (h : Back.place short w l = some o) (v : w.type) :
    Sim e g W m p.upper.toBitVec (l.write v) (fun ret => @MachineData.set w labels (sizeOf short) m o v p (ret ())) := by
  unfold Back.place at h
  split at h
  · cases h; exact sim_set w _ v
  · next r =>
    split at h
    · obtain ⟨o', ho, rfl⟩ := Option.map_eq_some_iff.1 h
      have : m.setReg o' v = upd m r ((m.regs.get64 (reg64 r)).replaceLow (BitVec.append v (((m.regs.get64 (reg64 r)).drop 0).take 8))) := by
        unfold Back.high at ho; split at ho <;> cases ho <;> rfl
      apply Sim.of_eq
      show _ = some ((), abs (m.setReg o' v) _)
      rw [this, high_eq]
      exact put_eq r _
    · cases h
  · next a =>
    obtain ⟨o', ho, rfl⟩ := Option.map_eq_some_iff.1 h
    refine (sim_store hW (a.at (abs m p.upper.toBitVec)) v).congr rfl ?_
    rw [← addr_eq ho]; rfl

theorem sim_src (hW : Fits e g W) {w : Width} {l : Cpu.Src} {o : Operand w} (h : Back.src short w l = some o) :
    Reads e g W m p.upper.toBitVec (l.read w.bits) (@Operand.interp w labels (sizeOf short) o m p) := by
  cases l with
  | loc l => obtain ⟨o', ho, rfl⟩ := Option.map_eq_some_iff.1 h; exact sim_read hW ho
  | imm v => cases h; exact (Reads.of_eq (v := BitVec.setWidth _ v) rfl).congr rfl rfl

end

def status (f : Cpu.Flags) : StatusFlags := ⟨f.cf, false, false, f.zf, f.sf, f.of⟩

end Soulgem.X86
