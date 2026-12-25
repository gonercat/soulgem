import Soulgem.Machine.CpuSimShift

set_option autoImplicit true

namespace Soulgem.X86

variable {e : Elf} {g : List Range} {W : Cpu.World} {m : MachineData}

set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

variable [labels : Labels] {p : Std.Rco Int64}

abbrev OpX (p : Std.Rco Int64) (m : MachineData) (x : Extra) : Effects :=
  @Extra.interp labels (sizeOf false) x m p (fun s => .done ⟨s, p.upper⟩)

macro "oursx " y:term : tactic => `(tactic| (refine Follows.congr (y := $y) ?_ rfl; dsimp only [OpX, Extra.interp, undefinedFlags, undefinedValue]))

theorem flags_end (f : Cpu.Flags) : Follows e g W m p.upper.toBitVec (Cpu.setFlags f) (.done ⟨{ m with status := status f }, p.upper⟩) := .done rfl

theorem bt_ok (hW : Fits e g W) {w : Width} {a n o} (hn : Back.src false w n = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.bt w.bits a n).run (OpX p m (.bt (.reg (low w a)) o)) := by
  oursx (do
    let a ← Cpu.getReg w.bits a
    let n ← n.read w.bits
    Cpu.setFlags { W.flags with cf := a.getLsbD (n.toNat % w.bits) })
  exact .step (getReg_eq w a) <| (sim_src hW hn).ends fun n => .undefined (status W.flags) (flags_end _)

theorem shiftx_ok (hW : Fits e g W) (op : Cpu.Shift) (k : ShiftX) (hk : op = .shl ∧ k = .shl ∨ op = .shr ∧ k = .shr)
    {w : Width} (hw : w = .W32 ∨ w = .W64) {d s n o} (hs : Back.place false w s = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.shiftx op w.bits d s n).run (OpX p m (.shiftx k (low w d) o (low w n))) := by
  let fin (n a : BitVec w.bits) : Cpu.M Unit := Cpu.setReg d (op.many (Cpu.maskCount w.bits n.toNat) (a, false)).1
  have own : (Cpu.Instr.shiftx op w.bits d s n).run W (abs m p.upper.toBitVec) =
    (do let n ← Cpu.getReg w.bits n; let a ← s.read w.bits; fin n a : Cpu.M Unit) W (abs m p.upper.toBitVec) := rfl
  refine .congr ?_ (own.trans (swap (sim_read (labels := labels) (p := p) hW hs) (sim_get w n) fun a n => fin n a))
  dsimp only [OpX, Extra.interp]
  refine (sim_read hW hs).ends fun a => .step (getReg_eq w n) ?_
  have hm : ∀ n, Cpu.maskCount w.bits n = n % w.bits := by rcases hw with rfl | rfl <;> exact fun _ => rfl
  dsimp only [fin]
  rw [hm]
  generalize (m.regs.get (low w n)).toNat % w.bits = c
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show (Cpu.Shift.many .shl c (a, false)).1 = a <<< c by cases c <;> first | rw [many_shl] | simp [Cpu.Shift.many, Nat.iterate]]
    exact set_ends w d _
  · rw [show (Cpu.Shift.many .shr c (a, false)).1 = a >>> c by cases c <;> first | rw [many_shr] | simp [Cpu.Shift.many, Nat.iterate]]
    exact set_ends w d _

theorem popcnt_ok (hW : Fits e g W) {w : Width} {d s o} (hs : Back.place false w s = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.popcnt w.bits d s).run (OpX p m (.popcnt (low w d) o)) := by
  oursx (do
    let v ← s.read w.bits
    Cpu.setReg d (BitVec.ofNat w.bits (ones v))
    Cpu.setFlags { cf := false, zf := v == 0, sf := false, of := false })
  exact (sim_read hW hs).ends fun v => .undefined (status { cf := false, zf := v == 0, sf := false, of := false })
    (.step (setReg_eq w d _) (flags_end _))

theorem tzcnt_ok (hW : Fits e g W) {w : Width} {d s o} (hs : Back.place false w s = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.tzcnt w.bits d s).run (OpX p m (.tzcnt (low w d) o)) := by
  let fin (v : BitVec w.bits) : Cpu.M Unit := do
    if v = 0 then Cpu.setReg d (← read).word
    else Cpu.setReg d (BitVec.ofNat w.bits (Cpu.count (fun i => v &&& .ofNat w.bits (2 ^ (i + 1) - 1) == 0) w.bits))
    Cpu.setFlags W.flags
  refine .congr (y := do let v ← s.read w.bits; fin v) ?_ ?_
  · dsimp only [OpX, Extra.interp, undefinedFlags, undefinedValue, low]
    refine (sim_read hW hs).ends fun v => .undefined (status W.flags) ?_
    dsimp only [fin]
    by_cases hv : v = 0
    · rw [ite_eq_left hv, ite_eq_left hv]
      let _ : NondetSupportingType Width.W64.type := .bitvec .W64
      exact .undefined (α := Width.W64.type) W.word (.step (m' := m) (v := W) rfl (.step (setReg_eq .W64 d W.word) (flags_end _)))
    · rw [ite_eq_right hv, ite_eq_right hv, zeros_eq v hv]
      exact .step (setReg_eq w d _) (flags_end _)
  · rfl

theorem ud2_ok : Follows e g W m p.upper.toBitVec Cpu.Instr.ud2.run (OpX p m .ud2) := .fault rfl

end Soulgem.X86
