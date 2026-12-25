import Soulgem.Machine.CpuSimAlu
import Soulgem.Machine.CpuSimBits

set_option autoImplicit true

/-! Integer instructions: what `Soulgem/Machine/Cpu.lean` does, Kraken's operation allows. -/

namespace Soulgem.X86

variable {e : Elf} {g : List Range} {W : Cpu.World} {m : MachineData}
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

variable [labels : Labels] {short : Bool} {p : Std.Rco Int64}

abbrev Op1 (short : Bool) (p : Std.Rco Int64) (m : MachineData) {w : Width} (o : Operation w) : Effects :=
  @Operation.interp labels (sizeOf short) w o p m (fun s => .done ⟨s, p.upper⟩) (fun a s => .done ⟨s, a⟩)

abbrev flagsAt (m : MachineData) : Cpu.Flags := toFlags m.status

theorem finish (hW : Fits e g W) {w : Width} {d : Cpu.Loc} {o : RegOrMem w} (hd : Back.place short w d = some o) (f : StatusFlags) (v : w.type) :
    Follows e g W m p.upper.toBitVec (do Cpu.setFlags (toFlags f); d.write v)
      (@MachineData.set w labels (sizeOf short) { m with status := f } o v p fun s => .done ⟨s, p.upper⟩) :=
  .step rfl (sim_write hW hd v).last

theorem finish_same (hW : Fits e g W) {w : Width} {d : Cpu.Loc} {o : RegOrMem w} (hd : Back.place short w d = some o) (v : w.type) :
    Follows e g W m p.upper.toBitVec (do Cpu.setFlags (flagsAt m); d.write v)
      (@MachineData.set w labels (sizeOf short) m o v p fun s => .done ⟨s, p.upper⟩) := finish hW hd m.status v

macro "opens " h:term : tactic => `(tactic| (refine Follows.congr ?_ $h; dsimp only [Op1, Back.alu, Back.unary, Back.shift, Operation.interp]))

macro "ours " y:term : tactic => `(tactic| (refine Follows.congr (y := $y) ?_ rfl; dsimp only [Op1, Back.alu, Back.unary, Back.shift, Operation.interp]))

theorem mov_ok (hW : Fits e g W) {w : Width} {d s o o'} (hd : Back.place short w d = some o) (hs : Back.src short w s = some o') :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.mov w.bits d s).run (Op1 short p m (.mov o o')) := by
  ours (do let v ← s.read w.bits; d.write v)
  exact (sim_src hW hs).ends fun v => (sim_write hW hd v).last

theorem set_ends (w : Width) (r : Cpu.Reg) (v : w.type) :
    Follows e g W m p.upper.toBitVec (Cpu.setReg r v) (.done ⟨m.setReg (low w r) v, p.upper⟩) := .done (setReg_eq w r v)

theorem extend_ok (hW : Fits e g W) (signed : Bool) {w f : Width} {d s o} (hs : Back.place short f s = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.extend signed w.bits f.bits d s).run
      (Op1 short p m (if signed then .movsx (.reg (low w d)) o else .movzx (.reg (low w d)) o)) := by
  cases signed
  · ours (do let v ← s.read f.bits; Cpu.setReg d (v.setWidth w.bits))
    exact (sim_read hW hs).ends fun v => set_ends w d _
  · ours (do let v ← s.read f.bits; Cpu.setReg d (v.signExtend w.bits))
    exact (sim_read hW hs).ends fun v => set_ends w d _

theorem lea_ok {w : Width} {d a o} (ha : Back.mem short a = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.lea w.bits d a).run (Op1 short p m (.lea (low w d) o)) := by
  have : (@AddrExpr.interp labels (sizeOf short) o m.regs p).setWidth w.bits = (a.at (abs m p.upper.toBitVec)).setWidth w.bits := by
    rw [← addr_eq ha]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 64 from Nat.lt_of_lt_of_le hi (bits_le w)]
  refine .congr (y := Cpu.setReg d ((@AddrExpr.interp labels (sizeOf short) o m.regs p).setWidth w.bits)) (set_ends w d _) ?_
  rw [this]; rfl

theorem holds_eq {n : Nat} {c : CondCode} (h : Back.cc n = some c) : Cpu.holds n (flagsAt m) = c.interp m.status := by
  unfold Back.cc at h
  unfold flagsAt toFlags
  generalize m.status = s
  obtain ⟨cf, pf, af, zf, sf, of⟩ := s
  split at h <;> cases h <;> revert cf pf af zf sf of <;> decide

theorem cmov_ok {n c} (hc : Back.cc n = some c) {w : Width} {d s} :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.cmov n w.bits d s).run (Op1 short p m (.cmovcc c (low w d) (.reg (low w s)))) := by
  ours (do
    let v ← Cpu.getReg w.bits (if Cpu.holds n (flagsAt m) then s else d)
    Cpu.setReg d v)
  refine .step (getReg_eq w _) ?_
  rw [holds_eq hc]
  show Follows e g W m p.upper.toBitVec _
    (.done ⟨m.setReg (low w d) (if c.interp m.status = true then m.regs.get (low w s) else m.regs.get (low w d)), p.upper⟩)
  rw [← apply_ite (fun r => m.regs.get (low w r))]; exact set_ends w d _

theorem set_ok (hW : Fits e g W) {n c} (hc : Back.cc n = some c) {d o} (hd : Back.place short .W8 d = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.set n d).run (Op1 short p m (.setcc c o)) := by
  refine .congr (y := d.write (BitVec.ofNat 8 (Cpu.holds n (flagsAt m)).toNat)) ?_ rfl
  rw [holds_eq hc]; exact (sim_write (w := .W8) hW hd _).last

theorem add_flags0 (w : Width) (a b : BitVec w.bits) : Cpu.add b a 0 = (a + b, Cpu.flagsOf (a + b) ((a + b).unsigned != a.unsigned + b.unsigned)
    ((a + b).signed != a.signed + b.signed)) := by
  have := add_flags w a b false
  simpa only [Bool.toNat_false, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Int.natCast_zero, Int.add_zero] using this

theorem sub_flags0 (w : Width) (a b : BitVec w.bits) : Cpu.sub b a 0 = (b - a, Cpu.flagsOf (b - a) ((b - a).unsigned != b.unsigned - a.unsigned)
    ((b - a).signed != b.signed - a.signed)) := by
  have := sub_flags w a b false
  simpa only [Bool.toNat_false, BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Int.natCast_zero, Int.sub_zero] using this

theorem finish_flags (hW : Fits e g W) {w : Width} {d : Cpu.Loc} {o : RegOrMem w} (hd : Back.place short w d = some o) (v : BitVec w.bits) (cf af of : Bool) :
    Follows e g W m p.upper.toBitVec (do Cpu.setFlags (Cpu.flagsOf v cf of); d.write v)
      (@MachineData.set w labels (sizeOf short) { m with status := .from_result v { cf, af, of } } o v p fun s => .done ⟨s, p.upper⟩) := by
  rw [flags_eq v cf af of]; exact finish hW hd _ v

theorem only_flags (w : Width) (v : BitVec w.bits) (cf af of : Bool) :
    Follows e g W m p.upper.toBitVec (Cpu.setFlags (Cpu.flagsOf v cf of)) (.done ⟨{ m with status := .from_result v { cf, af, of } }, p.upper⟩) := by
  rw [flags_eq v cf af of]; exact .done rfl

theorem alu_ok (hW : Fits e g W) (op : Cpu.Alu) {w : Width} {d s o o'} (hd : Back.place short w d = some o) (hs : Back.src short w s = some o') :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.alu op w.bits d s).run (Op1 short p m (Back.alu op o o')) := by
  have rs := sim_src (m := m) (p := p) hW hs
  have rd := sim_read (m := m) (p := p) hW hd
  let fin (a b : BitVec w.bits) : Cpu.M Unit := do
    Cpu.setFlags (op.run a b (flagsAt m)).2
    unless op = .cmp || op = .test do d.write (op.run a b (flagsAt m)).1
  have own : (Cpu.Instr.alu op w.bits d s).run W (abs m p.upper.toBitVec) =
      (do let b ← s.read w.bits; let a ← d.read w.bits; fin a b : Cpu.M Unit) W (abs m p.upper.toBitVec) := rfl
  have own' := own.trans (swap rd rs fin)
  cases op with
  | add =>
    refine .congr (rs.ends fun b => rd.ends fun a => ?_) own
    show Follows _ _ _ _ _ (do Cpu.setFlags (Cpu.add a b 0).2; d.write (Cpu.add a b 0).1) _
    rw [add_flags0 w b a]; exact finish_flags hW hd ..
  | adc =>
    refine .congr (rs.ends fun b => rd.ends fun a => ?_) own
    show Follows _ _ _ _ _ (do Cpu.setFlags (Cpu.add a b m.status.cf.toNat).2; d.write (Cpu.add a b m.status.cf.toNat).1) _
    rw [add_flags w b a]; exact finish_flags hW hd ..
  | sub =>
    refine .congr (rs.ends fun b => rd.ends fun a => ?_) own
    show Follows _ _ _ _ _ (do Cpu.setFlags (Cpu.sub a b 0).2; d.write (Cpu.sub a b 0).1) _
    rw [sub_flags0 w b a]; exact finish_flags hW hd ..
  | sbb =>
    refine .congr (rs.ends fun b => rd.ends fun a => ?_) own
    show Follows _ _ _ _ _ (do Cpu.setFlags (Cpu.sub a b m.status.cf.toNat).2; d.write (Cpu.sub a b m.status.cf.toNat).1) _
    rw [sub_flags w b a]; exact finish_flags hW hd ..
  | cmp =>
    opens own'
    refine rd.ends fun a => rs.ends fun b => ?_
    show Follows _ _ _ _ _ (Cpu.setFlags (Cpu.sub a b 0).2) _
    rw [sub_flags0 w b a]; exact only_flags w ..
  | test => opens own'; exact rd.ends fun a => rs.ends fun b => .undefined false (only_flags w (a &&& b) ..)
  | and => opens own'; exact rd.ends fun a => rs.ends fun b => .undefined false (finish_flags hW hd (a &&& b) ..)
  | or => opens own'; exact rd.ends fun a => rs.ends fun b => .undefined false (finish_flags hW hd (a ||| b) ..)
  | xor => opens own'; exact rd.ends fun a => rs.ends fun b => .undefined false (finish_flags hW hd (a ^^^ b) ..)

theorem one_facts (w : Width) : (1 : BitVec w.bits).unsigned = 1 ∧ (1 : BitVec w.bits).signed = 1 := by
  cases w <;> decide

theorem unary_ok (hW : Fits e g W) (op : Cpu.Unary) {w : Width} {d o} (hd : Back.place short w d = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.unary op w.bits d).run (Op1 short p m (Back.unary op o)) := by
  have rd := sim_read (m := m) (p := p) hW hd
  cases op with
  | not =>
    ours (do let a ← d.read w.bits; Cpu.setFlags (flagsAt m); d.write (~~~a))
    exact rd.ends fun a => finish_same hW hd (~~~a)
  | neg =>
    ours (do let a ← d.read w.bits; Cpu.setFlags (Cpu.sub 0 a 0).2; d.write (Cpu.sub 0 a 0).1)
    refine rd.ends fun a => ?_
    rw [sub_flags0 w a 0, show (0 : BitVec w.bits) - a = -a from BitVec.zero_sub a]
    have h1 : ((-a).unsigned != (0 : BitVec w.bits).unsigned - a.unsigned) = (a != 0) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, Decidable.not_iff_not, ← BitVec.toNat_inj]
      simp only [BitVec.unsigned, BitVec.toNat_neg]
      have := a.isLt
      generalize a.toNat = x at *
      cases w <;> simp only [Width.bits] at * <;> simp <;> omega
    have h3 : ((-a).signed != (0 : BitVec w.bits).signed - a.signed) = ((-a).signed != -a.signed) := by simp [BitVec.signed]
    rw [h1, h3]; exact finish_flags hW hd ..
  | inc =>
    ours (do
      let a ← d.read w.bits
      Cpu.setFlags { (Cpu.add a 1 0).2 with cf := m.status.cf }
      d.write (Cpu.add a 1 0).1)
    refine rd.ends fun a => ?_
    rw [add_flags0 w 1 a, (one_facts w).1, (one_facts w).2, BitVec.add_comm 1, Int.add_comm 1 a.signed]
    exact finish_flags hW hd (a + 1) m.status.cf ..
  | dec =>
    ours (do
      let a ← d.read w.bits
      Cpu.setFlags { (Cpu.sub a 1 0).2 with cf := m.status.cf }
      d.write (Cpu.sub a 1 0).1)
    refine rd.ends fun a => ?_
    rw [sub_flags0 w 1 a, (one_facts w).1, (one_facts w).2]
    exact finish_flags hW hd (a - 1) m.status.cf ..

end Soulgem.X86
