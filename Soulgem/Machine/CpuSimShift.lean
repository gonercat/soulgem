import Soulgem.Machine.CpuSimOp

set_option autoImplicit true

namespace Soulgem.X86

variable {e : Elf} {g : List Range} {W : Cpu.World} {m : MachineData}

set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

variable [labels : Labels] {short : Bool} {p : Std.Rco Int64}

theorem times_ok {n : Cpu.Src} {c : ShiftCountExpr} (h : Back.times n = some c) (w : Width) :
    ∃ v, n.read 8 W (abs m p.upper.toBitVec) = some (v, abs m p.upper.toBitVec) ∧ Cpu.maskCount w.bits v.toNat = c.interpMasked m p w := by
  have key : ∀ x : BitVec 8, Cpu.maskCount w.bits x.toNat = x.toNat &&& (match w with | .W64 => 0x3f | _ => 0x1f) := by
    intro x
    cases w <;> simp only [Cpu.maskCount, Width.bits] <;>
      first | exact (Nat.and_two_pow_sub_one_eq_mod _ 5).symm | exact (Nat.and_two_pow_sub_one_eq_mod _ 6).symm
  unfold Back.times at h
  split at h
  · next v =>
    cases h
    refine ⟨v.setWidth 8, rfl, (key _).trans ?_⟩
    have : v.setWidth 8 = ((Back.int v).interp p).toBitVec.take 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [Back.int, ConstExpr.interp, BitVec.take, hi]
    rw [this]; rfl
  · cases h
    refine ⟨m.regs.get (low .W8 1), getReg_eq .W8 1, (key _).trans ?_⟩
    have : m.regs.get (low .W8 1) = m.regs.rcx.toBitVec.take 8 := by
      show (m.regs.rcx.toBitVec.drop 0).take 8 = _
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.take, BitVec.drop, show i < 64 by omega]
    rw [this]; rfl
  · cases h

theorem shift_ok (hW : Fits e g W) (op : Cpu.Shift) {w : Width} {d n o c} (hd : Back.place short w d = some o) (hn : Back.times n = some c) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.shift op w.bits d n).run (Op1 short p m (Back.shift op o c)) := by
  have rd := sim_read (m := m) (p := p) hW hd
  obtain ⟨v, hv, hk⟩ := times_ok (W := W) (m := m) (p := p) hn w
  have hb : 1 < w.bits := by cases w <;> decide
  let fin (a : BitVec w.bits) (k : Nat) : Cpu.M Unit := do
    Cpu.setFlags (op.run a k (flagsAt m) W.flags).2
    d.write (op.run a k (flagsAt m) W.flags).1
  have own : (Cpu.Instr.shift op w.bits d n).run W (abs m p.upper.toBitVec) =
      (do let a ← d.read w.bits; let v ← n.read 8; fin a (Cpu.maskCount w.bits v.toNat) : Cpu.M Unit) W (abs m p.upper.toBitVec) := rfl
  have zero : ∀ a, Follows e g W m p.upper.toBitVec (fin a 0) (@MachineData.set w labels (sizeOf short) m o a p fun s => .done ⟨s, p.upper⟩) :=
    fun a => finish_same hW hd a
  have rot : ∀ (v : BitVec w.bits) (cf of : Bool), Follows e g W m p.upper.toBitVec (do Cpu.setFlags { flagsAt m with cf, of }; d.write v)
      (@MachineData.set w labels (sizeOf short) { m with status := { m.status with cf, of } } o v p fun s => .done ⟨s, p.upper⟩) :=
    fun v cf of => finish hW hd { m.status with cf, of } v
  cases op <;> opens own <;> refine rd.ends fun a => .step hv ?_ <;> rw [hk] <;> generalize c.interpMasked m p w = k <;>
    (cases k with | zero => exact zero a | succ k => ?_) <;>
    dsimp only [fin, Cpu.Shift.run] <;> simp only [Nat.succ_ne_zero, ite_false, beq_iff_eq, Nat.add_sub_cancel]
  case rol => rw [many_rol a _ hb]; exact .opt (rot ..)
  case shl => rw [many_shl]; exact .undefined false (.opt (.opt (finish_flags hW hd ..)))
  case shr =>
    rw [many_shr]
    refine .undefined false (.opt (u := W.flags.cf) (.opt (u := W.flags.of) ?_))
    dsimp only
    have : (if k + 1 = 1 then (a >>> (k + 1)).msb != a.msb else W.flags.of) = if k + 1 = 1 then a.msb else W.flags.of := by
      split
      · rw [show k + 1 = 1 by assumption, BitVec.msb_eq_getLsbD_last (a >>> 1)]; simp [BitVec.getLsbD_of_ge a (1 + (w.bits - 1)) (by omega)]
      · rfl
    rw [this]; exact finish_flags hW hd ..
  case sar =>
    rw [many_sar]
    refine .undefined false (.opt (u := W.flags.of) ?_)
    dsimp only
    rw [BitVec.msb_sshiftRight, bne_self_eq_false]
    exact finish_flags hW hd ..

/-- Carry and overflow are defined, the rest is not. -/
theorem big_flags (big : Bool) : Follows e g W m p.upper.toBitVec (Cpu.setFlags { W.flags with cf := big, of := big })
    (.undefined fun sf => .undefined fun zf => .undefined fun af => .undefined fun pf =>
      .done ⟨{ m with status := { cf := big, pf, af, zf, sf, of := big } }, p.upper⟩) :=
  .undefined W.flags.sf (.undefined W.flags.zf (.undefined false (.undefined false (.done rfl))))

theorem mul_ok (hW : Fits e g W) (signed : Bool) {w : Width} {s o} (hs : Back.place short w s = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.mul signed w.bits s).run (Op1 short p m (if signed then .imul1 o else .mul o)) := by
  have rs := sim_read (m := m) (p := p) hW hs
  have pos : 0 < w.bits := by cases w <;> decide
  let fin (a b : BitVec w.bits) : Cpu.M Unit := do
    if w.bits = 8 then Cpu.setReg 0 ((Cpu.multiply signed a b).1.setWidth 16) else do
      Cpu.setReg 0 ((Cpu.multiply signed a b).1.setWidth w.bits)
      Cpu.setReg 2 (((Cpu.multiply signed a b).1 >>> w.bits).setWidth w.bits)
    Cpu.setFlags { W.flags with cf := (Cpu.multiply signed a b).2, of := (Cpu.multiply signed a b).2 }
  have own : (Cpu.Instr.mul signed w.bits s).run W (abs m p.upper.toBitVec) =
      (do let a ← Cpu.getReg w.bits 0; let b ← s.read w.bits; fin a b : Cpu.M Unit) W (abs m p.upper.toBitVec) := rfl
  cases signed <;> opens own <;> refine .step (getReg_eq w 0) (rs.ends fun b => ?_) <;>
    generalize ha : m.regs.get (low w 0) = a <;> dsimp only [fin]
  · have ha : m.regs.get (Reg.low .rax w) = a := ha
    rw [ha, ← mul_big]
    cases w <;> simp only [Width.bits] at *
    case W8 =>
      have e16 : (Cpu.multiply false a b).1.setWidth 16 = BitVec.ofInt 16 (a.unsigned * b.unsigned) := by
        rw [show a.unsigned * b.unsigned = ((a.toNat * b.toNat : Nat) : Int) from rfl, ofInt_nat, ← mul_nat]; simp
      rw [e16]
      exact .step (setReg_eq .W16 0 _) (big_flags _)
    all_goals
      rw [mul_low, mul_high]
      exact .step (setReg_eq _ 0 _) (.step (setReg_eq _ 2 _) (big_flags _))
  · have ha : m.regs.get (Reg.low .rax w) = a := ha
    rw [ha, imul_low, show ((a.toInt * b.toInt) != (a * b).toInt) = ((a * b).signed != a.signed * b.signed) from bne_comm, ← imul_big a b pos,
      imul_ofInt a b pos]
    cases w <;> simp only [Width.bits] at *
    case W8 => exact .step (setReg_eq .W16 0 _) (big_flags _)
    all_goals
      exact .step (setReg_eq _ 0 _) (.step (setReg_eq _ 2 _) (big_flags _))

theorem imul_ok (hW : Fits e g W) {w : Width} {d : Cpu.Reg} {s s' o o' o''} (hs : Back.place short w s = some o) (hs' : Back.src short w s' = some o')
    (hd : o'' = some (.reg (low w d)) ∨ o'' = none ∧ o = .reg (low w d)) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.imul w.bits d s s').run (Op1 short p m (.imul o'' o o')) := by
  have pos : 0 < w.bits := by cases w <;> decide
  ours (do
    let a ← s.read w.bits
    let b ← s'.read w.bits
    Cpu.setReg d ((Cpu.multiply true a b).1.setWidth w.bits)
    Cpu.setFlags { W.flags with cf := (Cpu.multiply true a b).2, of := (Cpu.multiply true a b).2 })
  refine (sim_read hW hs).ends fun a => (sim_src hW hs').ends fun b => ?_
  rw [mul_low, imul_big a b pos]
  rcases hd with rfl | ⟨rfl, rfl⟩ <;> exact .step (setReg_eq w d _) (big_flags _)

theorem Reads.later {α β} {x : Cpu.M α} {f f' : α → Cpu.M β} {E} {pc : Cpu.Word} (h : Reads e g W m pc x E)
    (hf : ∀ v, f v W (abs m pc) = f' v W (abs m pc)) : (x >>= f) W (abs m pc) = (x >>= f') W (abs m pc) := by
  rw [bind_eq, bind_eq]
  rcases h.keeps with h | ⟨v, h⟩ <;> rw [h]
  · rfl
  · exact hf v

theorem push_ok (hW : Fits e g W) {s o} (hs : Back.src short .W64 s = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.push s).run (Op1 short p m (.push o)) := by
  have rs := sim_src (w := .W64) (m := m) (p := p) hW hs
  have own := rs.later (f := Cpu.pushWord) (f' := fun v => do
    Cpu.store (m.regs.get64 .rsp - 8) v
    Cpu.setReg 4 (m.regs.get64 .rsp - 8)) fun _ => rfl
  opens own
  exact rs.ends fun v => (sim_store (w := .W64) hW (m.regs.get64 .rsp - 8) v).ends fun _ m' =>
    .done (setReg_eq .W64 4 (m.regs.get64 .rsp - 8))

theorem pop_eq {α} (f : Cpu.Word → Cpu.M α) (pc : Cpu.Word) : (Cpu.popWord >>= f) W (abs m pc) = (do
    let v ← Cpu.load 64 (m.regs.get64 .rsp)
    Cpu.setReg 4 (m.regs.get64 .rsp + 8)
    f v : Cpu.M α) W (abs m pc) := by
  have : Cpu.popWord W (abs m pc) = (do
    let v ← Cpu.load 64 (m.regs.get64 .rsp)
    Cpu.setReg 4 (m.regs.get64 .rsp + 8)
    pure v : Cpu.M _) W (abs m pc) := rfl
  rw [bind_eq, this, bind_eq, bind_eq]
  cases Cpu.load 64 (m.regs.get64 .rsp) W (abs m pc) <;> rfl

theorem pop_ok (hW : Fits e g W) {d} : Follows e g W m p.upper.toBitVec (Cpu.Instr.pop d).run (Op1 (w := .W64) short p m (.pop (.reg (low .W64 d)))) := by
  opens pop_eq (Cpu.setReg d) _
  exact (sim_load hW .W64 _).ends fun v => .step (setReg_eq .W64 4 _) (set_ends .W64 d _)

theorem target_ok (hW : Fits e g W) {t o} (ht : Back.target t = some o) :
    Reads e g W m p.upper.toBitVec (Cpu.target t) (@RelRegOrMem.interp labels (sizeOf false) o m p) := by
  unfold Back.target at ht
  split at ht
  · cases ht; exact .of_eq rfl
  · cases ht; exact sim_get .W64 _
  · cases ht
  · next a =>
    obtain ⟨o', ho, rfl⟩ := Option.map_eq_some_iff.1 ht
    refine (sim_load hW .W64 (a.at (abs m p.upper.toBitVec))).congr rfl ?_
    rw [← addr_eq ho]; rfl

theorem jmp_ok (hW : Fits e g W) {t o} (ht : Back.target t = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.jmp t).run (Op1 (w := .W64) false p m (.jmp o)) := by
  ours (do Cpu.jumpTo (← Cpu.target t))
  exact (target_ok hW ht).ends fun v => .jump (a := .ofBitVec v)

theorem jcc_ok {n c d l} (hc : Back.cc n = some c) (hl : labels.label l = p.upper + .ofBitVec d) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.jcc n d).run (Op1 (w := .W64) false p m (.jcc c l)) := by
  have own : (Cpu.Instr.jcc n d).run W (abs m p.upper.toBitVec) =
      (if Cpu.holds n (flagsAt m) then Cpu.jumpTo (p.upper.toBitVec + d) else pure () : Cpu.M Unit) W (abs m p.upper.toBitVec) := by
    show (if Cpu.holds n (flagsAt m) = true then (do let s ← get; Cpu.jumpTo (s.pc + d)) else pure () : Cpu.M Unit) W (abs m p.upper.toBitVec) = _
    split <;> rfl
  opens own
  rw [holds_eq hc]
  split
  · rw [hl]; exact .jump (a := p.upper + .ofBitVec d)
  · exact .done rfl

theorem ret_ok (hW : Fits e g W) : Follows e g W m p.upper.toBitVec Cpu.Instr.ret.run (Op1 (w := .W64) false p m .ret) := by
  opens pop_eq Cpu.jumpTo _
  exact (sim_load hW .W64 _).ends fun v => .step (setReg_eq .W64 4 _) (.jump (a := .ofBitVec v))

def bad (W : Cpu.World) (write : Bool) (a : Cpu.Word) (n : Nat) (mem : Cpu.Word → Option UInt8) : Bool :=
  (List.range n).any fun i => W.deny write (a + .ofNat 64 i) || (mem (a + .ofNat 64 i)).isNone && W.fault

theorem access_if (write : Bool) (a : Cpu.Word) (n : Nat) (s : Cpu.State) :
    Cpu.access write a n W s = if bad W write a n s.mem then none else some ((), s) := by
  simp only [Cpu.access, Bind.bind, ReaderT.bind, StateT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, Pure.pure, StateT.pure, Option.bind]
  split
  · next h => rw [ite_eq_left (show bad W write a n s.mem = true from h)]; rfl
  · next h => rw [ite_eq_right (show ¬ bad W write a n s.mem = true from h)]; rfl

def stored (mem : Cpu.Word → Option UInt8) {n : Nat} (a : Cpu.Word) (v : BitVec n) : Cpu.Word → Option UInt8 := fun b =>
  if (b - a).toNat < n / 8 then (mem b).map fun _ => ⟨(v >>> (8 * (b - a).toNat)).setWidth 8⟩ else mem b

theorem store_if {n : Nat} (a : Cpu.Word) (v : BitVec n) (s : Cpu.State) :
    Cpu.store a v W s = if bad W true a (n / 8) s.mem then none else some ((), { s with mem := stored s.mem a v }) := by
  rw [Cpu.store, bind_eq, access_if]
  split <;> rfl

theorem store_set {n k : Nat} {α} (a : Cpu.Word) (v : BitVec n) (r : Cpu.Reg) (x : BitVec k) (f : Cpu.M α) (s : Cpu.State) :
    (do Cpu.store a v; Cpu.setReg r x; f : Cpu.M α) W s = (do Cpu.setReg r x; Cpu.store a v; f : Cpu.M α) W s := by
  have h : ∀ s, Cpu.setReg r x W s = some ((), { s with reg := fun q => if q = r then (if 32 ≤ k then x.setWidth 64 else s.reg r >>> k <<< k ||| x.setWidth 64) else s.reg q }) :=
    fun _ => rfl
  rw [bind_eq, bind_eq, store_if, h, Option.bind_some, bind_eq, store_if]
  dsimp only
  split
  · rfl
  · rw [Option.bind_some, Option.bind_some, bind_eq, h]; rfl

theorem call_ok (hW : Fits e g W) {t o} (ht : Back.target t = some o) :
    Follows e g W m p.upper.toBitVec (Cpu.Instr.call t).run (Op1 (w := .W64) false p m (.call o)) := by
  let top := m.regs.get64 .rsp - 8
  have own := (target_ok (m := m) (p := p) hW ht).later (f := fun a => do Cpu.pushWord (← get).pc; Cpu.jumpTo a)
    (f' := fun a => do Cpu.setReg 4 top; Cpu.store top p.upper.toBitVec; Cpu.jumpTo a)
    fun a => by
      refine .trans ?_ (store_set top p.upper.toBitVec 4 top (Cpu.jumpTo a) _)
      show ((do Cpu.store top p.upper.toBitVec; Cpu.setReg 4 top : Cpu.M Unit) >>= fun _ => Cpu.jumpTo a) W _ = _
      simp only [bind_eq, Option.bind_assoc]
  opens own
  exact (target_ok hW ht).ends fun a => .step (setReg_eq .W64 4 top) ((sim_store (w := .W64) hW top _).ends fun _ _ => .jump (a := .ofBitVec a))

theorem nop_ok : Follows e g W m p.upper.toBitVec Cpu.Instr.nop.run (Op1 (w := .W64) false p m (.nop 1)) := by
  ours (pure ()); exact .done rfl

end Soulgem.X86
