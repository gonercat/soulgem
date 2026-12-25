import Soulgem.Compiler.Isa

/-! One rule per instruction: `X.Sf (n + 1) i s` follows from `X.Sf n` at the next one. -/

namespace Soulgem.C

open X86 X86.Ops

variable {X : Ctx} {n i : Nat} {s : MachineData}

def Bin.f (f : Bin) (a b : BitVec 64) : BitVec 64 :=
  match f with
  | .add => a + b | .sub => a - b | .and => a &&& b | .xor => a ^^^ b | .or => a ||| b | .mul => a * b

set_option hygiene false in
macro "mi" h:ident : tactic => `(tactic| (
  refine go $h fun len rel hh => ?_
  simp only [I.dec, ins, Dec.run, Op.interp, Instr.interp, wp, r64]
  try unfold Operation.interp
  try dsimp only))

theorem s_mov {w d o v} (hw : Big w) (h : At X i (.mov w d o)) (hv : o.val w s v)
    (k : ∀ st, X.Sf n (i + 1) (put s d (.ofNat 64 v) st)) (hb : v < 2 ^ w.bits) : X.Sf (n + 1) i s := by
  mi h
  refine wp_op (.inr hw) X.dead hv ?_
  rw [hh.next]
  have : (s.regs.set (.low d w) (BitVec.ofNat w.bits v)) = s.regs.set64 d (.ofNat 64 v) := by
    rcases hw with rfl | rfl
    · show s.regs.set64 d ((BitVec.ofNat 32 v).setWidth 64) = _
      congr 1; apply BitVec.eq_of_toNat_eq; simp [Width.bits] at hb ⊢; omega
    · rfl
  simp only [MachineData.set, MachineData.setReg, this]
  exact k _

theorem s_big {d v} (h : At X i (.big d v)) (k : ∀ st, X.Sf n (i + 1) (put s d (.ofNat 64 v) st)) : X.Sf (n + 1) i s := by
  mi h
  rw [hh.next]
  have : (Int64.ofNat v).toBitVec.truncate 64 = BitVec.ofNat 64 v := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [Operand.interp, ConstExpr.interp, MachineData.set, MachineData.setReg]
  show X.Sf n (i + 1) (put s d ((Int64.ofNat v).toBitVec.truncate 64) s.status)
  rw [this]; exact k _

theorem s_bin {f d o v} (h : At X i (.bin f d o)) (hv : o.val .W64 s v)
    (k : ∀ st, X.Sf n (i + 1) (put s d (f.f (s.regs.get64 d) (.ofNat 64 v)) st)) : X.Sf (n + 1) i s := by
  have rg : ∀ (e : Reg64), s.regs.get (.low e .W64) = s.regs.get64 e := fun e => Reg64s.get_low_W64 ..
  cases f <;> mi h <;> simp only [Bin.op]
  case mul =>
    cases o with | i a | r a | m a | sl a =>
      simp only [Opd.op, RegOrMem.interp]
      first
      | refine wp_op (o := .i a) (.inr (.inr rfl)) X.dead hv ?_
      | refine wp_op (o := .r a) (.inr (.inr rfl)) X.dead hv ?_
      | refine wp_op (o := .m a) (.inr (.inr rfl)) X.dead hv ?_
      | refine wp_op (o := .sl a) (.inr (.inr rfl)) X.dead hv ?_
      simp only [RegOrMem.interp, MachineData.set, MachineData.setReg, wp, hh.next, rg]
      exact fun _ _ _ _ => k _
  all_goals first
    | refine wp_op (.inr (.inr rfl)) X.dead hv ?_
    | (simp only [RegOrMem.interp]; refine wp_op (.inr (.inr rfl)) X.dead hv ?_)
  all_goals simp only [RegOrMem.interp, MachineData.set, MachineData.setReg, wp, hh.next, rg]
  · rw [BitVec.add_comm]; exact k _
  · exact k _
  · exact fun _ => k _
  · exact fun _ => k _
  · exact fun _ => k _

theorem s_shi {l d t} (h : At X i (.shi l d t)) (ht : 0 < t ∧ t < 64)
    (k : ∀ st, X.Sf n (i + 1) (put s d (if l then s.regs.get64 d <<< t else s.regs.get64 d >>> t) st)) : X.Sf (n + 1) i s := by
  have rg : ∀ (e : Reg64), s.regs.get (.low e .W64) = s.regs.get64 e := fun e => Reg64s.get_low_W64 ..
  have hc : ((Int64.ofNat t).toBitVec.take 8).toNat &&& 63 = t := by
    have : ∀ t < 64, ((Int64.ofNat t).toBitVec.take 8).toNat &&& 63 = t := by decide
    exact this t ht.2
  cases l <;> mi h <;>
  simp only [RegOrMem.interp, ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp, hc] <;>
  rw [ite_eq_right (by simp; omega)] <;> simp only [hh.next, rg, MachineData.set, MachineData.setReg, wp] <;>
  intro _ <;> split <;> split <;> first | exact k _ | exact fun _ => k _ | exact fun _ _ => k _

theorem s_shx {l d a t} (h : At X i (.shx l d a t))
    (k : ∀ st, X.Sf n (i + 1) (put s d (if l then s.regs.get64 a <<< (V s t % 64) else s.regs.get64 a >>> (V s t % 64)) st)) :
    X.Sf (n + 1) i s := by
  have rg : ∀ (e : Reg64), s.regs.get (.low e .W64) = s.regs.get64 e := fun e => Reg64s.get_low_W64 ..
  cases l <;> mi h <;> simp only [Extra.interp, RegOrMem.interp, rg, hh.next, MachineData.setReg] <;> exact k s.status

theorem s_lea {d a} (h : At X i (.lea d a)) (k : ∀ st, X.Sf n (i + 1) (put s d (a.at s) st)) : X.Sf (n + 1) i s := by
  mi h
  rw [hh.next, ad_eq]; exact k s.status

theorem s_lea4 {d a} (h : At X i (.lea4 d a)) (k : ∀ st, X.Sf n (i + 1) (put s d (.ofNat 64 ((a.at s).toNat % 2 ^ 32)) st)) :
    X.Sf (n + 1) i s := by
  mi h
  rw [hh.next]
  have e {l : Labels} : AddrExpr.interp (address_size := .mk .W64) ⟨some (.reg a.b), a.x.map fun p => ⟨p.1, p.2⟩, .int64 (.ofNat a.d)⟩ s.regs
      (X.pc i...X.pc (i + 1)) = a.at s := by rw [← ad_eq]; exact (BitVec.setWidth_eq _).symm
  have : s.setReg (.low d .W32) ((a.at s).zeroExtend 32) = { s with regs := s.regs.set64 d (.ofNat 64 ((a.at s).toNat % 2 ^ 32)) } := by
    show { s with regs := s.regs.set64 d (((a.at s).setWidth 32).setWidth 64) } = _
    congr 2; apply BitVec.eq_of_toNat_eq; simp
  show wp _ _ _ (Effects.done { data := s.setReg (.low d .W32) (BitVec.zeroExtend 32 _), pc := _ })
  rw [e, this]; exact k s.status

theorem s_tz {d a} (h : At X i (.tz d a)) (h0 : s.regs.get64 a ≠ 0)
    (k : ∀ st, X.Sf n (i + 1) (put s d (.ofNat 64 (lowZeros (s.regs.get64 a))) st)) : X.Sf (n + 1) i s := by
  have rg : ∀ (e : Reg64), s.regs.get (.low e .W64) = s.regs.get64 e := fun e => Reg64s.get_low_W64 ..
  mi h
  simp only [Extra.interp, RegOrMem.interp, rg, undefinedFlags]
  intro f
  dsimp only
  rw [ite_eq_right h0, hh.next]; exact k f

theorem s_cnt {d a} (h : At X i (.cnt d a))
    (k : ∀ st, X.Sf n (i + 1) (put s d (.ofNat 64 (ones (s.regs.get64 a))) st)) : X.Sf (n + 1) i s := by
  have rg : ∀ (e : Reg64), s.regs.get (.low e .W64) = s.regs.get64 e := fun e => Reg64s.get_low_W64 ..
  mi h
  simp only [Extra.interp, RegOrMem.interp, rg, undefinedFlags]
  intro f
  rw [hh.next]; exact k f

theorem s_zx {d a v} (h : At X i (.zx d a)) (hv : Has s.dmem (a.at s) 1 v) (hb : v < 256)
    (k : ∀ st, X.Sf n (i + 1) (put s d (.ofNat 64 v) st)) : X.Sf (n + 1) i s := by
  mi h
  refine wp_rm (w := .W8) (o := .m a) (.inl rfl) X.dead hv nofun ?_
  rw [hh.next]
  have : s.regs.set (.low d .W32) ((BitVec.ofNat 8 v).zeroExtend 32) = s.regs.set64 d (.ofNat 64 v) := by
    show s.regs.set64 d (((BitVec.ofNat 8 v).zeroExtend 32).setWidth 64) = _
    congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  simp only [r64, MachineData.set, MachineData.setReg]
  erw [this]
  exact k _

def Opd.adr (s : MachineData) : Opd → Option Addr
  | .m a => some (a.at s)
  | .sl d => some (s.regs.get64 .rsp + .ofNat 64 d)
  | _ => none

theorem wp_put {e : Elf} {g : List Range} {Q : Outcome → Prop} {s : MachineData} {a : Addr} {w : Width} {v : w.type}
    {ret : MachineData → Effects} (hf : Q .fault) (hk : ¬ (Mem.loadInt s.dmem a w.bytes).isSome → Faults e g true a w.bytes)
    (k : ¬ Faults e g true a w.bytes → wp e g Q (ret { s with dmem := s.dmem.storeInt a w.bytes v.toInt })) :
    wp e g Q (s.store a v ret) := by
  by_cases h : (Mem.loadInt s.dmem a w.bytes).isSome
  · by_cases hn : Faults e g true a w.bytes
    · unfold MachineData.store
      exact ⟨fun _ => hf, fun h => absurd hn h⟩
    · exact wp_store h (fun _ => hf) (k hn)
  · unfold MachineData.store
    exact ⟨fun _ => hf, fun hn => absurd (hk h) hn⟩

theorem s_st {w m o v a} (hw : Fit w) (h : At X i (.st w m o)) (hm : m.adr s = some a) (hv : o.val w s v)
    (hk : ¬ (Mem.loadInt s.dmem a w.bytes).isSome → Faults X.e X.gs true a w.bytes)
    (k : X.Sf n (i + 1) { s with dmem := s.dmem.storeInt a w.bytes (BitVec.ofNat w.bits v).toInt }) : X.Sf (n + 1) i s := by
  mi h
  refine wp_op hw X.dead hv ?_
  rw [hh.next]
  cases m with
  | m m =>
    cases hm
    simp only [MachineData.set, Opd.rm, Ad.m]
    refine wp_put (Q := X.Fin n) X.dead ?_ fun _ => ?_ <;> rw [ad_eq] <;> assumption
  | sl d =>
    cases hm
    simp only [MachineData.set, Opd.rm]
    refine wp_put (Q := X.Fin n) X.dead ?_ fun _ => ?_ <;> rw [sl_eq] <;> assumption
  | _ => cases hm

theorem s_push {a} (h : At X i (.push a))
    (hk : ¬ (Mem.loadInt s.dmem (s.regs.get64 .rsp - 8) 8).isSome → Faults X.e X.gs true (s.regs.get64 .rsp - 8) 8)
    (k : ∀ st, X.Sf n (i + 1) (put { s with dmem := s.dmem.storeInt (s.regs.get64 .rsp - 8) 8 (s.regs.get64 a).toInt } .rsp
      (s.regs.get64 .rsp - 8) st)) : X.Sf (n + 1) i s := by
  mi h
  refine wp_op (w := .W64) (o := .r a) (v := V s a) (.inr (.inr rfl)) X.dead (Nat.mod_eq_of_lt (s.regs.get64 a).isLt) ?_
  rw [hh.next, show BitVec.ofNat Width.W64.bits (V s a) = s.regs.get64 a from BitVec.ofNat_toNat ..]
  exact wp_put (w := .W64) X.dead hk fun _ => k s.status

theorem s_pop {a v} (h : At X i (.pop a)) (hv : Has s.dmem (s.regs.get64 .rsp) 8 v)
    (k : ∀ st, X.Sf n (i + 1) (put (put s .rsp (s.regs.get64 .rsp + 8) st) a (.ofNat 64 v) st)) : X.Sf (n + 1) i s := by
  mi h
  refine wp_load (w := .W64) hv (fun _ => X.dead) ?_
  rw [hh.next, BitVec.ofInt_natCast]; exact k s.status

theorem s_cmp {w a b u v} (hw : Big w) (h : At X i (.cmp w a b)) (ha : a.val w s u) (hi : ∀ n, a ≠ .i n) (hb : b.val w s v)
    (hu : u < 2 ^ w.bits) (hv : v < 2 ^ w.bits)
    (k : ∀ st : StatusFlags, st.zf = decide (u = v) → st.cf = decide (u < v) → X.Sf n (i + 1) { s with status := st }) :
    X.Sf (n + 1) i s := by
  mi h
  refine wp_rm (.inr hw) X.dead ha hi (wp_op (.inr hw) X.dead hb ?_)
  rw [hh.next]
  have e1 : (BitVec.ofNat w.bits u).toNat = u := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
  have e2 : (BitVec.ofNat w.bits v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  refine k _ ((cmp_flags _ _).z.trans (decide_eq_decide.mpr ?_)) ((cmp_flags _ _).c.trans (decide_eq_decide.mpr ?_))
  · rw [← BitVec.toNat_inj, e1, e2]
  · rw [BitVec.lt_def, e1, e2]

theorem s_test {a b v} (h : At X i (.test a b)) (hb : b.val .W64 s v)
    (k : ∀ st : StatusFlags, st.zf = decide (s.regs.get64 a &&& .ofNat 64 v = 0) → X.Sf n (i + 1) { s with status := st }) :
    X.Sf (n + 1) i s := by
  mi h
  refine wp_rm (o := .r a) (v := V s a) (.inr (.inr rfl)) X.dead (Nat.mod_eq_of_lt (s.regs.get64 a).isLt) nofun (wp_op (.inr (.inr rfl)) X.dead hb ?_)
  rw [hh.next, show BitVec.ofNat Width.W64.bits (V s a) = s.regs.get64 a from BitVec.ofNat_toNat ..]
  exact fun _ => k _ rfl

theorem s_jcc {c t} (h : At X i (.jcc c t)) (hy : c.code.interp s.status = true → X.Sf n t s)
    (hn : c.code.interp s.status = false → X.Sf n (i + 1) s) : X.Sf (n + 1) i s := by
  refine go h fun len rel hh => ?_
  simp only [I.dec, ins, Dec.run, Op.interp, Instr.interp, wp]
  simp only [↓wp_jcc, wp]
  rw [show ((I.jcc c t).dec len rel).len = len from rfl, show ((I.jcc c t).dec len rel).rel = rel from rfl, hh.next,
    hh.jump _ rfl]
  exact ⟨hy, hn⟩

theorem s_jmp {t} (h : At X i (.jmp t)) (k : X.Sf n t s) : X.Sf (n + 1) i s := by
  mi h
  simp only [RelRegOrMem.interp, ConstExpr.interp, wp]
  rw [hh.next, hh.jump _ rfl]; exact k

theorem s_call {t} (h : At X i (.call t))
    (hk : ¬ (Mem.loadInt s.dmem (s.regs.get64 .rsp - 8) 8).isSome → Faults X.e X.gs true (s.regs.get64 .rsp - 8) 8)
    (k : ¬ Faults X.e X.gs true (s.regs.get64 .rsp - 8) 8 → ∀ st,
      X.Sf n t (put { s with dmem := s.dmem.storeInt (s.regs.get64 .rsp - 8) 8 (X.pc (i + 1)).toBitVec.toInt } .rsp
      (s.regs.get64 .rsp - 8) st)) : X.Sf (n + 1) i s := by
  mi h
  simp only [RelRegOrMem.interp, ConstExpr.interp]
  refine wp_put (w := .W64) X.dead hk fun hn => ?_
  rw [hh.next, hh.jump _ rfl]; exact k hn s.status

theorem s_ret {a : Int64} (h : At X i .ret) (hw : Has s.dmem (s.regs.get64 .rsp) 8 a.toBitVec.toNat)
    (k : ¬ Faults X.e X.gs false (s.regs.get64 .rsp) 8 → X.Fin n (.next ⟨put s .rsp (s.regs.get64 .rsp + 8) s.status, a⟩)) :
    X.Sf (n + 1) i s := by
  mi h
  unfold MachineData.load
  refine ⟨fun _ => X.dead, fun hn => ?_⟩
  have hw : Mem.loadInt s.dmem (s.regs.get64 .rsp) Width.W64.bytes = _ := hw
  simp only [hw]
  rw [BitVec.ofInt_natCast, show BitVec.ofNat Width.W64.bits a.toBitVec.toNat = a.toBitVec from BitVec.ofNat_toNat ..]
  exact k hn

theorem ret_inv {a : Int64} (h : At X i .ret) (hs : ¬ X.R.hand ⟨s, X.pc i, X.gs, X.rs, X.out⟩) (hw : Has s.dmem (s.regs.get64 .rsp) 8 a.toBitVec.toNat)
    (hn : ¬ Faults X.e X.gs false (s.regs.get64 .rsp) 8) (k : X.Sf (n + 1) i s) :
    X.Fin n (.next ⟨put s .rsp (s.regs.get64 .rsp + 8) s.status, a⟩) := by
  obtain ⟨len, rel, hh⟩ := h
  have k := k.resolve_left hs
  have k : wp X.e X.gs (X.Fin n) ((I.ret.dec len rel).run s (X.pc i)) := wp_iff.mpr fun o ho => by
    cases o with
    | next t => exact k.2.2 _ (.next hh.code ho)
    | fault => exact X.dead
    | wild => exact k.2.2 _ (.wild hh.code ho)
  simp only [I.dec, ins, Dec.run, Op.interp, Instr.interp, wp] at k
  unfold Operation.interp at k
  dsimp only at k
  unfold MachineData.load at k
  have k := k.2 hn
  have hw : Mem.loadInt s.dmem (s.regs.get64 .rsp) Width.W64.bytes = _ := hw
  simp only [hw] at k
  rw [BitVec.ofInt_natCast, show BitVec.ofNat Width.W64.bits a.toBitVec.toNat = a.toBitVec from BitVec.ofNat_toNat ..] at k
  exact k

end Soulgem.C
