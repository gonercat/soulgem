import Soulgem.Image.Asm

/-! The instructions that generated code may use, with one rule for each. -/

namespace Soulgem.C

open X86 X86.Ops

def Has (d : DataMem) (a : Addr) (w v : Nat) : Prop := Mem.loadInt d a w = some (v : Int)

/-- `b + x * s + d`. -/
structure Ad where
  b : Reg64
  x : Option (Reg64 × Width)
  d : Nat
deriving DecidableEq

inductive Opd
  | r (a : Reg64)
  | i (n : Nat)
  | m (a : Ad)
  | sl (d : Nat)
deriving DecidableEq

inductive Bin | add | sub | and | xor | or | mul
deriving DecidableEq

inductive CC | e | ne | b | ae | a | be
deriving DecidableEq

inductive I
  | mov (w : Width) (d : Reg64) (o : Opd)
  | big (d : Reg64) (n : Nat)
  | bin (f : Bin) (d : Reg64) (o : Opd)
  | shi (l : Bool) (d : Reg64) (k : Nat)
  | shx (l : Bool) (d a n : Reg64)
  | lea (d : Reg64) (a : Ad)
  | lea4 (d : Reg64) (a : Ad)
  | tz (d a : Reg64)
  | cnt (d a : Reg64)
  | zx (d : Reg64) (a : Ad)
  | st (w : Width) (m o : Opd)
  | push (a : Reg64)
  | pop (a : Reg64)
  | cmp (w : Width) (a b : Opd)
  | test (a : Reg64) (b : Opd)
  | jcc (c : CC) (t : Nat)
  | jmp (t : Nat)
  | call (t : Nat)
  | ret
deriving DecidableEq

def r64 (r : Reg64) (w : Width) : RegOrMem w := .reg (.low r w)
def Ad.m (a : Ad) {w : Width} : RegOrMem w := .mem ⟨some (.reg a.b), a.x.map fun p => ⟨p.1, p.2⟩, .int64 (.ofNat a.d)⟩

def Opd.rm (w : Width) : Opd → RegOrMem w
  | .r a => r64 a w
  | .i _ => r64 .rax w
  | .m a => a.m
  | .sl d => .mem ⟨some (.reg .rsp), none, .int64 (.ofNat d)⟩

def Opd.op (w : Width) : Opd → Operand w
  | .i n => .imm (.int64 (.ofNat n))
  | o => .regOrMem (o.rm w)

def Bin.op (f : Bin) (d : RegOrMem .W64) (o : Operand .W64) : Operation .W64 :=
  match f with
  | .add => .add d o
  | .sub => .sub d o
  | .and => .and d o
  | .xor => .xor d o
  | .or => .or d o
  | .mul => match o with
    | .imm _ => .imul (some d) d o
    | _ => .imul none d o

def CC.code : CC → CondCode
  | .e => .z | .ne => .nz | .b => .c | .ae => .nc | .a => .a | .be => .be

def I.dec (c : I) (len : Nat) (rel : Int64) : Dec :=
  let i {w : Width} (o : Operation w) : Dec := ⟨ins w o, len, 0⟩
  match c with
  | .mov w d o => i (.mov (r64 d w) (o.op w))
  | .big d n => i (.mov (r64 d .W64) (.imm (.int64 (.ofNat n))))
  | .bin f d o => i (f.op (r64 d .W64) (o.op .W64))
  | .shi true d k => i (.shl (r64 d .W64) (.imm8 (.int64 (.ofNat k))))
  | .shi false d k => i (.shr (r64 d .W64) (.imm8 (.int64 (.ofNat k))))
  | .shx l d a n => ⟨.extra .W64 (.shiftx (if l = true then ShiftX.shl else ShiftX.shr) (.low d .W64) (r64 a .W64) (.low n .W64)), len, 0⟩
  | .lea d a => i (.lea (.low d .W64) ⟨some (.reg a.b), a.x.map fun p => ⟨p.1, p.2⟩, .int64 (.ofNat a.d)⟩)
  | .lea4 d a => i (.lea (.low d .W32) ⟨some (.reg a.b), a.x.map fun p => ⟨p.1, p.2⟩, .int64 (.ofNat a.d)⟩)
  | .tz d a => ⟨.extra .W64 (.tzcnt (.low d .W64) (r64 a .W64)), len, 0⟩
  | .cnt d a => ⟨.extra .W64 (.popcnt (.low d .W64) (r64 a .W64)), len, 0⟩
  | .zx d a => i (.movzx (w' := .W8) (r64 d .W32) a.m)
  | .st w m o => i (.mov (m.rm w) (o.op w))
  | .push a => i (.push (.regOrMem (r64 a .W64)))
  | .pop a => i (.pop (r64 a .W64))
  | .cmp w a b => i (.cmp (a.rm w) (b.op w))
  | .test a b => i (.test (r64 a .W64) (b.op .W64))
  | .jcc c _ => ⟨ins .W64 (.jcc c.code ""), len, rel⟩
  | .jmp _ => i (w := .W64) (.jmp (.rel (.int64 rel)))
  | .call _ => i (w := .W64) (.call (.rel (.int64 rel)))
  | .ret => i (w := .W64) .ret

def I.to : I → Option Nat
  | .jcc _ t | .jmp t | .call t => some t
  | _ => none

variable {X : Ctx} {n i : Nat} {s : MachineData}

structure Is (X : Ctx) (i : Nat) (c : I) (len : Nat) (rel : Int64) : Prop where
  code : fetch X.img X.e (X.pc i) = some (.op (c.dec len rel))
  next : X.pc i + .ofNat len = X.pc (i + 1)
  jump : ∀ t, c.to = some t → X.pc (i + 1) + rel = X.pc t

def At (X : Ctx) (i : Nat) (c : I) : Prop := ∃ len rel, Is X i c len rel

theorem go {c : I} (h : At X i c)
    (k : ∀ len rel, Is X i c len rel → wp X.e X.gs (X.Fin n) ((c.dec len rel).run s (X.pc i))) : X.Sf (n + 1) i s := by
  obtain ⟨len, rel, h⟩ := h
  refine Safe.op h.code trivial X.dead (wp_mono (fun o ho => ?_) (k _ _ h))
  cases o <;> exact ho

def V (s : MachineData) (r : Reg64) : Nat := (s.regs.get64 r).toNat

def Ad.at (a : Ad) (s : MachineData) : Addr :=
  s.regs.get64 a.b + (match a.x with | some (x, w) => s.regs.get64 x * BitVec.ofNat 64 w.bytes | none => 0) + BitVec.ofNat 64 a.d

theorem ad_eq {_ : Labels} (a : Ad) (r : MachineData) (p : Std.Rco Int64) :
    ((AddrExpr.interp (address_size := .mk .W64) ⟨some (.reg a.b), a.x.map fun p => ⟨p.1, p.2⟩, .int64 (.ofNat a.d)⟩ r.regs p).zeroExtend 64)
      = a.at r := by
  have ht : ∀ x : BitVec 64, x.take Width.W64.bits = x := fun x => by simp [BitVec.take, BitVec.extractLsb']
  obtain ⟨b, x, d⟩ := a
  cases x with
  | none =>
    refine (AddrExpr.interp_base b (.ofNat d) r.regs p).trans ?_
    show r.regs.get64 b + BitVec.ofNat 64 d = r.regs.get64 b + 0#64 + BitVec.ofNat 64 d
    rw [BitVec.add_zero]
  | some x =>
    simp only [Option.map_some, AddrExpr.interp, ConstExpr.interp, BitVec.toAddressSize, ht]
    show BitVec.ofInt 64 ((r.regs.get64 _).toInt + (r.regs.get64 _).toInt * (x.2.bytes : Int) + (Int64.ofNat d).toBitVec.toInt) = _
    simp [BitVec.ofInt_add, BitVec.ofInt_mul, Ad.at]

theorem sl_eq {_ : Labels} (d : Nat) (r : Reg64s) (p : Std.Rco Int64) :
    ((AddrExpr.interp (address_size := .mk .W64) ⟨some (.reg .rsp), none, .int64 (.ofNat d)⟩ r p).zeroExtend 64)
      = r.get64 .rsp + .ofNat 64 d := AddrExpr.interp_base ..

def Opd.val (w : Width) (s : MachineData) (v : Nat) : Opd → Prop
  | .r a => V s a % 2 ^ w.bits = v
  | .i n => n < 2 ^ 31 ∧ n = v
  | .m a => Has s.dmem (a.at s) w.bytes v
  | .sl d => Has s.dmem (s.regs.get64 .rsp + .ofNat 64 d) w.bytes v

def Big (w : Width) : Prop := w = .W32 ∨ w = .W64
def Fit (w : Width) : Prop := w = .W8 ∨ Big w

section
variable {e : Elf} {g : List Range} {Q : Outcome → Prop} {p : Std.Rco Int64} {lb : Labels}

theorem take_reg {w : Width} (hw : Fit w) (x : BitVec 64) : (x.drop 0).take w.bits = BitVec.ofNat w.bits (x.toNat % 2 ^ w.bits) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rcases hw with rfl | rfl | rfl <;> simp [BitVec.take, BitVec.drop, BitVec.extractLsb', Width.bits] <;> omega

theorem wp_rm {w : Width} (hw : Fit w) {o : Opd} {v : Nat} {ret : w.type → MachineData → Effects} (hf : Q .fault)
    (h : o.val w s v) (hi : ∀ n, o ≠ .i n) (k : wp e g Q (ret (.ofNat w.bits v) s)) :
    wp e g Q (@RegOrMem.interp w _ ⟨.W64⟩ (o.rm w) s p ret) := by
  cases o with
  | r a =>
    have : s.regs.get (.low a w) = BitVec.ofNat w.bits v := by
      rw [← (show V s a % 2 ^ w.bits = v from h)]; exact take_reg hw _
    show wp e g Q (ret (s.regs.get (.low a w)) s)
    rw [this]; exact k
  | i n => exact absurd rfl (hi n)
  | m a =>
    refine wp_load (i := (v : Int)) ?_ (fun _ => hf) ?_
    · rw [ad_eq]; exact h
    · rw [BitVec.ofInt_natCast]; exact k
  | sl d =>
    refine wp_load (i := (v : Int)) ?_ (fun _ => hf) ?_
    · rw [AddrExpr.interp_base]; exact h
    · rw [BitVec.ofInt_natCast]; exact k

theorem wp_op {w : Width} (hw : Fit w) {o : Opd} {v : Nat} {ret : w.type → MachineData → Effects} (hf : Q .fault)
    (h : o.val w s v) (k : wp e g Q (ret (.ofNat w.bits v) s)) :
    wp e g Q (@Operand.interp w _ ⟨.W64⟩ (o.op w) s p ret) := by
  cases o with
  | i n =>
    obtain ⟨h1, rfl⟩ := h
    have : (Int64.ofNat n).toBitVec.truncate w.bits = BitVec.ofNat w.bits n := by
      apply BitVec.eq_of_toNat_eq
      rcases hw with rfl | rfl | rfl <;> simp [Width.bits] <;> omega
    show wp e g Q (ret ((Int64.ofNat n).toBitVec.truncate _) s)
    rw [this]; exact k
  | r => exact wp_rm (p := p) (lb := lb) hw hf h nofun k
  | m => exact wp_rm (p := p) (lb := lb) hw hf h nofun k
  | sl => exact wp_rm (p := p) (lb := lb) hw hf h nofun k
end

end Soulgem.C
