import Soulgem.Machine.CpuLocal
import Soulgem.Machine.Extra

set_option autoImplicit true

/-! The decoder of `Soulgem/Machine/CpuDecode.lean` in Kraken's syntax; unfaithful translations are refused. -/

namespace Soulgem.X86

abbrev Code := List UInt8

structure Dec where
  instr : Op
  len : Nat
  rel : Int64 := 0

inductive Fetched
  | syscall
  | op (d : Dec)

def wide? : Nat → Option Width
  | 32 => some .W32 | 64 => some .W64 | _ => none

def width? : Nat → Option Width
  | 8 => some .W8 | 16 => some .W16 | 32 => some .W32 | 64 => some .W64 | _ => none

def reg64 (n : Nat) : Reg64 :=
  match n with
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11 | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

def low (w : Width) (r : Cpu.Reg) : Reg w := .low (reg64 r) w

def ins (w : Width) (op : Operation w) : Op := .kraken (.regular .W64 w op)

namespace Back

def int (v : Cpu.Word) : ConstExpr := .int64 (.ofBitVec v)

def mem (short : Bool) (a : Cpu.Addr) : Option AddrExpr :=
  let base := match a.base with | .none => none | .reg r => some (.reg (reg64 r)) | .next => some .rip
  if a.short = short then
    match a.index with
    | none => some ⟨base, none, int a.disp⟩
    | some (r, 1) => some ⟨base, some ⟨reg64 r, .W8⟩, int a.disp⟩
    | some (r, 2) => some ⟨base, some ⟨reg64 r, .W16⟩, int a.disp⟩
    | some (r, 4) => some ⟨base, some ⟨reg64 r, .W32⟩, int a.disp⟩
    | some (r, 8) => some ⟨base, some ⟨reg64 r, .W64⟩, int a.disp⟩
    | _ => none
  else none

def high (r : Cpu.Reg) : Option (Reg .W8) :=
  match r with | 0 => some .ah | 1 => some .ch | 2 => some .dh | 3 => some .bh | _ => none

def place (short : Bool) (w : Width) (l : Cpu.Loc) : Option (RegOrMem w) :=
  match l with
  | .reg r => some (.reg (low w r))
  | .high r => match w with | .W8 => (high r).map .reg | _ => none
  | .mem a => (mem short a).map .mem

def src (short : Bool) (w : Width) : Cpu.Src → Option (Operand w)
  | .loc l => (place short w l).map .regOrMem
  | .imm v => some (.imm (int v))

def times : Cpu.Src → Option ShiftCountExpr
  | .imm v => some (.imm8 (int v))
  | .loc (.reg 1) => some .cl
  | _ => none

def cc (n : Nat) : Option CondCode :=
  match n with
  | 0 => some .o | 1 => some .no | 2 => some .c | 3 => some .nc | 4 => some .z | 5 => some .nz | 6 => some .be | 7 => some .a
  | 8 => some .s | 9 => some .ns | 12 => some .l | 13 => some .ge | 14 => some .le | 15 => some .g
  | _ => none

def target : Cpu.Src → Option RelRegOrMem
  | .imm v => some (.rel (int v))
  | .loc (.reg r) => some (.reg (low .W64 r))
  | .loc (.high _) => none
  | .loc (.mem a) => (mem false a).map .mem

def alu {w : Width} (op : Cpu.Alu) (d : RegOrMem w) (s : Operand w) : Operation w :=
  match op with
  | .add => .add d s | .or => .or d s | .adc => .adc d s | .sbb => .sbb d s | .and => .and d s
  | .sub => .sub d s | .xor => .xor d s | .cmp => .cmp d s | .test => .test d s

def unary {w : Width} (op : Cpu.Unary) (d : RegOrMem w) : Operation w :=
  match op with | .not => .not d | .neg => .neg d | .inc => .inc d | .dec => .dec d

def shift {w : Width} (op : Cpu.Shift) (d : RegOrMem w) (n : ShiftCountExpr) : Operation w :=
  match op with
  | .rol => .rol d n
  | .shl => .shl d n | .shr => .shr d n | .sar => .sar d n

def usesShort : Cpu.Loc → Bool | .mem a => a.short | _ => false

def short : Cpu.Instr → Bool
  | .mov _ d s | .alu _ _ d s => usesShort d || match s with | .loc l => usesShort l | .imm _ => false
  | .extend _ _ _ _ s | .mul _ _ s | .unary _ _ s | .shift _ _ s _ | .set _ s => usesShort s
  | .imul _ _ a b => usesShort a || match b with | .loc l => usesShort l | .imm _ => false
  | .lea _ _ a => a.short
  | _ => false

def operation (sh : Bool) (w : Width) : Cpu.Instr → Option (Operation w)
  | .mov _ d s => do return .mov (← place sh w d) (← src sh w s)
  | .extend signed _ f d s => do
    let f ← width? f
    let s ← place sh f s
    return if signed then .movsx (.reg (low w d)) s else .movzx (.reg (low w d)) s
  | .alu op _ d s => do return alu op (← place sh w d) (← src sh w s)
  | .unary op _ d => do return unary op (← place sh w d)
  | .shift op _ d n => do return shift op (← place sh w d) (← times n)
  | .mul signed _ s => do
    let s ← place sh w s
    return if signed then .imul1 s else .mul s
  | .imul _ d (.reg r) (.loc s) => do if r = d then return .imul none (.reg (low w d)) (.regOrMem (← place sh w s)) else none
  | .imul _ d a b => do return .imul (some (.reg (low w d))) (← place sh w a) (← src sh w b)
  | .lea _ d a => do return .lea (low w d) (← mem sh a)
  | .cmov code _ d s => do return .cmovcc (← cc code) (low w d) (.reg (low w s))
  | .set code d => do return .setcc (← cc code) (← place sh w d)
  | .push s => do return .push (← src sh w s)
  | .pop d => some (.pop (.reg (low w d)))
  | .jcc code _ => do return .jcc (← cc code) ""
  | .jmp t => do return .jmp (← target t)
  | .call t => do return .call (← target t)
  | .ret => some .ret
  | .nop => some (.nop 1)
  | _ => none

def extra : Cpu.Instr → Option Extra
  | .bt w a n => do
    let w ← width? w
    return .bt (.reg (low w a)) (← src false w n)
  | .shiftx op w d s n => do
    let w ← wide? w
    let s ← place false w s
    match op with
    | .shl => return .shiftx .shl (low w d) s (low w n)
    | .shr => return .shiftx .shr (low w d) s (low w n)
    | _ => none
  | .tzcnt w d s => do
    let w ← width? w
    return .tzcnt (low w d) (← place false w s)
  | .popcnt w d s => do
    let w ← width? w
    return .popcnt (low w d) (← place false w s)
  | .ud2 => some .ud2
  | _ => none

/-- Operand size; the instructions without one work on 64 bits, `set` on 8. -/
def size : Cpu.Instr → Nat
  | .mov w .. | .extend _ w .. | .alu _ w .. | .unary _ w .. | .shift _ w .. | .mul _ w ..
  | .imul w .. | .lea w .. | .cmov _ w .. => w
  | .set .. => 8
  | _ => 64

def distance (i : Cpu.Instr) : Int64 := match i with | .jcc _ d => .ofBitVec d | _ => 0

end Back

open Back in
def back (i : Cpu.Instr) (n : Nat) : Option Dec := do
  if let some e := extra i then return ⟨.extra .W64 e, n, 0⟩
  let w ← width? (size i)
  let o ← operation (short i) w i
  return ⟨.kraken (.regular (if short i then .W32 else .W64) w o), n, distance i⟩

def decode (c : Code) : Option Fetched :=
  match Cpu.decode c with
  | none => none
  | some .syscall => some .syscall
  | some (.op i n) => (back i n).map .op

theorem decode_append {c t : Code} {f : Fetched} (h : decode c = some f) : decode (c ++ t) = some f := by
  unfold decode at h ⊢
  cases hc : Cpu.decode c with
  | none => rw [hc] at h; cases h
  | some x => rw [Cpu.decode_append hc]; rw [hc] at h; exact h

end Soulgem.X86
