import Soulgem.Machine.Cpu

/-! x86-64 machine code to instructions. What is not listed here is refused.
References are to the Intel SDM, volume 2; opcode maps in appendix A. -/

set_option autoImplicit false

namespace Soulgem.Cpu

abbrev Code := List UInt8

abbrev Read := StateT Code Option

def byte : Read UInt8 := fun c => match c with | [] => none | b :: c => some (b, c)

def imm (n : Nat) : Read Word := fun c =>
  if n ≤ c.length then some ((BitVec.ofNat (8 * n) (le (c.take n))).signExtend 64, c.drop n) else none

inductive Kind | none | p66 | f3
deriving DecidableEq

/-- `short`: prefix 67. `w r x b`: the bits of REX or VEX (2.2.1.2, 2.3.5). -/
structure Prefix where
  short : Bool
  kind : Kind
  rex : Bool
  (w r x b : Bool)

def reg (high : Bool) (low : Nat) : Reg := .ofNat 16 (low % 8 + 8 * high.toNat)

/-- Without REX, byte registers 4 to 7 are bits 8 to 15 of the first four (table 3-1). -/
def Prefix.loc (p : Prefix) (w : Nat) (r : Reg) : Loc :=
  if w = 8 ∧ ¬ p.rex ∧ 4 ≤ r.val ∧ r.val < 8 then .high (r - 4) else .reg r

structure ModRM where
  field : Reg
  rm : Reg ⊕ Addr

def ModRM.digit (m : ModRM) : Nat := m.field.val % 8

def Prefix.modrm (p : Prefix) : Read ModRM := do
  let m := (← byte).toNat
  let (mod, field, rm) := (m / 64, reg p.r (m / 8), m % 8)
  let distance : Read Word := if mod = 0 then pure 0 else imm (if mod = 1 then 1 else 4)
  if mod = 3 then if p.short then failure else return ⟨field, .inl (reg p.b rm)⟩
  else if rm = 4 then
    let s := (← byte).toNat
    let i := reg p.x (s / 8)
    let index := if i = 4 then none else some (i, 2 ^ (s / 64))
    if mod = 0 ∧ s % 8 = 5 then return ⟨field, .inr ⟨.none, index, ← imm 4, p.short⟩⟩
    else return ⟨field, .inr ⟨.reg (reg p.b s), index, ← distance, p.short⟩⟩
  else if mod = 0 ∧ rm = 5 then return ⟨field, .inr ⟨.next, none, ← imm 4, p.short⟩⟩
  else return ⟨field, .inr ⟨.reg (reg p.b rm), none, ← distance, p.short⟩⟩

def Prefix.operand (p : Prefix) (w : Nat) (m : ModRM) : Loc :=
  match m.rm with
  | .inl r => p.loc w r
  | .inr a => .mem a

def Prefix.size (p : Prefix) : Nat := if p.w then 64 else if p.kind = .p66 then 16 else 32

/-- The stack and branch instructions are read without prefixes 66 and 67: Intel and AMD differ on 66 there. -/
def Prefix.bare (p : Prefix) : Bool := p.kind = .none && !p.short

def aluOf (n : Nat) : Alu :=
  match n % 8 with
  | 0 => .add | 1 => .or | 2 => .adc | 3 => .sbb | 4 => .and | 5 => .sub | 6 => .xor | _ => .cmp

def shiftOf (n : Nat) : Read Shift :=
  match n with
  | 0 => pure .rol | 4 => pure .shl | 5 => pure .shr | 7 => pure .sar | _ => failure

def condition (o : Nat) : Read Nat := if o % 16 / 2 = 5 then failure else pure (o % 16)

def plain (b : Bool) (o : Nat) : Read Instr := do
  if 0x50 ≤ o ∧ o < 0x58 then return .push (.loc (.reg (reg b o)))
  else if 0x58 ≤ o ∧ o < 0x60 then return .pop (reg b o)
  else if 0x70 ≤ o ∧ o < 0x80 then return .jcc (← condition o) (← imm 1)
  else match o with
  | 0x68 => return .push (.imm (← imm 4))
  | 0x6A => return .push (.imm (← imm 1))
  | 0xC3 => return .ret
  | 0xE8 => return .call (.imm (← imm 4))
  | 0xE9 => return .jmp (.imm (← imm 4))
  | 0xEB => return .jmp (.imm (← imm 1))
  | _ => failure

/-- One-byte opcodes for which a prefix 66 or 67 would have no meaning. Such use is reserved (2.1.1). -/
def Prefix.reserved (p : Prefix) (o : Nat) : Bool :=
  let byte := if 0xB0 ≤ o ∧ o < 0xC0 then o < 0xB8 else o % 2 = 0 ∧ o ≠ 0x90
  let alone := o < 0x40 ∧ 4 ≤ o % 8 ∨ o = 0x90 ∨ 0xA8 ≤ o ∧ o < 0xC0
  p.kind = .p66 && byte || p.short && alone

def Prefix.oneByte (p : Prefix) (o : Nat) : Read Instr := do
  let w := if o % 2 = 0 then 8 else p.size
  let short := min (w / 8) 4
  if p.reserved o then failure
  else if o < 0x40 then
    if o % 8 < 4 then
      let m ← p.modrm
      let (a, b) := (p.operand w m, p.loc w m.field)
      return if o % 8 < 2 then .alu (aluOf (o / 8)) w a (.loc b) else .alu (aluOf (o / 8)) w b (.loc a)
    else if o % 8 < 6 then return .alu (aluOf (o / 8)) w (.reg 0) (.imm (← imm short))
    else failure
  else if o = 0x63 ∧ p.w then
    let m ← p.modrm
    return .extend true 64 32 m.field (p.operand 32 m)
  else if o = 0x69 ∨ o = 0x6B then
    let m ← p.modrm
    return .imul w m.field (p.operand w m) (.imm (← imm (if o = 0x6B then 1 else short)))
  else if o = 0x80 ∨ o = 0x81 ∨ o = 0x83 then
    let m ← p.modrm
    return .alu (aluOf m.digit) w (p.operand w m) (.imm (← imm (if o = 0x83 then 1 else short)))
  else if o = 0x84 ∨ o = 0x85 then
    let m ← p.modrm
    return .alu .test w (p.operand w m) (.loc (p.loc w m.field))
  else if 0x88 ≤ o ∧ o < 0x8C then
    let m ← p.modrm
    let (a, b) := (p.operand w m, p.loc w m.field)
    return if o < 0x8A then .mov w a (.loc b) else .mov w b (.loc a)
  else if o = 0x8D then
    let m ← p.modrm
    match m.rm with
    | .inl _ => failure
    | .inr a => return .lea w m.field a
  else if o = 0x90 ∧ ¬ p.b then return .nop
  else if o = 0xA8 ∨ o = 0xA9 then return .alu .test w (.reg 0) (.imm (← imm short))
  else if 0xB0 ≤ o ∧ o < 0xC0 then
    let w := if o < 0xB8 then 8 else p.size
    return .mov w (p.loc w (reg p.b o)) (.imm (← imm (w / 8)))
  else if o = 0xC0 ∨ o = 0xC1 ∨ 0xD0 ≤ o ∧ o < 0xD4 then
    let m ← p.modrm
    let op ← shiftOf m.digit
    if w = 8 ∧ p.w then failure -- 5 or 6 bits of the count
    else if 0xD2 ≤ o then
      match m.rm with
      | .inl r => if op = .rol then failure else return .shift op w (p.loc w r) (.loc (.reg 1)) -- overflow for a count of 0
      | .inr _ => failure -- whether a count of 0 writes
    else
      let n ← if o < 0xD0 then imm 1 else pure 1
      if 0 < n.toNat ∧ n.toNat < w then return .shift op w (p.operand w m) (.imm n) else failure
  else if o = 0xC6 ∨ o = 0xC7 then
    let m ← p.modrm
    if m.digit = 0 then return .mov w (p.operand w m) (.imm (← imm short)) else failure
  else if o = 0xF6 ∨ o = 0xF7 then
    let m ← p.modrm
    let a := p.operand w m
    match m.digit with
    | 0 => return .alu .test w a (.imm (← imm short))
    | 2 => return .unary .not w a
    | 3 => return .unary .neg w a
    | 4 => return .mul false w a
    | 5 => return .mul true w a
    | _ => failure
  else if o = 0xFE ∨ o = 0xFF then
    let m ← p.modrm
    match m.digit with
    | 0 => return .unary .inc w (p.operand w m)
    | 1 => return .unary .dec w (p.operand w m)
    | n =>
      if o = 0xFF ∧ p.bare then
        let t := .loc (p.operand 64 m)
        match n with
        | 2 => return .call t
        | 4 => return .jmp t
        | 6 => return .push t
        | _ => failure
      else failure
  else if p.bare then plain p.b o
  else failure

def Prefix.twoByte (p : Prefix) (o : Nat) : Read Instr := do
  let w := p.size
  if p.kind = .f3 then
    if o = 0xB8 ∨ o = 0xBC then
      let m ← p.modrm
      return if o = 0xB8 then .popcnt w m.field (p.operand w m) else .tzcnt w m.field (p.operand w m)
    else failure
  else if 0x40 ≤ o ∧ o < 0x50 then
    let m ← p.modrm
    match m.rm with
    | .inl r => return .cmov (← condition o) w m.field r
    | .inr _ => failure -- whether a false condition reads
  else if 0x80 ≤ o ∧ o < 0x90 then
    if p.bare then return .jcc (← condition o) (← imm 4) else failure
  else if 0x90 ≤ o ∧ o < 0xA0 then
    let m ← p.modrm
    if p.kind = .p66 ∨ m.digit ≠ 0 then failure else return .set (← condition o) (p.operand 8 m)
  else match o with
  | 0x0B => if p.bare then return .ud2 else failure
  | 0x1F =>
    let m ← p.modrm
    if m.digit = 0 ∧ ¬ p.rex ∧ ¬ p.short then return .nop else failure
  | 0xA3 =>
    let m ← p.modrm
    match m.rm with
    | .inl a => return .bt w a (.loc (.reg m.field))
    | .inr _ => failure
  | 0xBA =>
    let m ← p.modrm
    match m.digit, m.rm with
    | 4, .inl r => return .bt w r (.imm (← imm 1))
    | _, _ => failure -- how many bytes it reads
  | 0xAF =>
    let m ← p.modrm
    return .imul w m.field (.reg m.field) (.loc (p.operand w m))
  | 0xB6 | 0xB7 | 0xBE | 0xBF =>
    let m ← p.modrm
    let n := if o % 2 = 0 then 8 else 16
    if n < w then return .extend (0xB8 < o) w n m.field (p.operand n m) else failure
  | _ => failure

/-- The three-byte VEX form of BMI2 with vector length 0 (2.3.5). -/
def vex (short : Bool) : Read Instr := do
  let (b1, b2, o) := ((← byte).toNat, (← byte).toNat, (← byte).toNat)
  let zero (n : Nat) : Bool := n % 2 = 0
  let p : Prefix := ⟨short, .none, true, !zero (b2 / 128), zero (b1 / 128), zero (b1 / 64), zero (b1 / 32)⟩
  let w := p.size
  let v : Reg := .ofNat 16 (15 - b2 / 8 % 16)
  let m ← p.modrm
  let (d, s) := (m.field, p.operand w m)
  if b1 % 32 = 2 ∧ b2 / 4 % 2 = 0 then
    match b2 % 4, o with
    | 1, 0xF7 => return .shiftx .shl w d s v
    | 3, 0xF7 => return .shiftx .shr w d s v
    | _, _ => failure
  else failure

def opcode (p : Prefix) (b : UInt8) : Read Instr := do
  if b = 0x0F then p.twoByte (← byte).toNat else if p.kind = .f3 then failure else p.oneByte b.toNat

def rex (short : Bool) (kind : Kind) (b : UInt8) : Read Instr := do
  let bit (n : Nat) : Bool := b.toNat / n % 2 = 1
  if b.toNat / 16 = 4 then opcode ⟨short, kind, true, bit 8, bit 4, bit 2, bit 1⟩ (← byte)
  else opcode ⟨short, kind, false, false, false, false, false⟩ b

def instr (short : Bool) (b : UInt8) : Read Instr := do
  if b = 0x66 then
    let b ← byte
    if b = 0x2E then -- only `nop`
      if (← byte) = 0x0F ∧ (← byte) = 0x1F then Prefix.twoByte ⟨short, .p66, false, false, false, false, false⟩ 0x1F else failure
    else rex short .p66 b
  else if b = 0xF3 then rex short .f3 (← byte)
  else if b = 0xC4 then vex short
  else rex short .none b

inductive Fetched | syscall | op (i : Instr) (len : Nat)
deriving DecidableEq

def decode (c : Code) : Option Fetched :=
  let start : Read Instr := do
    let b ← byte
    if b = 0x67 then instr true (← byte) else instr false b
  match c with
  | 0x0F :: 0x05 :: _ => some .syscall
  | _ => (start (c.take 15)).map fun (i, rest) => .op i ((c.take 15).length - rest.length)

end Soulgem.Cpu
