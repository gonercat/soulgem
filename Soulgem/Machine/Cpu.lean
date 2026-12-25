/-! What x86-64 instructions do to registers, flags and memory. Sizes `w` are in bits. Registers are numbered 0 rax, 1 rcx, 2 rdx, 3 rbx, 4 rsp.
Sources: Intel SDM (volume 2, 325383-093; volume 1, 3.4 and appendix B) and AMD APM volume 3 (24594, 3.36).
The processor is taken to do what both manuals promise, without errata, and to report POPCNT, BMI1 and BMI2. -/

set_option autoImplicit false

namespace Soulgem.Cpu

abbrev Word := BitVec 64
abbrev Reg := Fin 16

/-- The parity and the adjust flag are left out: `Soulgem/Machine/CpuDecode.lean` refuses what reads them. -/
structure Flags where
  (cf zf sf of : Bool)
deriving DecidableEq

/-- `mem`: the bytes that are known. `pc`: the address behind the instruction, until a jump changes it. -/
structure State where
  reg : Reg → Word
  flags : Flags
  mem : Word → Option UInt8
  pc : Word

/-- `deny`: where no read (`false`) or no write (`true`) succeeds. The others are results that a manual leaves undefined (`flags`, `word`)
and the effect of an access to unknown memory (`fault`, `byte`). A program has to be right for all their values. -/
structure World where
  deny : Bool → Word → Bool
  flags : Flags
  word : Word
  fault : Bool
  byte : Word → UInt8

/-- `failure` is a fault: the instruction changes nothing and the process dies. -/
abbrev M := ReaderT World (StateT State Option)

inductive Base | none | reg (r : Reg) | next
deriving DecidableEq

structure Addr where
  base : Base
  index : Option (Reg × Nat)
  disp : Word
  short : Bool
deriving DecidableEq

/-- `high r`: bits 8 to 15 of `r`. -/
inductive Loc | reg (r : Reg) | high (r : Reg) | mem (a : Addr)
deriving DecidableEq

inductive Src | loc (l : Loc) | imm (v : Word)
deriving DecidableEq

def Addr.at (a : Addr) (s : State) : Word :=
  let base := match a.base with | .none => 0 | .reg r => s.reg r | .next => s.pc
  let index := match a.index with | none => 0 | some (r, scale) => s.reg r * .ofNat 64 scale
  let sum := base + index + a.disp
  if a.short then (sum.setWidth 32).setWidth 64 else sum

def access (write : Bool) (a : Word) (bytes : Nat) : M Unit := do
  let W ← read
  let s ← get
  if (List.range bytes).any fun i =>
    let b := a + .ofNat 64 i
    W.deny write b || (s.mem b).isNone && W.fault
  then failure

def le : List UInt8 → Nat
  | [] => 0
  | b :: c => b.toNat + 256 * le c

def load (w : Nat) (a : Word) : M (BitVec w) := do
  access false a (w / 8)
  let W ← read
  let s ← get
  return .ofNat w (le ((List.range (w / 8)).map fun i =>
    let b := a + .ofNat 64 i
    (s.mem b).getD (W.byte b)))

def store {w : Nat} (a : Word) (v : BitVec w) : M Unit := do
  access true a (w / 8)
  modify fun s => { s with mem := fun b =>
    let i := (b - a).toNat
    if i < w / 8 then (s.mem b).map fun _ => ⟨(v >>> (8 * i)).setWidth 8⟩ else s.mem b }

def putReg (r : Reg) (v : Word) : M Unit :=
  modify fun s => { s with reg := fun q => if q = r then v else s.reg q }

def setReg {w : Nat} (r : Reg) (v : BitVec w) : M Unit := do
  let old := (← get).reg r
  putReg r (if 32 ≤ w then v.setWidth 64 else old >>> w <<< w ||| v.setWidth 64)

def setFlags (f : Flags) : M Unit := modify fun s => { s with flags := f }

def jumpTo (a : Word) : M Unit := modify fun s => { s with pc := a }

def getReg (w : Nat) (r : Reg) : M (BitVec w) := return ((← get).reg r).setWidth w

def Loc.read (w : Nat) : Loc → M (BitVec w)
  | .reg r => getReg w r
  | .high r => return ((← get).reg r >>> 8).setWidth w
  | .mem a => do load w (a.at (← get))

def Loc.write {w : Nat} (v : BitVec w) : Loc → M Unit
  | .reg r => setReg r v
  | .high r => do putReg r ((← get).reg r &&& ~~~(0xff00 : Word) ||| v.setWidth 64 <<< 8)
  | .mem a => do store (a.at (← get)) v

def Src.read (w : Nat) : Src → M (BitVec w)
  | .loc l => l.read w
  | .imm v => return v.setWidth w

variable {w : Nat}

def flagsOf (v : BitVec w) (cf of : Bool) : Flags := { cf, zf := v == 0, sf := v.msb, of }

def add (a b : BitVec w) (c : Nat) : BitVec w × Flags :=
  let v := a + b + .ofNat w c
  (v, flagsOf v (2 ^ w ≤ a.toNat + b.toNat + c) (v.toInt != a.toInt + b.toInt + c))

def sub (a b : BitVec w) (c : Nat) : BitVec w × Flags :=
  let v := a - b - .ofNat w c
  (v, flagsOf v (a.toNat < b.toNat + c) (v.toInt != a.toInt - b.toInt - c))

def holds (code : Nat) (f : Flags) : Bool :=
  let yes := match code / 2 with
    | 0 => f.of | 1 => f.cf | 2 => f.zf | 3 => f.cf || f.zf
    | 4 => f.sf | 6 => f.sf != f.of | _ => f.zf || f.sf != f.of
  if code % 2 = 0 then yes else !yes

inductive Alu | add | or | adc | sbb | and | sub | xor | cmp | test
deriving DecidableEq

def Alu.run (op : Alu) (a b : BitVec w) (old : Flags) : BitVec w × Flags :=
  let logic (v : BitVec w) := (v, flagsOf v false false)
  match op with
  | .add => Cpu.add a b 0 | .adc => Cpu.add a b old.cf.toNat
  | .sub | .cmp => Cpu.sub a b 0 | .sbb => Cpu.sub a b old.cf.toNat
  | .and | .test => logic (a &&& b) | .or => logic (a ||| b) | .xor => logic (a ^^^ b)

inductive Unary | not | neg | inc | dec
deriving DecidableEq

def Unary.run (op : Unary) (a : BitVec w) (old : Flags) : BitVec w × Flags :=
  match op with
  | .not => (~~~a, old)
  | .neg => Cpu.sub 0 a 0
  | .inc => let (v, f) := Cpu.add a 1 0; (v, { f with cf := old.cf })
  | .dec => let (v, f) := Cpu.sub a 1 0; (v, { f with cf := old.cf })

inductive Shift | rol | shl | shr | sar
deriving DecidableEq

def Shift.once (op : Shift) : BitVec w × Bool → BitVec w × Bool := fun (a, _) =>
  let bit (b : Bool) := BitVec.ofNat w b.toNat
  match op with
  | .shl => (a <<< 1, a.msb)
  | .rol => (a <<< 1 ||| bit a.msb, a.msb)
  | .shr => (a >>> 1, a.getLsbD 0)
  | .sar => (a.sshiftRight 1, a.getLsbD 0)

def Shift.many (op : Shift) (n : Nat) (a : BitVec w × Bool) : BitVec w × Bool := n.iterate op.once a

def maskCount (w n : Nat) : Nat := n % if w = 64 then 64 else 32

/-- Beyond a count of 1 the overflow flag is undefined, as is the carry of `shl` and `shr` once all bits have left. -/
def Shift.run (op : Shift) (a : BitVec w) (n : Nat) (old undef : Flags) : BitVec w × Flags :=
  if n = 0 then (a, old) else
  let (v, c) := op.many n (a, old.cf)
  let of := if n = 1 then v.msb != a.msb else undef.of
  match op with
  | .rol => (v, { old with cf := c, of })
  | .sar => (v, flagsOf v c of)
  | .shl | .shr => (v, flagsOf v (if n < w then c else undef.cf) of)

def multiply (signed : Bool) (a b : BitVec w) : BitVec (2 * w) × Bool :=
  let wide (x : BitVec w) := if signed then x.signExtend (2 * w) else x.setWidth (2 * w)
  let p := wide a * wide b
  (p, p != wide (p.setWidth w))

def count (p : Nat → Bool) (n : Nat) : Nat := ((List.range n).filter p).length

/-- `w`: operand size. The first operand is the destination. In `jmp` and `call` an immediate is a distance. -/
inductive Instr
  | mov (w : Nat) (d : Loc) (s : Src)
  | extend (signed : Bool) (w «from» : Nat) (d : Reg) (s : Loc)
  | alu (op : Alu) (w : Nat) (d : Loc) (s : Src)
  | unary (op : Unary) (w : Nat) (d : Loc)
  | shift (op : Shift) (w : Nat) (d : Loc) (n : Src)
  | shiftx (op : Shift) (w : Nat) (d : Reg) (s : Loc) (n : Reg)
  | mul (signed : Bool) (w : Nat) (s : Loc)
  | imul (w : Nat) (d : Reg) (a : Loc) (b : Src)
  | lea (w : Nat) (d : Reg) (a : Addr)
  | cmov (code w : Nat) (d s : Reg)
  | set (code : Nat) (d : Loc)
  | bt (w : Nat) (a : Reg) (n : Src)
  | tzcnt (w : Nat) (d : Reg) (s : Loc)
  | popcnt (w : Nat) (d : Reg) (s : Loc)
  | push (s : Src)
  | pop (d : Reg)
  | jcc (code : Nat) (distance : Word)
  | jmp (target : Src)
  | call (target : Src)
  | ret
  | nop
  | ud2
deriving DecidableEq

def pushWord (v : Word) : M Unit := do
  let top := (← get).reg 4 - 8
  store top v
  setReg 4 top

def popWord : M Word := do
  let top := (← get).reg 4
  let v ← load 64 top
  setReg 4 (top + 8)
  return v

def target : Src → M Word
  | .imm distance => return (← get).pc + distance
  | .loc l => l.read 64

def Instr.run (i : Instr) : M Unit := do
  let old := (← get).flags
  let undef := (← read).flags
  match i with
  | .mov w d s => d.write (← s.read w)
  | .extend signed w «from» d s =>
    let v ← s.read «from»
    setReg d (if signed then v.signExtend w else v.setWidth w)
  | .alu op w d s =>
    let b ← s.read w
    let a ← d.read w
    let (v, f) := op.run a b old
    setFlags f
    unless op = .cmp || op = .test do d.write v
  | .unary op w d =>
    let (v, f) := op.run (← d.read w) old
    setFlags f
    d.write v
  | .shift op w d n =>
    let (v, f) := op.run (← d.read w) (maskCount w (← n.read 8).toNat) old undef
    setFlags f
    d.write v
  | .shiftx op w d s n => setReg d (op.many (maskCount w (← getReg w n).toNat) (← s.read w, false)).1
  | .mul signed w s =>
    let (p, big) := multiply signed (← getReg w 0) (← s.read w)
    if w = 8 then setReg 0 (p.setWidth 16) else do
      setReg 0 (p.setWidth w)
      setReg 2 ((p >>> w).setWidth w)
    setFlags { undef with cf := big, of := big }
  | .imul w d a b =>
    let (p, big) := multiply true (← a.read w) (← b.read w)
    setReg d (p.setWidth w)
    setFlags { undef with cf := big, of := big }
  | .lea w d a => setReg d ((a.at (← get)).setWidth w)
  | .cmov code w d s => setReg d (← getReg w (if holds code old then s else d))
  | .set code d => d.write (BitVec.ofNat 8 (holds code old).toNat)
  | .bt w a n => setFlags { undef with cf := (← getReg w a).getLsbD ((← n.read w).toNat % w) }
  | .tzcnt w d s => -- processors without BMI1 run `bsf`, which sets other flags and for 0 leaves `d` undefined
    let v ← s.read w
    if v = 0 then setReg d (← read).word else setReg d (BitVec.ofNat w (count (fun i => v &&& .ofNat w (2 ^ (i + 1) - 1) == 0) w))
    setFlags undef
  | .popcnt w d s =>
    let v ← s.read w
    setReg d (BitVec.ofNat w (count v.getLsbD w))
    setFlags { cf := false, zf := v == 0, sf := false, of := false }
  | .push s => pushWord (← s.read 64)
  | .pop d => setReg d (← popWord)
  | .jcc code distance => if holds code old then jumpTo ((← get).pc + distance)
  | .jmp t => jumpTo (← target t)
  | .call t =>
    let a ← target t
    pushWord (← get).pc
    jumpTo a
  | .ret => jumpTo (← popWord)
  | .nop => return
  | .ud2 => failure

end Soulgem.Cpu
