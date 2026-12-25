/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* kraken, Kraken/AArch64/Semantics.lean
  Copyright (c) 2026 AeneasVerif. MIT.
-/
import Kraken.X64.Semantics

set_option autoImplicit true

/-! Instructions Kraken lacks (Intel SDM 2, AMD APM 3 and 4); undefined there is `undefined`. -/

namespace Soulgem.X86

abbrev Xmm := AvxReg .W128
abbrev XmmOrMem := AvxRegOrMem .W128

inductive ShiftX | shl | shr | sar deriving DecidableEq, Lean.ToExpr

inductive Lanes | cmpeq8 | cmpgt8 | and | or | xor | add8 | sub8 | unpackLow64
deriving DecidableEq, Lean.ToExpr

inductive Extra
  | bt {w : Width} (a : RegOrMem w) (b : Operand w)
  | andn {w : Width} (d a : Reg w) (b : RegOrMem w)
  | bzhi {w : Width} (d : Reg w) (a : RegOrMem w) (n : Reg w)
  | shiftx (k : ShiftX) {w : Width} (d : Reg w) (a : RegOrMem w) (n : Reg w)
  | tzcnt {w : Width} (d : Reg w) (a : RegOrMem w)
  | popcnt {w : Width} (d : Reg w) (a : RegOrMem w)
  | div {w : Width} (a : RegOrMem w)
  | ud2
  | loadX (aligned : Bool) (d : Xmm) (a : XmmOrMem)
  | storeX (aligned : Bool) (d : AddrExpr) (a : Xmm)
  | toX {w : Width} (d : Xmm) (a : RegOrMem w)
  | fromX {w : Width} (d : RegOrMem w) (a : Xmm)
  | lowX (d a : Xmm)
  | lanes (k : Lanes) (d : Xmm) (a : XmmOrMem)
  | shufd (d : Xmm) (a : XmmOrMem) (order : BitVec 8)
  | movmsk8 (d : Reg .W32) (a : Xmm)
deriving Lean.ToExpr

def kill : Effects := .gp_unaligned 0 0

def undefinedFlags (k : StatusFlags → Effects) : Effects := .undefined k

def undefinedValue (w : Width) (k : w.type → Effects) : Effects := .undefined k

def loadX (aligned : Bool) (s : MachineData) (a : BitVec 64) (ret : BitVec 128 → MachineData → Effects) : Effects :=
  if aligned && a.toNat % 16 != 0 then .gp_unaligned a 16 else
  s.load a .W64 fun lo s => s.load (a + 8) .W64 fun hi s => ret (hi ++ lo) s

def storeX (aligned : Bool) (s : MachineData) (a : BitVec 64) (v : BitVec 128) (ret : MachineData → Effects) : Effects :=
  if aligned && a.toNat % 16 != 0 then .gp_unaligned a 16 else
  s.store (w := .W64) a (v.extractLsb' 0 64) fun s => s.store (w := .W64) (a + 8) (v.extractLsb' 64 64) ret

def perLane (c : Nat) (f : BitVec c → BitVec c → BitVec c) (a b : BitVec 128) : BitVec 128 :=
  (List.range (128 / c)).foldl (fun r i =>
    r ||| (f (a.extractLsb' (i * c) c) (b.extractLsb' (i * c) c)).setWidth 128 <<< (i * c)) 0

def Lanes.apply (k : Lanes) (a b : BitVec 128) : BitVec 128 :=
  match k with
  | .cmpeq8 => perLane 8 (fun x y => if x = y then 0xff else 0) a b
  | .cmpgt8 => perLane 8 (fun x y => if y.slt x then 0xff else 0) a b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .add8 => perLane 8 (· + ·) a b
  | .sub8 => perLane 8 (· - ·) a b
  | .unpackLow64 => b.extractLsb' 0 64 ++ a.extractLsb' 0 64

def shufd (a : BitVec 128) (order : BitVec 8) : BitVec 128 :=
  let lane (i : Nat) : BitVec 32 := a.extractLsb' ((order.extractLsb' (2 * i) 2).toNat * 32) 32
  lane 3 ++ lane 2 ++ lane 1 ++ lane 0

def movmsk8 (a : BitVec 128) : BitVec 32 :=
  (List.range 16).foldl (fun r i => if a.getLsbD (8 * i + 7) then r ||| 1#32 <<< i else r) 0

def lowZeros {n : Nat} (a : BitVec n) : Nat := ((List.range n).find? a.getLsbD).getD n

def ones {n : Nat} (a : BitVec n) : Nat := ((List.range n).filter a.getLsbD).length

section
variable [Labels] [AddressSize]

def Xmm.operand (o : XmmOrMem) (aligned : Bool) (s : MachineData) (p : Std.Rco Int64)
    (ret : BitVec 128 → MachineData → Effects) : Effects :=
  match o with
  | .avx r => ret (s.zmms.get r) s
  | .mem a => Soulgem.X86.loadX aligned s ((a.interp s.regs p).zeroExtend _) ret

def Extra.interp (i : Extra) (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects) : Effects :=
  match i with
  | @bt w a b =>
    a.interp s p fun a s => b.interp s p fun b s =>
    undefinedFlags fun f => next { s with status := { f with cf := a.getLsbD (b.toNat % w.bits) } }
  | andn d a b =>
    b.interp s p fun b s =>
    let v := ~~~s.regs.get a &&& b
    undefinedFlags fun f => next { s.setReg d v with status := { f with cf := false, of := false, sf := v.msb, zf := v == 0 } }
  | @bzhi w d a n =>
    a.interp s p fun a s =>
    let n := (s.regs.get n).toNat % 256
    let v := if n < w.bits then (a.setWidth n).setWidth _ else a
    undefinedFlags fun f => next { s.setReg d v with
      status := { f with cf := decide (w.bits ≤ n), of := false, sf := v.msb, zf := v == 0 } }
  | @shiftx k w d a n =>
    a.interp s p fun a s =>
    let n := (s.regs.get n).toNat % w.bits
    next (s.setReg d (match k with | .shl => a <<< n | .shr => a >>> n | .sar => a.sshiftRight n))
  | tzcnt d a =>
    -- Without BMI1 this is `bsf`: other flags; for `a = 0` the whole destination is undefined.
    a.interp s p fun a s => undefinedFlags fun f =>
    if a = 0 then match d with
      | .low r _ => undefinedValue .W64 fun v => next { s.setReg (.low r .W64) v with status := f }
      | _ => .unimplemented "tzcnt into a second byte"
    else next { s.setReg d (.ofNat _ (lowZeros a)) with status := f }
  | popcnt d a =>
    a.interp s p fun a s => undefinedFlags fun f => next { s.setReg d (.ofNat _ (ones a)) with status := f }
  | @div w a =>
    if w = .W8 then .unimplemented "8-bit division" else
    a.interp s p fun a s =>
    let n := (s.regs.get (.low .rdx w)).toNat * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat
    if a.toNat = 0 ∨ 2 ^ w.bits ≤ n / a.toNat then kill else
    undefinedFlags fun f => next { (s.setReg (.low .rax w) (.ofNat _ (n / a.toNat))).setReg (.low .rdx w)
      (.ofNat _ (n % a.toNat)) with status := f }
  | ud2 => kill
  | loadX al d a => Xmm.operand a al s p fun v s => next (s.setAvxLegacyReg d v)
  | storeX al d a => Soulgem.X86.storeX al s ((d.interp s.regs p).zeroExtend _) (s.zmms.get a) next
  | toX d a => a.interp s p fun v s => next (s.setAvxLegacyReg d (v.setWidth 128))
  | fromX d a => s.set d ((s.zmms.get a).setWidth _) p next
  | lowX d a => next (s.setAvxLegacyReg d (((s.zmms.get a).setWidth 64).setWidth 128))
  | lanes k d a => Xmm.operand a true s p fun b s => next (s.setAvxLegacyReg d (k.apply (s.zmms.get d) b))
  | shufd d a order => Xmm.operand a true s p fun b s => next (s.setAvxLegacyReg d (Soulgem.X86.shufd b order))
  | movmsk8 d a => next (s.setReg d (Soulgem.X86.movmsk8 (s.zmms.get a)))

end

inductive Op
  | kraken (i : Instr)
  | extra (addressSize : Width) (e : Extra)
deriving Lean.ToExpr

def Op.interp [Labels] (i : Op) (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) : Effects :=
  match i with
  | .kraken i => i.interp s p next jmp
  | .extra a e => .require_exec_access p fun _ => @Extra.interp _ ⟨a⟩ e s p next

end Soulgem.X86
