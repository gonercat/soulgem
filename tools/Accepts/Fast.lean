import Lean
import Soulgem.Machine.Cpu

/-! One process of `CpuLinux`, with its state in numbers, so that the kernel can follow it. -/

namespace Soulgem.Accepts
open Cpu (Instr Flags Loc Src Reg Word State)

@[inline] def forceC {α : Type} (n : Nat) (f : Nat → α) : α := f n
@[implemented_by forceC] def force {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) n

@[inline] def yesC {α : Type} (b : Bool) (t e : α) : α := match b with | true => t | false => e
@[implemented_by yesC] def yes {α : Type} (b : Bool) (t e : α) : α := Bool.rec e t b

def bits (n s w : Nat) : Nat := Nat.mod (Nat.shiftRight n s) (Nat.pow 2 w)
def putBits (n s w v : Nat) : Nat := Nat.xor n (Nat.shiftLeft (Nat.xor (bits n s w) v) s)

inductive Trie | nil | node (v : Nat) (l r : Trie)

partial def Trie.getC (t : Trie) (k : Nat) : Nat := match t with
  | .nil => 0
  | .node v l r => if k = 0 then v else if k % 2 = 1 then l.getC (k / 2) else r.getC (k / 2 - 1)
@[implemented_by Trie.getC] def Trie.get (t : Trie) : Nat → Nat :=
  Trie.rec (fun _ => 0) (fun v _ _ gl gr k => force k fun k => yes (Nat.beq k 0) v (yes (Nat.beq (Nat.mod k 2) 1) (gl (Nat.div k 2)) (gr (Nat.sub (Nat.div k 2) 1)))) t

def Trie.setC {α : Type} (fuel : Nat) (t : Trie) (k v : Nat) (go : Trie → α) (e : α) : α := match fuel with
  | 0 => e
  | n + 1 =>
    let (v0, l, r) := match t with | .nil => (0, .nil, .nil) | .node v l r => (v, l, r)
    if k = 0 then go (.node v l r) else if k % 2 = 1 then Trie.setC n l (k / 2) v (fun l => go (.node v0 l r)) e else Trie.setC n r (k / 2 - 1) v (fun r => go (.node v0 l r)) e
@[implemented_by Trie.setC] def Trie.set {α : Type} (fuel : Nat) : Trie → Nat → Nat → (Trie → α) → α → α :=
  Nat.rec (fun _ _ _ _ e => e) (fun _ ih t k v go e => force k fun k =>
    let parts := fun (v0 : Nat) (l r : Trie) => yes (Nat.beq k 0) (go (.node v l r))
      (yes (Nat.beq (Nat.mod k 2) 1) (ih l (Nat.div k 2) v (fun l => go (.node v0 l r)) e) (ih r (Nat.sub (Nat.div k 2) 1) v (fun r => go (.node v0 l r)) e))
    Trie.rec (parts 0 .nil .nil) (fun v l r _ _ => parts v l r) t) fuel

inductive Mem
  | none
  | region (write : Bool) (lo len : Nat) (t : Trie)
  | split (s : Nat) (l r : Mem)

def Mem.findC {α : Type} (a : Nat) (go : Bool → Nat → Nat → Trie → α) (e : α) : Mem → α
  | .none => e
  | .region w lo len t => if lo ≤ a then go w lo len t else e
  | .split s l r => if s ≤ a then r.findC a go e else l.findC a go e
@[implemented_by Mem.findC] def Mem.find {α : Type} (a : Nat) (go : Bool → Nat → Nat → Trie → α) (e : α) (m : Mem) : α :=
  Mem.rec e (fun w lo len t => yes (Nat.ble lo a) (go w lo len t) e) (fun s _ _ l r => yes (Nat.ble s a) r l) m

def Mem.changeC {α : Type} (a : Nat) (f : Bool → Nat → Nat → Trie → (Trie → α) → α) (e : α) : Mem → (Mem → α) → α
  | .none, _ => e
  | .region w lo len t, go => if lo ≤ a then f w lo len t fun t => go (.region w lo len t) else e
  | .split s l r, go => if s ≤ a then r.changeC a f e fun r => go (.split s l r) else l.changeC a f e fun l => go (.split s l r)
@[implemented_by Mem.changeC] def Mem.change {α : Type} (a : Nat) (f : Bool → Nat → Nat → Trie → (Trie → α) → α) (e : α) : Mem → (Mem → α) → α := fun m =>
  Mem.rec (fun _ => e) (fun w lo len t go => yes (Nat.ble lo a) (f w lo len t fun t => go (.region w lo len t)) e)
    (fun s l r il ir go => yes (Nat.ble s a) (ir fun r => go (.split s l r)) (il fun l => go (.split s l r))) m

def Trie.byte (t : Trie) (o : Nat) : Nat := bits (t.get (o / 256)) (8 * (o % 256)) 8
def Mem.byte (m : Mem) (a : Nat) : Option UInt8 := m.find a (fun _ lo len t => if a - lo < len then some (.ofNat (t.byte (a - lo))) else Option.none) Option.none

section
variable {β : Type}

def load (m : Mem) (w a : Nat) (k : Nat → Option β) : Option β :=
  m.find a (fun _ lo len t => force (Nat.sub a lo) fun o => yes (Nat.ble (Nat.add o (Nat.div w 8)) len)
    (force (Nat.mod o 256) fun b => yes (Nat.ble (Nat.add b (Nat.div w 8)) 256)
      (force (bits (t.get (Nat.div o 256)) (Nat.mul 8 b) w) k)
      (force (Nat.mod (Nat.add (bits (t.get (Nat.div o 256)) (Nat.mul 8 b) (Nat.sub 2048 (Nat.mul 8 b)))
        (Nat.shiftLeft (t.get (Nat.add (Nat.div o 256) 1)) (Nat.sub 2048 (Nat.mul 8 b)))) (Nat.pow 2 w)) k))
    none) none

def store (m : Mem) (w a v : Nat) (k : Mem → Option β) : Option β :=
  Mem.change a (fun wr lo len t go => yes wr (force (Nat.sub a lo) fun o => yes (Nat.ble (Nat.add o (Nat.div w 8)) len)
    (force (Nat.mod o 256) fun b => force (Nat.div o 256) fun p => yes (Nat.ble (Nat.add b (Nat.div w 8)) 256)
      (force (putBits (t.get p) (Nat.mul 8 b) w v) fun x => t.set 40 p x go none)
      (force (Nat.sub 2048 (Nat.mul 8 b)) fun n => force (putBits (t.get p) (Nat.mul 8 b) n (Nat.mod v (Nat.pow 2 n))) fun x => t.set 40 p x (fun t =>
        force (putBits (t.get (Nat.add p 1)) 0 (Nat.sub w n) (Nat.shiftRight v n)) fun y => t.set 40 (Nat.add p 1) y go none) none))
    none) none) none m k

/-- `R`: the 16 registers in one number. -/
structure St where
  R : Nat
  F : Flags
  pc : Nat
  M : Mem

def St.reg (s : St) (r : Reg) : Nat := bits s.R (Nat.mul 64 r.val) 64
def St.view (s : St) : State := ⟨fun r => .ofNat 64 (s.reg r), s.F, fun a => s.M.byte a.toNat, .ofNat 64 s.pc⟩

def putReg (s : St) (r : Reg) (v : Nat) (k : St → Option β) : Option β :=
  force (putBits s.R (Nat.mul 64 r.val) 64 v) fun R => k ⟨R, s.F, s.pc, s.M⟩
def setReg (w : Nat) (s : St) (r : Reg) (v : Nat) (k : St → Option β) : Option β :=
  yes (Nat.ble 32 w) (putReg s r v k) (force (s.view.reg r >>> w <<< w ||| BitVec.ofNat 64 v).toNat fun v => putReg s r v k)
def St.flags (s : St) (f : Flags) : St := ⟨s.R, f, s.pc, s.M⟩
/-- The carry flag evaluated: where it is kept, a chain of old flags would grow. -/
def St.carry (s : St) (k : St → Option β) : Option β :=
  yes s.F.cf (k (s.flags ⟨true, s.F.zf, s.F.sf, s.F.of⟩)) (k (s.flags ⟨false, s.F.zf, s.F.sf, s.F.of⟩))
def jump (s : St) (a : Nat) (k : St → Option β) : Option β := k ⟨s.R, s.F, a, s.M⟩

def readLoc (w : Nat) (s : St) (l : Loc) (k : Nat → Option β) : Option β :=
  match l with
  | .reg r => force (bits s.R (Nat.mul 64 r.val) w) k
  | .high r => force ((s.view.reg r >>> 8).setWidth w).toNat k
  | .mem a => force (a.at s.view).toNat fun a => load s.M w a k
def readSrc (w : Nat) (s : St) (x : Src) (k : Nat → Option β) : Option β :=
  match x with | .loc l => readLoc w s l k | .imm v => force (v.setWidth w).toNat k
def writeLoc (w : Nat) (s : St) (l : Loc) (v : Nat) (k : St → Option β) : Option β :=
  match l with
  | .reg r => setReg w s r v k
  | .high r => force (s.view.reg r &&& ~~~(0xff00 : Word) ||| (BitVec.ofNat w v).setWidth 64 <<< 8).toNat fun v => putReg s r v k
  | .mem a => force (a.at s.view).toNat fun a => store s.M w a v fun M => k ⟨s.R, s.F, s.pc, M⟩

def push (s : St) (v : Nat) (k : St → Option β) : Option β :=
  force (s.view.reg 4 - 8).toNat fun top => store s.M 64 top v fun M => putReg ⟨s.R, s.F, s.pc, M⟩ 4 top k
def pop (s : St) (k : Nat → St → Option β) : Option β :=
  load s.M 64 (s.reg 4) fun v => force (s.view.reg 4 + 8).toNat fun top => putReg s 4 top (k v)
def target (s : St) (x : Src) (k : Nat → Option β) : Option β :=
  match x with | .imm d => force (s.view.pc + d).toNat k | .loc l => readLoc 64 s l k

def none4 : Flags := ⟨false, false, false, false⟩

open Lean Meta Elab Term in
/-- The value of a definition with recursors for `match`, which the kernel evaluates faster. -/
elab "recursors% " n:ident : term => do
  let env ← getEnv
  Core.betaReduce (← deltaExpand (← getConstInfoDefn (← resolveGlobalConstNoOverload n)).value fun c => isMatcherCore env c || isCasesOnRecursor env c)

def execC (i : Instr) : St → (St → Option β) → Option β :=
  match i with
  | .mov w d x => fun s k => readSrc w s x fun v => writeLoc w s d v k
  | .extend signed w «from» d x => fun s k => readLoc «from» s x fun v =>
    force (if signed then (BitVec.ofNat «from» v).signExtend w else (BitVec.ofNat «from» v).setWidth w).toNat fun v => setReg w s d v k
  | .alu op w d x => fun s k => readSrc w s x fun b => readLoc w s d fun a =>
    let y := op.run (.ofNat w a) (.ofNat w b) s.F
    match op with | .cmp | .test => k (s.flags y.2) | _ => force y.1.toNat fun v => writeLoc w (s.flags y.2) d v k
  | .unary op w d => fun s k => readLoc w s d fun a => s.carry fun s =>
    let y := op.run (.ofNat w a) s.F
    force y.1.toNat fun v => writeLoc w (s.flags y.2) d v k
  | .shift op w d n => fun s k => readLoc w s d fun a => readSrc 8 s n fun n => s.carry fun s => force (Cpu.maskCount w n) fun n =>
    let y := op.run (.ofNat w a) n s.F none4
    force y.1.toNat fun v => writeLoc w (s.flags y.2) d v k
  | .shiftx op w d x n => fun s k => readLoc w s x fun a =>
    force (op.many (Cpu.maskCount w ((s.view.reg n).setWidth w).toNat) (.ofNat w a, false)).1.toNat fun v => setReg w s d v k
  | .mul signed w x => fun s k => readLoc w s x fun b =>
    let y := Cpu.multiply signed ((s.view.reg 0).setWidth w) (.ofNat w b)
    if w = 8 then none else force (y.1.setWidth w).toNat fun v => setReg w s 0 v fun s =>
      force ((y.1 >>> w).setWidth w).toNat fun v => setReg w s 2 v fun s => k (s.flags { none4 with cf := y.2, of := y.2 })
  | .imul w d a b => fun s k => readLoc w s a fun a => readSrc w s b fun b =>
    let y := Cpu.multiply true (.ofNat w a) (.ofNat w b)
    force (y.1.setWidth w).toNat fun v => setReg w s d v fun s => k (s.flags { none4 with cf := y.2, of := y.2 })
  | .lea w d a => fun s k => force ((a.at s.view).setWidth w).toNat fun v => setReg w s d v k
  | .cmov c w d x => fun s k => force ((s.view.reg (if Cpu.holds c s.F then x else d)).setWidth w).toNat fun v => setReg w s d v k
  | .set c d => fun s k => force (BitVec.ofNat 8 (Cpu.holds c s.F).toNat).toNat fun v => writeLoc 8 s d v k
  | .bt w a n => fun s k => readSrc w s n fun n => k (s.flags { none4 with cf := ((s.view.reg a).setWidth w).getLsbD (n % w) })
  | .tzcnt w d x => fun s k => readLoc w s x fun v => if BitVec.ofNat w v = 0 then setReg 64 s d 64 fun s => k (s.flags none4) else
    force (BitVec.ofNat w (Cpu.count (fun i => BitVec.ofNat w v &&& .ofNat w (2 ^ (i + 1) - 1) == 0) w)).toNat fun v => setReg w s d v fun s => k (s.flags none4)
  | .popcnt w d x => fun s k => readLoc w s x fun v => force (BitVec.ofNat w (Cpu.count (BitVec.ofNat w v).getLsbD w)).toNat fun n =>
    setReg w s d n fun s => k (s.flags { cf := false, zf := BitVec.ofNat w v == 0, sf := false, of := false })
  | .push x => fun s k => readSrc 64 s x fun v => push s v k
  | .pop d => fun s k => pop s fun v s => putReg s d v k
  | .jcc c d => fun s k => yes (Cpu.holds c s.F) (force (s.view.pc + d).toNat fun a => jump s a k) (k s)
  | .jmp x => fun s k => target s x fun a => jump s a k
  | .call x => fun s k => target s x fun a => force s.view.pc.toNat fun v => push s v fun s => jump s a k
  | .ret => fun s k => pop s fun v s => jump s v k
  | .nop => fun s k => k s
  | .ud2 => fun _ _ => none
end
@[implemented_by execC] def exec := recursors% execC

inductive Block | nil | cons (next : Nat) (i : Instr) (rest : Block)
inductive Code | none | at (pc : Nat) (b : Block) | split (s : Nat) (l r : Code)

def Code.findC {α : Type} (a : Nat) (go : Block → α) (e : α) : Code → α
  | .none => e
  | .at p b => if p = a then go b else e
  | .split s l r => if s ≤ a then r.findC a go e else l.findC a go e
def Code.findD {α : Type} (c : Code) (a : Nat) (go : Block → α) (e : α) : α := c.findC a go e
@[implemented_by Code.findD] def Code.find {α : Type} (c : Code) (a : Nat) (go : Block → α) (e : α) : α :=
  Code.rec e (fun p b => yes (Nat.beq p a) (go b) e) (fun s _ _ l r => yes (Nat.ble s a) r l) c

@[inline] def Mem.headC {α : Type} (m : Mem) (k : Mem → α) : α := k m
/-- `k m`, with the head of `m` evaluated first. Without it a chain of projections grows until the next store, and every load walks it. -/
@[implemented_by Mem.headC] def Mem.head {α : Type} (m : Mem) (k : Mem → α) : α :=
  Mem.rec (k .none) (fun w lo len t => k (.region w lo len t)) (fun s l r _ _ => k (.split s l r)) m

def Block.runC (go : St → Option St) : Block → St → Option St
  | .nil, s => go s
  | .cons n i r, s => exec i ⟨s.R, s.F, n, s.M⟩ fun s => if s.pc = n then r.runC go s else go s
@[implemented_by Block.runC] def Block.run (go : St → Option St) (b : Block) : St → Option St :=
  Block.rec go (fun n i _ rest s => s.M.head fun M => exec i ⟨s.R, s.F, n, M⟩ fun s => yes (Nat.beq s.pc n) (rest s) (go s)) b

def runC (c : Code) : Nat → St → Option St
  | 0, s => some s
  | n + 1, s => c.find s.pc (fun b => b.run (runC c n) s) none
@[implemented_by runC] def run (c : Code) (n : Nat) : St → Option St :=
  Nat.rec some (fun _ ih s => c.find s.pc (fun b => b.run ih s) none) n

end Soulgem.Accepts
