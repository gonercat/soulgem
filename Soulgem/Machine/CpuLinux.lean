import Soulgem.Statement.Run
import Soulgem.Machine.CpuDecode

set_option autoImplicit false

namespace Soulgem.X86

abbrev Addr := BitVec 64

def _root_.BitVec.plus (a : BitVec 64) (i : Nat) : Addr := a + BitVec.ofNat 64 i

structure Range where
  start : Addr
  len : Nat

def Range.Has (r : Range) (a : Addr) : Prop := ∃ i < r.len, a = r.start.plus i

structure Elf where
  entry : Addr
  base : Addr
  size : Nat
deriving DecidableEq

def Elf.text (e : Elf) : Range := ⟨e.base, e.size⟩

def elf? (img : Bytes) : Option Elf :=
  let u (off n : Nat) := Cpu.le ((img.drop off).take n)
  let entry := u 24 8
  let base := u 80 8
  if img.take 9 = [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0]
    ∧ u 16 2 = 2 ∧ u 18 2 = 62 ∧ u 20 4 = 1
    ∧ u 32 8 = 64 ∧ u 52 2 = 64 ∧ u 54 2 = 56 ∧ u 56 2 = 1
    ∧ u 64 4 = 1 ∧ u 68 4 = 5 ∧ u 72 8 = 0 ∧ u 96 8 = img.length ∧ u 104 8 = img.length ∧ u 112 8 = 4096
    ∧ base % 4096 = 0 ∧ 65536 ≤ base ∧ base + img.length ≤ 2 ^ 46
  then some ⟨.ofNat 64 entry, .ofNat 64 base, img.length⟩ else none

def isError (a : BitVec 64) : Prop := 2 ^ 64 - 4095 ≤ a.toNat

end Soulgem.X86

namespace Soulgem.Cpu
open X86 (Range Elf elf?)

abbrev Mem := Word → Option UInt8

namespace State

def rax (s : State) : Word := s.reg 0
def rdx (s : State) : Word := s.reg 2
def rsi (s : State) : Word := s.reg 6
def rdi (s : State) : Word := s.reg 7
def r8 (s : State) : Word := s.reg 8
def r9 (s : State) : Word := s.reg 9
def r10 (s : State) : Word := s.reg 10

end State

def Known (m : Mem) (a : Word) (n : Nat) : Prop := ∀ i < n, (m (a.plus i)).isSome

def Writable (e : Elf) (m : Mem) (a : Word) (n : Nat) : Prop := Known m a n ∧ ∀ i < n, ¬ e.text.Has (a.plus i)

def Has (m : Mem) (a : Word) (bs : Bytes) : Prop := ∀ i < bs.length, m (a.plus i) = bs[i]?

def fill (m : Mem) (a : Word) (bs : Bytes) : Mem := fun b => if (b - a).toNat < bs.length then bs[(b - a).toNat]? else m b

def Returns (s s' : State) (a : Word) (m : Mem) : Prop :=
  ∃ rcx r11 flags, s' =
    { reg := fun r => if r = 0 then a else if r = 1 then rcx else if r = 11 then r11 else s.reg r, flags, mem := m, pc := s.pc + 2 }

def fetch (img : Bytes) (e : Elf) (pc : Word) : Option Fetched :=
  if (pc - e.base).toNat < img.length then decode (img.drop (pc - e.base).toNat) else none

/-- The program in memory, and at `rsp` the number of arguments and a pointer to each. What else is in memory is open. -/
structure Loads (img : Bytes) (e : Elf) (args : List Bytes) (s : State) : Prop where
  image : Has s.mem e.base img
  count : ∃ bs, bs.length = 8 ∧ le bs = args.length ∧ Has s.mem (s.reg 4) bs
  each : ∀ i a, args[i]? = some a → 0 ∉ a ∧ ∃ bs, bs.length = 8 ∧ Has s.mem ((s.reg 4).plus (8 * i + 8)) bs ∧ Has s.mem (.ofNat 64 (le bs)) (a ++ [0])
  pc : s.pc = e.entry

end Soulgem.Cpu
