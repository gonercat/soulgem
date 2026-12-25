import Soulgem.Machine.CpuLinux
import Soulgem.Machine.Decode

set_option autoImplicit true

namespace Soulgem.X86

structure Proc where
  data : MachineData
  pc : Int64
  guards : List Range
  reads : List ReadEv
  reported : Bytes

/-- `wild`: the process does something this file does not describe. -/
inductive State
  | live (p : Proc)
  | ended (x : Run)
  | wild

def Proc.killed (p : Proc) : Run := ⟨p.reads, p.reported, .killed⟩

structure Loads (img : Bytes) (e : Elf) (p : Proc) : Prop where
  mem : p.data.dmem = img.At e.base
  pc : p.pc = .ofBitVec e.entry
  guards : p.guards = []
  reads : p.reads = []
  reported : p.reported = []

def Faults (e : Elf) (guards : List Range) (write : Bool) (a : Addr) (n : Nat) : Prop :=
  ∃ i < n, (∃ g ∈ guards, g.Has (a.plus i)) ∨ (write = true ∧ e.text.Has (a.plus i))

def Stored (m m' : DataMem) (a : Addr) {w : Width} (v : w.type) : Prop :=
  ∀ b : Addr, m'[b]? = if (∃ i < w.bytes, b = a.plus i) ∧ m[b]?.isSome
    then (m.storeInt a w.bytes v.toInt)[b]? else m[b]?

inductive Outcome
  | next (s : MachineState)
  | fault
  | wild

def May (e : Elf) (g : List Range) : Effects → Outcome → Prop
  | .done s, o => o = .next s
  | .unimplemented _, o => o = .wild
  | .gp_unaligned _ _, o => o = .fault
  | .nonmem_load m _ _ ret, o => o = .fault ∨ ∃ v, May e g (ret v m) o
  | .nonmem_store m a v ret, o => o = .fault ∨ ∃ m', Stored m m' a v ∧ May e g (ret m') o
  | @Effects.undefined α _ ret, o => ∃ v : α, May e g (ret v) o
  | .require_read_access a w ok, o =>
    (Faults e g false a w.bytes ∧ o = .fault) ∨ (¬ Faults e g false a w.bytes ∧ May e g (ok ()) o)
  | .require_write_access a w ok, o =>
    (Faults e g true a w.bytes ∧ o = .fault) ∨ (¬ Faults e g true a w.bytes ∧ May e g (ok ()) o)
  | .require_exec_access _ ok, o => May e g (ok ()) o

def Dec.run (d : Dec) (s : MachineData) (pc : Int64) : Effects :=
  let after := pc + .ofNat d.len
  let _ : Labels := ⟨fun _ => after + d.rel⟩
  d.instr.interp s ⟨pc, after⟩ (fun s => .done ⟨s, after⟩) (fun a s => .done ⟨s, a⟩)

open scoped Classical

def Resumes (p p' : Proc) (a : BitVec 64) (m : DataMem) : Prop :=
  ∃ rcx r11 status zmms, p' = { p with
    pc := p.pc + 2
    data := { regs := { p.data.regs with rax := .ofBitVec a, rcx, r11 }, zmms, status, dmem := m } }

def Known (m : DataMem) (a : Addr) (n : Nat) : Prop := ∀ i < n, m[a.plus i]?.isSome

def Writable (e : Elf) (m : DataMem) (a : Addr) (n : Nat) : Prop :=
  Known m a n ∧ ∀ i < n, ¬ e.text.Has (a.plus i)

def Pread (e : Elf) (p : Proc) (c : State) : Prop :=
  let r := p.data.regs
  let (buf, n) := (r.rsi.toBitVec, r.rdx.toNat)
  if r.rdi = 0 ∧ Writable e p.data.dmem buf n then
    ∃ got rest a p', got.length + rest.length ≤ n ∧ c = .live p' ∧
      ((a = .ofNat 64 got.length ∧ Resumes { p with reads := p.reads ++ [⟨r.r10.toNat, n, got⟩] } p' a
          (p.data.dmem.storeBytes buf (got ++ rest)))
        ∨ (isError a ∧ Resumes p p' a (p.data.dmem.storeBytes buf (got ++ rest))))
  else c = .wild

/-- Marks a failed `write` among the guards; `mmap` adds no empty range. -/
def torn : Range := ⟨0, 0⟩

/-- `reported`: the bytes that `write` has reported as written. What stands there after an error is open. -/
def Write (p : Proc) (c : State) : Prop :=
  let r := p.data.regs
  let (buf, n) := (r.rsi.toBitVec, r.rdx.toNat)
  if r.rdi = 1 ∧ 0 < n ∧ Known p.data.dmem buf n then
    ∃ a p', c = .live p' ∧
      ((∃ k bs, k ≤ n ∧ p.data.dmem.loadBytes buf k = some bs ∧ a = .ofNat 64 k ∧ Resumes { p with reported := p.reported ++ bs } p' a p.data.dmem)
        ∨ (isError a ∧ Resumes { p with guards := torn :: p.guards } p' a p.data.dmem))
  else c = .wild

def Mmap (p : Proc) (c : State) : Prop :=
  let r := p.data.regs
  let n := r.rsi.toNat
  if r.r10 = 0x124022 ∧ r.r8 = 0xffffffffffffffff ∧ r.r9 = 0 ∧ 0 < n ∧ n % 4096 = 0 ∧ r.rdi.toNat + n ≤ 2 ^ 47 ∧ (r.rdx = 0 ∨ r.rdx = 3) then
    ∃ a p', c = .live p' ∧ ((isError a ∧ Resumes p p' a p.data.dmem) ∨
      ((∀ i < n, p.data.dmem[a.plus i]? = none) ∧
        if r.rdx = 0 then Resumes { p with guards := ⟨a, n⟩ :: p.guards } p' a p.data.dmem
        else Resumes p p' a (p.data.dmem.storeBytes a (List.replicate n 0))))
  else c = .wild

def Answers (e : Elf) (p : Proc) (c : State) : Prop :=
  let r := p.data.regs
  match r.rax.toNat with
  | 1 => Write p c
  | 9 => Mmap p c
  | 17 => Pread e p c
  | 231 => c = .ended ⟨p.reads, p.reported, .code (r.rdi.toNat % 256)⟩ ∨ (torn ∈ p.guards ∧ r.rdi.toNat % 256 = 0 ∧ ∃ out, c = .ended ⟨p.reads, out, .code 0⟩) ∨
      ∃ a p', isError a ∧ c = .live p' ∧ Resumes p p' a p.data.dmem
  | _ => c = .wild

def fetch (img : Bytes) (e : Elf) (pc : Int64) : Option Fetched :=
  let off := (pc.toBitVec - e.base).toNat
  if off < img.length then decode (img.drop off) else none

inductive Step (img : Bytes) (e : Elf) (p : Proc) : State → Prop
  | lost : fetch img e p.pc = none → Step img e p .wild
  | call : fetch img e p.pc = some .syscall → Answers e p c → Step img e p c
  | next : fetch img e p.pc = some (.op d) → May e p.guards (d.run p.data p.pc) (.next s) →
      Step img e p (.live { p with data := s.data, pc := s.pc })
  | fault : fetch img e p.pc = some (.op d) → May e p.guards (d.run p.data p.pc) .fault →
      Step img e p (.ended p.killed)
  | wild : fetch img e p.pc = some (.op d) → May e p.guards (d.run p.data p.pc) .wild → Step img e p .wild

end Soulgem.X86
