import Soulgem.Machine.CpuLinux

/-! What a program does under Linux on this processor, for programs with one pipe and one memory file.
Processes are told apart by their place in a list, not by their numbers. The pipe is a bag: the order of its bytes is open. -/

set_option autoImplicit false

namespace Soulgem.Cpu
open X86 (Range Elf elf? isError)

structure Proc where
  cpu : State
  guards : List Range := []
  ended : Option Exit := none

/-- `given`: every byte that a `write` may have put in. `left`: how many bytes a `write` has reported and no `read` has taken, at least. -/
structure Pipe where
  one : Nat
  other : Nat
  given : Bytes := []
  left : Nat := 0

/-- The first process is at place 0. `args`: the command line, the program's name first. `opened`: `open` has answered 0, so
what `pread64` reads at 0 is the file that the second word names. `file`: the number of the memory file; what is in it is open. `reported`: the bytes that `write` has reported as written. `failed`: one such `write` has answered an error. -/
structure Kernel where
  procs : List Proc
  args : List Bytes := []
  opened : Bool := false
  pipe : Option Pipe := none
  file : Option Nat := none
  reads : List ReadEv := []
  reported : Bytes := []
  failed : Bool := false

namespace Kernel

def Runs (k : Kernel) (i : Nat) (p : Proc) : Prop := k.procs[i]? = some p ∧ p.ended = none

def ends (k : Kernel) (fd : Nat) : Option Pipe := k.pipe.filter fun q => fd = q.one ∨ fd = q.other

/-- The run up to this moment. A first process that still runs counts as killed. -/
def run (k : Kernel) : Run := ⟨k.reads, k.reported, ((k.procs[0]?).bind Proc.ended).getD .killed⟩

end Kernel

/-- What the kernel does to a process: `on` lets it go on, `wild` is not described here. -/
inductive After
  | on (p : Proc) (k : Kernel)
  | fork (p child : Proc) (k : Kernel)
  | stop (x : Exit) (k : Kernel)
  | wild

section
open scoped Classical
variable (e : Elf) (k : Kernel) (i : Nat) (p : Proc) (c : After)

/-- `read` on the pipe. Only the bytes that the answer counts come from it. After an error, how many it has taken is open. -/
def ReadPipe (q : Pipe) : Prop :=
  let s := p.cpu
  if Writable e s.mem s.rsi s.rdx.toNat then
    ∃ got rest a s', got.length + rest.length ≤ s.rdx.toNat ∧ Returns s s' a (fill s.mem s.rsi (got ++ rest)) ∧
      ((a = .ofNat 64 got.length ∧ got ⊆ q.given ∧ c = .on { p with cpu := s' } { k with pipe := some { q with left := q.left - got.length } })
        ∨ (isError a ∧ c = .on { p with cpu := s' } { k with pipe := some { q with left := 0 } }))
  else c = .wild

def WritePipe (q : Pipe) : Prop :=
  let s := p.cpu
  if 0 < s.rdx.toNat ∧ s.rdx.toNat ≤ 4096 ∧ Known s.mem s.rsi s.rdx.toNat then
    ∃ bs a s', Has s.mem s.rsi bs ∧ bs.length ≤ s.rdx.toNat ∧ Returns s s' a s.mem ∧
      ((a = .ofNat 64 bs.length ∧ c = .on { p with cpu := s' } { k with pipe := some { q with given := q.given ++ bs, left := q.left + bs.length } })
        ∨ (isError a ∧ c = .on { p with cpu := s' } { k with pipe := some { q with given := q.given ++ bs } }))
  else c = .wild

/-- Standard output, by the first process. What stands there after an error is open. -/
def Write : Prop :=
  let s := p.cpu
  if i = 0 ∧ 0 < s.rdx.toNat ∧ Known s.mem s.rsi s.rdx.toNat then
    ∃ bs a s', Has s.mem s.rsi bs ∧ bs.length ≤ s.rdx.toNat ∧ Returns s s' a s.mem ∧
      ((a = .ofNat 64 bs.length ∧ c = .on { p with cpu := s' } { k with reported := k.reported ++ bs })
        ∨ (isError a ∧ c = .on { p with cpu := s' } { k with failed := true }))
  else c = .wild

/-- The first process may put the file that the command names in the place of descriptor 0, before it has read, made the pipe or forked. -/
def Kernel.Fresh (k : Kernel) : Prop := k.reads = [] ∧ k.pipe.isNone ∧ k.procs.length = 1

/-- A call for the memory file or for descriptor 0: the answer is open, and so are the `n` bytes at `rsi` afterwards. -/
def FileCall (n : Nat) (next : Word → Kernel) : Prop :=
  let s := p.cpu
  if Writable e s.mem s.rsi n then ∃ bs a s', bs.length = n ∧ Returns s s' a (fill s.mem s.rsi bs) ∧ c = .on { p with cpu := s' } (next a)
  else c = .wild

/-- `open` for reading and with O_NONBLOCK, of the file that the command names. If the answer is 0, descriptor 0 is this file. -/
def OpenInput : Prop :=
  if k.Fresh ∧ p.cpu.rsi = 0x800 ∧ ∃ name path, k.args = [name, path] ∧ Has p.cpu.mem p.cpu.rdi (path ++ [0]) then
    FileCall e p c 0 fun a => { k with opened := k.opened || a == 0 }
  else c = .wild

/-- With one word on the command line the input is standard input, with two the file that the second names. Any other read is `wild`. -/
def ReadInput : Prop :=
  let s := p.cpu
  if (k.args.length = 1 ∨ k.opened) ∧ s.rdi = 0 ∧ Writable e s.mem s.rsi s.rdx.toNat then
    ∃ got rest a s', got.length + rest.length ≤ s.rdx.toNat ∧ Returns s s' a (fill s.mem s.rsi (got ++ rest)) ∧
      ((a = .ofNat 64 got.length ∧ c = .on { p with cpu := s' } { k with reads := k.reads ++ [⟨s.r10.toNat, s.rdx.toNat, got⟩] })
        ∨ (isError a ∧ c = .on { p with cpu := s' } k))
  else c = .wild

/-- Fresh memory, or with no access rights a guard; the flags are PRIVATE, ANONYMOUS, NORESERVE, STACK and FIXED_NOREPLACE. -/
def Mmap : Prop :=
  let s := p.cpu
  let n := s.rsi.toNat
  if s.r10 = 0x124022 ∧ s.r8 = 0xffffffffffffffff ∧ s.r9 = 0 ∧ 0 < n ∧ n % 4096 = 0 ∧ s.rdi.toNat + n ≤ 2 ^ 47 ∧ (s.rdx = 0 ∨ s.rdx = 3) then
    ∃ a s', (isError a ∧ Returns s s' a s.mem ∧ c = .on { p with cpu := s' } k) ∨
      ((∀ i < n, s.mem (a.plus i) = none) ∧
        if s.rdx = 0 then Returns s s' a s.mem ∧ c = .on { p with cpu := s', guards := ⟨a, n⟩ :: p.guards } k
        else Returns s s' a (fill s.mem a (List.replicate n 0)) ∧ c = .on { p with cpu := s' } k)
  else c = .wild

/-- `pipe`, by the first process and answered with 0 at most once. Which of the two numbers is the reading end is open. -/
def MakePipe : Prop :=
  let s := p.cpu
  if i = 0 ∧ k.pipe.isNone ∧ Writable e s.mem s.rdi 8 then
    ∃ a s' bs, bs.length = 8 ∧ Returns s s' a (fill s.mem s.rdi bs) ∧
      ((a = 0 ∧ c = .on { p with cpu := s' } { k with pipe := some { one := le (bs.take 4), other := le (bs.drop 4) } })
        ∨ (isError a ∧ c = .on { p with cpu := s' } k))
  else c = .wild

/-- `memfd_create`, by the first process after `pipe` and at most once answered with a number. It is neither 0 nor 1, for `pipe` took these if they were free;
nor can `pipe` get the number of a file that was closed. -/
def MakeFile : Prop :=
  if i = 0 ∧ k.file.isNone ∧ k.pipe.isSome then FileCall e p c 0 fun a => if isError a then k else { k with file := some a.toNat }
  else c = .wild

/-- Only the first process forks. The child gets 0; the first process gets an error exactly if there is no child. -/
def Fork : Prop :=
  let s := p.cpu
  if i = 0 then
    ∃ a s', Returns s s' a s.mem ∧ ((isError a ∧ c = .on { p with cpu := s' } k) ∨
      ∃ s'', a ≠ 0 ∧ ¬ isError a ∧ Returns s s'' 0 s.mem ∧ c = .fork { p with cpu := s' } { p with cpu := s'' } k)
  else c = .wild

def Wait : Prop :=
  let s := p.cpu
  if i = 0 ∧ s.rdi = 0xffffffffffffffff ∧ s.rsi = 0 ∧ s.rdx = 0 ∧ s.r10 = 0 then ∃ a s', Returns s s' a s.mem ∧ c = .on { p with cpu := s' } k
  else c = .wild

/-- `exit_group`. After a failed `write`, a first process that ends with 0 may leave any output. The answer may be an error. -/
def Leave : Prop :=
  let s := p.cpu
  let x := Exit.code (s.rdi.toNat % 256)
  c = .stop x k ∨ (i = 0 ∧ k.failed ∧ x = .code 0 ∧ ∃ out, c = .stop x { k with reported := out }) ∨
    ∃ a s', isError a ∧ Returns s s' a s.mem ∧ c = .on { p with cpu := s' } k

def Calls : Prop :=
  let s := p.cpu
  match s.rax.toNat with
  | 0 => match k.ends s.rdi.toNat with | some q => ReadPipe e k p c q | none => c = .wild -- read
  | 1 => -- write
    if s.rdi = 1 then if (k.ends 1).isNone then Write k i p c else c = .wild
    else match k.ends s.rdi.toNat with | some q => WritePipe k p c q | none => c = .wild
  | 9 => Mmap k p c -- mmap
  | 2 => OpenInput e k p c -- open
  | 3 => if s.rdi = 0 ∧ k.Fresh ∨ k.file = some s.rdi.toNat then FileCall e p c 0 fun _ => k else c = .wild -- close
  | 18 => if k.file = some s.rdi.toNat then FileCall e p c 0 fun _ => k else c = .wild -- pwrite64
  | 17 => -- pread64
    if s.rdi = 0 then if (k.ends 0).isNone then ReadInput e k p c else c = .wild
    else if k.file = some s.rdi.toNat then FileCall e p c s.rdx.toNat fun _ => k else c = .wild
  | 22 => MakePipe e k i p c -- pipe
  | 57 => Fork k i p c -- fork
  | 61 => Wait k i p c -- wait4
  | 231 => Leave k i p c -- exit_group
  | 319 => MakeFile e k i p c -- memfd_create
  | _ => c = .wild

end

/-- Guards cannot be accessed and the program cannot be written. All else in `W` is open. -/
def Allows (e : Elf) (p : Proc) (W : World) : Prop :=
  ∀ write a, W.deny write a = true ↔ (∃ g ∈ p.guards, g.Has a) ∨ write = true ∧ e.text.Has a

inductive Acts (img : Bytes) (e : Elf) (k : Kernel) (i : Nat) (p : Proc) : After → Prop
  | lost : fetch img e p.cpu.pc = none → Acts img e k i p .wild
  | call {c : After} : fetch img e p.cpu.pc = some .syscall → Calls e k i p c → Acts img e k i p c
  | next {x : Instr} {n : Nat} {W : World} {s : State} : fetch img e p.cpu.pc = some (.op x n) → Allows e p W →
      x.run W { p.cpu with pc := p.cpu.pc + .ofNat 64 n } = some ((), s) → Acts img e k i p (.on { p with cpu := s } k)
  | fault {x : Instr} {n : Nat} {W : World} : fetch img e p.cpu.pc = some (.op x n) → Allows e p W →
      x.run W { p.cpu with pc := p.cpu.pc + .ofNat 64 n } = none → Acts img e k i p (.stop .killed k)

inductive Moment
  | live (k : Kernel)
  | wild

def Kernel.stop (k : Kernel) (i : Nat) (p : Proc) (x : Exit) : Kernel := { k with procs := k.procs.set i { p with ended := some x } }

def After.moment (k : Kernel) (i : Nat) (p : Proc) : After → Moment
  | .on p k' => .live { k' with procs := k.procs.set i p }
  | .fork p c k' => .live { k' with procs := k.procs.set i p ++ [c] }
  | .stop x k' => .live (k'.stop i p x)
  | .wild => .wild

inductive Moves (img : Bytes) (e : Elf) (k : Kernel) : Moment → Prop
  | act {i : Nat} {p : Proc} {a : After} : k.Runs i p → Acts img e k i p a → Moves img e k (a.moment k i p)
  | kill {i : Nat} {p : Proc} : k.Runs i p → Moves img e k (.live (k.stop i p .killed))

inductive Leads (img : Bytes) : Moment → Prop
  | unknown : elf? img = none → Leads img .wild
  | start {e : Elf} {args : List Bytes} {s : State} : elf? img = some e → Loads img e args s → Leads img (.live { procs := [{ cpu := s }], args })
  | step {e : Elf} {k : Kernel} {w : Moment} : elf? img = some e → Leads img (.live k) → Moves img e k w → Leads img w

/-- `x` is the run of the program up to some moment; its output is what `write` has reported as written, and
open if it ends with 0 after a failed `write`. If `wild` can be reached, every `x` is, and `Claim` fails. So `Claim` also says
where `x.reads` come from: standard input if the command has one word, the file that the second word names if it has two. -/
def Performs (img : Bytes) (x : Run) : Prop :=
  (∃ k, Leads img (.live k) ∧ x = k.run) ∨ Leads img .wild

/-- Process `i` may have to wait for another one of the run: for bytes in the pipe, for room in it (it takes 4096 bytes at least), or for a child. -/
def Waits (img : Bytes) (e : Elf) (k : Kernel) (i : Nat) (p : Proc) : Prop :=
  fetch img e p.cpu.pc = some .syscall ∧ match p.cpu.rax.toNat with
    | 0 => ∃ q, k.ends p.cpu.rdi.toNat = some q ∧ q.left = 0
    | 1 => ∃ q, k.ends p.cpu.rdi.toNat = some q ∧ 4096 < q.given.length + p.cpu.rdx.toNat
    | 61 => ∃ j p', j ≠ i ∧ k.Runs j p'
    | _ => False

/-- Nothing undescribed happens, and every run comes to a moment when none of its processes runs any more. This is said of the runs `r` that stand still
only while each process that is left may have to wait for another one. So Linux has to let the others go on. It does not while the program is
stopped, while nobody takes its output, while the file system of its input does not answer, or while `wait4` waits for a child from before the start. -/
def Ends (img : Bytes) : Prop :=
  ¬ Leads img .wild ∧ ∀ e (r : Nat → Kernel), elf? img = some e → Leads img (.live (r 0)) →
    (∀ n, Moves img e (r n) (.live (r (n + 1))) ∨ r (n + 1) = r n ∧ ∀ i p, (r n).Runs i p → Waits img e (r n) i p) → ∃ n, ∀ i p, ¬ (r n).Runs i p

end Soulgem.Cpu
