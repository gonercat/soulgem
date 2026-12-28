import Soulgem.Machine.Wp

namespace Soulgem

/-- The registers in Intel's order. -/
inductive Gpr | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
deriving DecidableEq

def Gpr.no (r : Gpr) : Cpu.Reg := .ofNat 16 r.ctorIdx

theorem Gpr.no_inj {a b : Gpr} (h : a.no = b.no) : a = b := by cases a <;> cases b <;> first | rfl | cases h

def Cpu.State.get (s : Cpu.State) (r : Gpr) : Cpu.Word := s.reg r.no

end Soulgem

namespace Soulgem.X86.Ops

/-- `off i`: where instruction `i` starts in the file. -/
structure Ctx where
  img : Bytes
  e : Elf
  R : Ends
  off : Nat → Nat
  gs : List Range
  rs : List ReadEv
  out : Bytes
  dead : R.run ⟨rs, out, .killed⟩

variable {X : Ctx} {n i : Nat} {s : Cpu.State}

def Ctx.pc (X : Ctx) (i : Nat) : Cpu.Word := X.e.addr (X.off i)

/-- Safe from the address `a`; the `pc` in `s` does not matter. -/
def Ctx.From (X : Ctx) (n : Nat) (a : Cpu.Word) (s : Cpu.State) : Prop := Safe X.img X.e X.R n ⟨{ s with pc := a }, X.gs, X.rs, X.out⟩

def Ctx.Sf (X : Ctx) (n i : Nat) (s : Cpu.State) : Prop := X.From n (X.pc i) s

theorem Ctx.Sf.here (h : X.Sf n i s) (hp : s.pc = X.pc i) : Safe X.img X.e X.R n ⟨s, X.gs, X.rs, X.out⟩ := by
  unfold Ctx.Sf Ctx.From at h; rw [← hp] at h; exact h

theorem Ctx.Sf.mono {m : Nat} (h : X.Sf n i s) (hm : m ≤ n) : X.Sf m i s := Safe.mono hm h

def put (s : Cpu.State) (d : Gpr) (v : Cpu.Word) (f : Cpu.Flags) : Cpu.State :=
  { s with reg := fun q => if q = d.no then v else s.reg q, flags := f }

theorem get_put (s : Cpu.State) (d r : Gpr) (v : Cpu.Word) (f : Cpu.Flags) : (put s d v f).get r = if r = d then v else s.get r := by
  by_cases h : r = d
  · subst h; rw [if_pos rfl]; exact if_pos rfl
  · rw [if_neg h]; exact if_neg fun e => h (Gpr.no_inj e)

theorem put_put (s : Cpu.State) (d : Gpr) (v : Cpu.Word) (f : Cpu.Flags) : put (put s d v f) d (s.get d) s.flags = s := by
  unfold put
  congr 1
  funext q
  dsimp only
  split
  · next h => rw [h]; rfl
  · rfl

end Soulgem.X86.Ops
