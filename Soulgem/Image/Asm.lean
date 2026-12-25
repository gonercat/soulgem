import Soulgem.Machine.IsoCheck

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

variable {X : Ctx} {n i : Nat} {s : MachineData}

def Ctx.pc (X : Ctx) (i : Nat) : Int64 := X.e.addr (X.off i)

def Ctx.Sf (X : Ctx) (n i : Nat) (s : MachineData) : Prop :=
  Safe X.img X.e (fun _ => True) X.R n ⟨s, X.pc i, X.gs, X.rs, X.out⟩

def Ctx.Fin (X : Ctx) (n : Nat) : Outcome → Prop
  | .next s => Safe X.img X.e (fun _ => True) X.R n ⟨s.data, s.pc, X.gs, X.rs, X.out⟩
  | .fault => X.R.run ⟨X.rs, X.out, .killed⟩
  | .wild => False

theorem Ctx.Sf.mono {m : Nat} (h : X.Sf n i s) (hm : m ≤ n) : X.Sf m i s := Safe.mono hm h

def put (s : MachineData) (d : Reg64) (v : BitVec 64) (st : StatusFlags) : MachineData :=
  { s with regs := s.regs.set64 d v, status := st }

theorem get_set (g : Reg64s) (d r : Reg64) (v : BitVec 64) :
    (g.set64 d v).get64 r = if r = d then v else g.get64 r := by
  split
  · next h => subst h; cases r <;> rfl
  · next h => cases d <;> cases r <;> first | rfl | exact absurd rfl h

structure Cmp {w : Nat} (st : StatusFlags) (a b : BitVec w) : Prop where
  z : st.zf = decide (a = b)
  c : st.cf = decide (a < b)

theorem cmp_flags {w : Nat} (a b : BitVec w) {af o : Bool} :
    Cmp (StatusFlags.from_result (a - b) ⟨(a - b).unsigned != a.unsigned - b.unsigned, af, o⟩) a b := by
  constructor
  · rw [StatusFlags.zf_from_result, sub_beq]; rfl
  · rw [StatusFlags.cf_from_result, unsigned_sub_ne]; rfl

end Soulgem.X86.Ops
