import Soulgem.Image.Asm

/-! The instructions that generated code may use. Sizes `w` are in bits. -/

namespace Soulgem.C

open X86 X86.Ops

/-- `b + x * s / 8 + d`. -/
structure Ad where
  b : Gpr
  x : Option (Gpr × Nat)
  d : Nat
deriving DecidableEq

inductive Opd
  | r (a : Gpr)
  | i (n : Nat)
  | m (a : Ad)
  | sl (d : Nat)
deriving DecidableEq

inductive Bin | add | sub | and | xor | or | mul
deriving DecidableEq

inductive CC | e | ne | b | ae | a | be
deriving DecidableEq

inductive I
  | mov (w : Nat) (d : Gpr) (o : Opd)
  | big (d : Gpr) (n : Nat)
  | bin (f : Bin) (d : Gpr) (o : Opd)
  | shi (l : Bool) (d : Gpr) (k : Nat)
  | shx (l : Bool) (d a n : Gpr)
  | lea (d : Gpr) (a : Ad)
  | lea4 (d : Gpr) (a : Ad)
  | tz (d a : Gpr)
  | cnt (d a : Gpr)
  | zx (d : Gpr) (a : Ad)
  | st (w : Nat) (m o : Opd)
  | push (a : Gpr)
  | pop (a : Gpr)
  | cmp (w : Nat) (a b : Opd)
  | test (a : Gpr) (b : Opd)
  | jcc (c : CC) (t : Nat)
  | jmp (t : Nat)
  | call (t : Nat)
  | ret
  | trap
  | tick (a : Nat)
deriving DecidableEq

def Ad.to (a : Ad) : Cpu.Addr := ⟨.reg a.b.no, a.x.map fun p => (p.1.no, p.2 / 8), .ofNat 64 a.d, false⟩

def Opd.to : Opd → Cpu.Src
  | .r a => .loc (.reg a.no)
  | .i n => .imm (.ofNat 64 n)
  | .m a => .loc (.mem a.to)
  | .sl d => .loc (.mem ⟨.reg 4, none, .ofNat 64 d, false⟩)

/-- For an operand that is no number. -/
def Opd.loc (o : Opd) : Cpu.Loc := match o.to with | .loc l => l | .imm _ => .reg 0

def CC.code : CC → Nat
  | .e => 4 | .ne => 5 | .b => 2 | .ae => 3 | .a => 7 | .be => 6

/-- `rel`: the distance of the jump. -/
def I.ins (c : I) (rel : Cpu.Word) : Cpu.Instr :=
  match c with
  | .mov w d o => .mov w (.reg d.no) o.to
  | .big d n => .mov 64 (.reg d.no) (.imm (.ofNat 64 n))
  | .bin .add d o => .alu .add 64 (.reg d.no) o.to
  | .bin .sub d o => .alu .sub 64 (.reg d.no) o.to
  | .bin .and d o => .alu .and 64 (.reg d.no) o.to
  | .bin .xor d o => .alu .xor 64 (.reg d.no) o.to
  | .bin .or d o => .alu .or 64 (.reg d.no) o.to
  | .bin .mul d o => .imul 64 d.no (.reg d.no) o.to
  | .shi l d k => .shift (if l then .shl else .shr) 64 (.reg d.no) (.imm (.ofNat 64 k))
  | .shx l d a n => .shiftx (if l then .shl else .shr) 64 d.no (.reg a.no) n.no
  | .lea d a => .lea 64 d.no a.to
  | .lea4 d a => .lea 32 d.no a.to
  | .tz d a => .tzcnt 64 d.no (.reg a.no)
  | .cnt d a => .popcnt 64 d.no (.reg a.no)
  | .zx d a => .extend false 32 8 d.no (.mem a.to)
  | .st w m o => .mov w m.loc o.to
  | .push a => .push (.loc (.reg a.no))
  | .pop a => .pop a.no
  | .cmp w a b => .alu .cmp w a.loc b.to
  | .test a b => .alu .test 64 (.reg a.no) b.to
  | .jcc c _ => .jcc c.code rel
  | .jmp _ => .jmp (.imm rel)
  | .call _ => .call (.imm rel)
  | .ret => .ret
  | .trap => .ud2
  | .tick a => .alu .sub 64 (.mem ⟨.none, none, .ofNat 64 a, false⟩) (.imm 1)

def I.to : I → Option Nat
  | .jcc _ t | .jmp t | .call t => some t
  | _ => none

variable {X : Ctx} {i : Nat} {s : Cpu.State}

structure Is (X : Ctx) (i : Nat) (c : I) (len : Nat) (rel : Cpu.Word) : Prop where
  code : Cpu.fetch X.img X.e (X.pc i) = some (.op (c.ins rel) len)
  next : X.pc i + .ofNat 64 len = X.pc (i + 1)
  jump : ∀ t, c.to = some t → X.pc (i + 1) + rel = X.pc t

def At (X : Ctx) (i : Nat) (c : I) : Prop := ∃ len rel, Is X i c len rel

theorem go {c : I} (h : At X i c) (k : ∀ rel, (∀ t, c.to = some t → X.pc (i + 1) + rel = X.pc t) → ∀ W, Fits X.e X.gs W →
    Yields (c.ins rel).run W { s with pc := X.pc (i + 1) } fun _ t => X.From t.pc t) : X.Sf i s := by
  obtain ⟨len, rel, h⟩ := h
  refine Safe.op h.code X.dead fun W hW t ht => k rel h.jump W hW () t ?_
  rw [← h.next]; exact ht

def V (s : Cpu.State) (r : Gpr) : Nat := (s.get r).toNat

def Ad.at (a : Ad) (s : Cpu.State) : Cpu.Word :=
  s.get a.b + (match a.x with | some (x, w) => s.get x * .ofNat 64 (w / 8) | none => 0) + .ofNat 64 a.d

theorem ad_eq (a : Ad) : a.to.at s = a.at s := by obtain ⟨b, _ | x, d⟩ := a <;> rfl

theorem sl_eq (d : Nat) : Cpu.Addr.at ⟨.reg 4, none, .ofNat 64 d, false⟩ s = s.get .rsp + .ofNat 64 d := by
  show s.get .rsp + 0 + _ = _; rw [show (0 : Cpu.Word) = 0#64 from rfl, BitVec.add_zero]

def Opd.val (w : Nat) (s : Cpu.State) (v : Nat) : Opd → Prop
  | .r a => V s a % 2 ^ w = v
  | .i n => n < 2 ^ 64 ∧ n % 2 ^ w = v
  | .m a => Has s.mem (a.at s) (w / 8) v
  | .sl d => Has s.mem (s.get .rsp + .ofNat 64 d) (w / 8) v

def Big (w : Nat) : Prop := w = 32 ∨ w = 64
def Fit (w : Nat) : Prop := w = 8 ∨ Big w

theorem num {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem of_num {w v : Nat} (hw : w ≤ 64) (x : Cpu.Word) (h : x.toNat % 2 ^ w = v) : x.setWidth w = .ofNat w v := by
  subst h; apply BitVec.eq_of_toNat_eq; simp

section
variable {w v : Nat} {W : Cpu.World} {o : Opd} {Q : BitVec w → Cpu.State → Prop} (hW : Fits X.e X.gs W)
include hW

theorem Yields.src (hw : w ≤ 64) (h : o.val w s v) (k : Q (.ofNat w v) s) : Yields (o.to.read w) W s Q := by
  cases o with
  | r a => exact .bind (.get (.pure (by rw [show (s.reg a.no).setWidth w = _ from of_num hw _ h]; exact k)))
  | i n => obtain ⟨-, rfl⟩ := h; exact .pure (by rw [BitVec.setWidth_ofNat_of_le hw, show BitVec.ofNat w n = .ofNat w (n % 2 ^ w) by apply BitVec.eq_of_toNat_eq; simp]; exact k)
  | m a => exact .bind (.get (.load hW fun _ x hx => by rw [hx v (by rw [ad_eq]; exact h)]; exact k))
  | sl d => exact .bind (.get (.load hW fun _ x hx => by rw [hx v (by rw [sl_eq]; exact h)]; exact k))

theorem Yields.loc (hw : w ≤ 64) (hi : ∀ n, o ≠ .i n) (h : o.val w s v) (k : Q (.ofNat w v) s) : Yields (o.loc.read w) W s Q := by
  have := Yields.src hW hw h k
  cases o <;> first | exact this | exact absurd rfl (hi _)
end

end Soulgem.C
