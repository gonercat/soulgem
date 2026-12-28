import Soulgem.Machine.Wp

set_option autoImplicit true

/-! Each store of unproved code is below 4 GiB (32-bit prefix) or in the current stack frame. -/

namespace Soulgem.X86
open Cpu (Mem Word M Instr)

/-- The 8 extra bytes are for a store that starts below 2^32. -/
@[irreducible] def lowEnd : Nat := 2 ^ 32 + 8

/-- `guardLen` bytes below `bot` are inaccessible; the word at `top` is the last return address. -/
structure Stack where
  bot : Nat
  top : Nat

def maxFrame : Nat := 4096 * 15
def guardLen : Nat := 4096 * 16

structure Stack.Ok (K : Stack) : Prop where
  low : lowEnd + guardLen ≤ K.bot
  high : K.top + 8 ≤ 2 ^ 47

/-- Keeps `rsp`, `pc` and known memory; writes only low memory and `[rsp, rsp + d)`. -/
structure Kept (d : Nat) (s t : Cpu.State) : Prop where
  rsp : t.reg 4 = s.reg 4
  pc : t.pc = s.pc
  known : ∀ a, (s.mem a).isSome → (t.mem a).isSome
  mem : ∀ a : Word, lowEnd ≤ a.toNat → ¬ ((s.reg 4).toNat ≤ a.toNat ∧ a.toNat < (s.reg 4).toNat + d) → t.mem a = s.mem a

def Keeps {α : Type} (d : Nat) (x : M α) : Prop := ∀ W s v t, (s.reg 4).toNat + d < 2 ^ 63 → x W s = some (v, t) → Kept d s t

theorem Kept.same {s t : Cpu.State} (hr : t.reg 4 = s.reg 4) (hp : t.pc = s.pc) (hm : t.mem = s.mem) : Kept d s t :=
  ⟨hr, hp, fun a h => hm ▸ h, fun a _ _ => by rw [hm]⟩

namespace Keeps
variable {α β : Type} {d : Nat}

theorem bind {x : M α} {f : α → M β} (hx : Keeps d x) (hf : ∀ a, Keeps d (f a)) : Keeps d (x >>= f) := fun W s b t hr h => by
  obtain ⟨⟨a, u⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp (show (x W s).bind (fun y => f y.1 W y.2) = some (b, t) from h)
  have k := hx W s a u hr h1
  have k' := hf a W u b t (by rw [k.rsp]; exact hr) h2
  exact ⟨k'.rsp.trans k.rsp, k'.pc.trans k.pc, fun a h => k'.known a (k.known a h), fun a h1 h2 => (k'.mem a h1 (by rw [k.rsp]; exact h2)).trans (k.mem a h1 h2)⟩

theorem modify {f : Cpu.State → Cpu.State} (h : ∀ s, (s.reg 4).toNat + d < 2 ^ 63 → Kept d s (f s)) : Keeps d (_root_.modify f) := fun _ s _ _ hr e => by cases e; exact h s hr

theorem pure (a : α) : Keeps d (Pure.pure a) := fun _ _ _ _ _ e => by cases e; exact .same rfl rfl rfl
theorem get : Keeps d MonadState.get := fun _ _ _ _ _ e => by cases e; exact .same rfl rfl rfl
theorem read : Keeps d MonadReader.read := fun _ _ _ _ _ e => by cases e; exact .same rfl rfl rfl
theorem fail : Keeps d (failure : M α) := fun _ _ _ _ _ e => by cases e

theorem ite {p : Prop} [Decidable p] {x y : M α} (hx : Keeps d x) (hy : Keeps d y) : Keeps d (if p then x else y) := by split <;> assumption

theorem setFlags (f : Cpu.Flags) : Keeps d (Cpu.setFlags f) := modify fun _ _ => .same rfl rfl rfl
theorem putReg {r : Cpu.Reg} (h : r ≠ 4) (v : Word) : Keeps d (Cpu.putReg r v) := modify fun _ _ => .same (if_neg (Ne.symm h)) rfl rfl
theorem setReg {w : Nat} {r : Cpu.Reg} (h : r ≠ 4) (v : BitVec w) : Keeps d (Cpu.setReg r v) := bind get fun _ => putReg h _

theorem access (b : Bool) (a : Word) (n : Nat) : Keeps d (Cpu.access b a n) := bind read fun _ => bind get fun _ => ite fail (pure _)
theorem load (w : Nat) (a : Word) : Keeps d (Cpu.load w a) := bind (access _ _ _) fun _ => bind read fun _ => bind get fun _ => pure _
theorem getReg (w : Nat) (r : Cpu.Reg) : Keeps d (Cpu.getReg w r) := bind get fun _ => pure _
theorem loc (w : Nat) (l : Cpu.Loc) : Keeps d (l.read w) := by cases l <;> refine bind get fun _ => ?_ <;> first | exact pure _ | exact load _ _
theorem src (w : Nat) (o : Cpu.Src) : Keeps d (o.read w) := by cases o; exact loc _ _; exact pure _
end Keeps

def okLoc (d w : Nat) : Cpu.Loc → Bool
  | .reg r | .high r => r ≠ 4
  | .mem a => decide (w / 8 ≤ 8) && (a.short || match a with
    | ⟨.reg 4, none, c, false⟩ => decide (0 ≤ c.toInt ∧ c.toInt + (w / 8 : Nat) ≤ d)
    | _ => false)

theorem toNat_addInt (r k : Word) (h0 : 0 ≤ (r.toNat : Int) + k.toInt) (h1 : (r.toNat : Int) + k.toInt < 2 ^ 64) : ((r + k).toNat : Int) = r.toNat + k.toInt := by
  have := BitVec.toInt_eq_toNat_cond k; have := k.isLt
  rw [BitVec.toNat_add]; split at * <;> omega

theorem toNat_subInt (r k : Word) (h0 : 0 ≤ (r.toNat : Int) - k.toInt) (h1 : (r.toNat : Int) - k.toInt < 2 ^ 64) : ((r - k).toNat : Int) = r.toNat - k.toInt := by
  have := BitVec.toInt_eq_toNat_cond k; have := k.isLt; have := r.isLt
  rw [BitVec.toNat_sub]; split at * <;> omega

theorem Keeps.write {d w : Nat} {l : Cpu.Loc} (h : okLoc d w l = true) (v : BitVec w) : Keeps d (l.write v) := by
  cases l with
  | reg r => exact .setReg (of_decide_eq_true h) v
  | high r => exact .bind .get fun _ => .putReg (of_decide_eq_true h) _
  | mem a =>
    refine fun W s u t hr e => (?_ : Yields _ W s fun _ t => Kept d s t) u t e
    refine .bind (.get (.bind (.any_access (.modify ?_))))
    simp only [okLoc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨rfl, rfl, fun b h => ?_, fun b lo out => if_neg fun hb => ?_⟩
    · dsimp only; split; exact (Option.isSome_map ..).trans h; exact h
    · rcases h with ⟨hw, h | h⟩
      · have : (a.at s).toNat < 2 ^ 32 := by
          unfold Cpu.Addr.at; dsimp only; rw [if_pos h, BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (BitVec.isLt _)
        rw [BitVec.toNat_sub] at hb
        simp only [lowEnd] at lo
        omega
      · split at h
        · next c =>
          have h := of_decide_eq_true h
          have ha : Cpu.Addr.at ⟨.reg 4, none, c, false⟩ s = s.reg 4 + c := by
            show s.reg 4 + 0 + c = _; rw [show (0 : Word) = 0#64 from rfl, BitVec.add_zero]
          have := toNat_addInt (s.reg 4) c (by omega) (by omega)
          rw [ha, BitVec.toNat_sub] at hb
          omega
        · cases h

/-- Instructions that keep `rsp` and `pc`. -/
def okOp (d : Nat) : Instr → Bool
  | .mov w l _ | .unary _ w l | .shift _ w l _ => okLoc d w l
  | .alu op w l _ => decide (op = .cmp ∨ op = .test) || okLoc d w l
  | .set _ l => okLoc d 8 l
  | .extend _ _ _ r _ | .shiftx _ _ r _ _ | .imul _ r _ _ | .lea _ r _ | .cmov _ _ r _ | .tzcnt _ r _ | .popcnt _ r _ => r ≠ 4
  | .mul .. | .bt .. | .nop | .ud2 => true
  | _ => false

theorem ok_keeps {d : Nat} {i : Instr} (h : okOp d i = true) : Keeps d i.run := by
  unfold Instr.run
  refine .bind .get fun _ => .bind .read fun _ => ?_
  cases i <;> first | cases h; done | skip
  all_goals
    simp only [okOp, Bool.or_eq_true, decide_eq_true_eq] at h
    repeat' first
      | with_reducible exact .get
      | with_reducible exact .read
      | with_reducible exact .fail
      | with_reducible exact .pure _
      | with_reducible exact .src _ _
      | with_reducible exact .loc _ _
      | with_reducible exact .getReg _ _
      | with_reducible exact .setFlags _
      | with_reducible exact .write h _
      | (rename_i hn; exact .write (h.resolve_left (by simpa using hn)) _)
      | with_reducible exact .setReg h _
      | with_reducible exact .setReg (by decide) _
      | with_reducible refine .bind ?_ fun _ => ?_
      | dsimp only
      | split

end Soulgem.X86
