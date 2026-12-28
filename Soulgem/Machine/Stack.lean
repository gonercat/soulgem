import Soulgem.Machine.Wp

/-! The program's stack: `guardLen` inaccessible bytes below `bot`; the word at `top` is the last return address. -/

namespace Soulgem.X86
open Cpu (Mem Word)

@[irreducible] def lowEnd : Nat := 2 ^ 32 + 8

structure Stack where
  bot : Nat
  top : Nat

def guardLen : Nat := 4096 * 16

structure Stack.Ok (K : Stack) : Prop where
  low : lowEnd + guardLen ≤ K.bot
  high : K.top + 8 ≤ 2 ^ 47

def word (m : Mem) (r : Nat) (a : Word) : Prop := Has m (.ofNat 64 r) 8 a.toNat

theorem word.congr {m m' : Mem} {r : Nat} {a : Word} (hr : r + 8 < 2 ^ 64) (h : word m r a) (e : ∀ a : Word, r ≤ a.toNat → a.toNat < r + 8 → m' a = m a) : word m' r a :=
  Has.congr h fun i hi => by
    have : ((BitVec.ofNat 64 r).plus i).toNat = r + i := by rw [toNat_plus] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact e _ (by omega) (by omega)

theorem push_range {r : Word} (h : 8 ≤ r.toNat) : (r - 8#64).toNat = r.toNat - 8 := by
  have := r.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

end Soulgem.X86
