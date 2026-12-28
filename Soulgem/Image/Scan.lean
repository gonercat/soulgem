import Soulgem.Machine.Local
import Soulgem.Machine.Wp

/-! Bytes and instructions of the image, read from numbers. -/

namespace Soulgem.X86

open Cpu (Code Fetched fetch)

def Holds (c : Code) (off M m : Nat) : Prop := ∃ t, c.drop off = bytesOf M m ++ t ∧ off + m ≤ c.length

theorem Holds.cut {c off M m k} (h : Holds c off M m) (hk : k ≤ m) :
    Holds c off (M % 2 ^ (8 * k)) k ∧ Holds c (off + k) (M >>> (8 * k)) (m - k) := by
  obtain ⟨t, h, hl⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [bytesOf_add, List.append_assoc] at h
  refine ⟨⟨_, by rw [bytesOf_mod]; exact h, by omega⟩, t, ?_, by omega⟩
  rw [← List.drop_drop, h, List.drop_left' (length_bytesOf _ _), Nat.add_sub_cancel_left]

theorem Holds.decode {c off M m k f} (h : Holds c off M m) (hk : k ≤ m)
    (hd : Cpu.decode (bytesOf (M % 2 ^ (8 * k)) k) = some f) : Cpu.decode (c.drop off) = some f := by
  obtain ⟨t, h, -⟩ := (h.cut hk).1
  rw [h]; exact Cpu.decode_append hd

def readAt (c : Code) (off : Nat) : Option Fetched := if off < c.length then Cpu.decode (c.drop off) else none

def bytesK : Nat → Nat → Code
  | _, 0 => []
  | N, n + 1 => force (N % 256) fun b => force (N >>> 8) fun N => UInt8.ofNat b :: bytesK N n

theorem bytesK_eq (N n : Nat) : bytesK N n = bytesOf N n := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
    simp only [bytesK, bytesOf, force_eq, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    exact Nat.mod_mod _ _

def decodeK (M m : Nat) : Option Fetched :=
  match window M m 8 with
  | some f => some f
  | none => window M m 15
where window (M m k : Nat) : Option Fetched := force (min k m) fun k => Cpu.decode (bytesK (M % 2 ^ (8 * k)) k)

theorem Holds.decodeK {c off M m f} (h : Holds c off M m) (hd : Soulgem.X86.decodeK M m = some f) :
    Cpu.decode (c.drop off) = some f := by
  have w : ∀ {k f}, decodeK.window M m k = some f → Cpu.decode (c.drop off) = some f := by
    intro k f hk
    simp only [decodeK.window, force_eq, bytesK_eq] at hk
    exact h.decode (Nat.min_le_right ..) hk
  unfold Soulgem.X86.decodeK at hd
  split at hd
  · next f' hf => cases hd; exact w hf
  · exact w hd

theorem readAt_fetch {c : Code} {e : Elf} (hl : c.length ≤ 2 ^ 46) (off : Nat) (f : Fetched)
    (h : readAt c off = some f) : fetch c e (e.addr off) = some f := by
  unfold readAt at h
  split at h
  · next ho =>
    have : (e.addr off - e.base).toNat = off := sub_plus _ (by omega)
    simp only [fetch, this, ho, ite_eq_left]
    exact h
  · cases h

end Soulgem.X86
