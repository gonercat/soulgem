import Soulgem.Image.Steps
import Soulgem.Image.Bytes

namespace Soulgem.C
open X86 X86.Ops
open Cpu (Fetched)

def expect (off : Nat → Nat) (i : Nat) : Item → Fetched
  | none => .syscall
  | some c => .op (c.ins (.ofInt 64 (match c.to with | some t => (off t : Int) - off (i + 1) | none => 0))) (off (i + 1) - off i)

def steps (len : Nat) (off : Nat → Nat) (i : Nat) (c : Item) : Bool :=
  decide (off i < off (i + 1) ∧ off (i + 1) ≤ len) && match c with
    | none => decide (off (i + 1) = off i + 2)
    | some c => match c.to with | some t => decide (off t ≤ len) | none => true

variable {M : Im} {j : Nat} {l : List Item}

theorem Im.Items.part {k : Nat} {l' : List Item} (h : M.Items j l) (e : (l.drop k).take l'.length = l') : M.Items (j + k) l' := by
  intro i it hi
  have hl := (List.getElem?_eq_some_iff.mp hi).1
  have := h (k + i) it (by rw [← hi, ← e, List.getElem?_take_of_lt hl, List.getElem?_drop])
  rwa [← Nat.add_assoc] at this

theorem region_start {e : Elf} {F : Nat → Option Fetched} {T : Blocks} {entries : List Nat} {stop : Cpu.Word} (h : isolated F T entries = true) {o : Nat} (ho : T.at o 0 = true) :
    (region e F T entries stop).V (e.addr o) 0 := by
  unfold Blocks.at at ho
  split at ho
  · next d' n hf => obtain rfl := Nat.eq_of_beq_eq_true ho; exact ⟨o, n, rfl, Blocks.all_find h hf⟩
  · cases ho

end Soulgem.C
