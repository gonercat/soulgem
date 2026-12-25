import Soulgem.Image.Steps
import Soulgem.Image.Bytes

namespace Soulgem.C
open X86 X86.Ops

def expect (off : Nat → Nat) (i : Nat) : Item → Fetched
  | none => .syscall
  | some c => .op (c.dec (off (i + 1) - off i) (.ofInt (match c.to with | some t => (off t : Int) - off (i + 1) | none => 0)))

def steps (len : Nat) (off : Nat → Nat) (i : Nat) (c : Item) : Bool :=
  decide (off i < off (i + 1) ∧ off (i + 1) ≤ len) && match c with
    | none => decide (off (i + 1) = off i + 2)
    | some c => match c.to with | some t => decide (off t ≤ len) | none => true

structure Listed (N len : Nat) (off : Nat → Nat) (j : Nat) (l : List Item) : Prop where
  bytes : each (fun i _ => read N len off i) j l = each (fun i c => some (expect off i c)) j l
  steps : (each (steps len off) j l).all id = true

variable {M : Im} {N len j : Nat} {l : List Item}

theorem Listed.items (h : Listed N len M.off j l) (hX : M.img = bytesOf N len) (hl : len ≤ 2 ^ 46) : M.Items j l := by
  intro k it hk
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
  clear hk
  have hk := hk'
  have h1 : read N len M.off (j + k) = some (expect M.off (j + k) l[k]) := by
    have := congrArg (·[k]?) h.bytes
    simpa only [each_get _ _ _ _ hk, Option.some.injEq] using this
  have h2 := List.all_eq_true.mp h.steps _ (List.mem_of_getElem? (each_get _ _ _ _ hk))
  simp only [C.steps, id, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨h3, h4⟩, h5⟩ := h2
  simp only [X86.Ops.read, force_eq] at h1
  have hh := ((holds_bytes N len).cut (show M.off (j + k) ≤ len by omega)).2
  rw [Nat.zero_add] at hh
  have hf := readAt_fetch (c := bytesOf N len) (e := M.e) (by rw [length_bytesOf]; exact hl) (M.off (j + k)) _
    (show readAt _ _ = some (expect M.off (j + k) l[k]) by
      rw [readAt, ite_eq_left (by rw [length_bytesOf]; omega)]; exact hh.decodeK h1)
  rw [← hX] at hf
  generalize l[k] = it at hf h5
  cases it with
  | none =>
    simp only [decide_eq_true_eq] at h5
    refine ⟨hf, ?_⟩
    show M.e.addr _ + .ofNat 2 = M.e.addr _
    rw [addr_len, h5]
  | some c =>
    intro R gs rs out d
    refine ⟨_, _, hf, ?_, fun t ht => ?_⟩
    · show M.e.addr _ + _ = M.e.addr _
      rw [addr_len, show M.off (j + k) + (M.off (j + k + 1) - M.off (j + k)) = M.off (j + k + 1) by omega]
    · simp only [ht, decide_eq_true_eq] at h5 ⊢
      have hz : (Int64.ofInt ((M.off t : Int) - M.off (j + k + 1))).toInt = (M.off t : Int) - M.off (j + k + 1) :=
        Int64.toInt_ofInt_of_le (by omega) (by omega)
      show M.e.addr (M.off (j + k + 1)) + _ = M.e.addr (M.off t)
      rw [addr_add _ _ _ (by rw [hz]; omega), hz]
      congr 1; omega

theorem Im.Items.part {k : Nat} {l' : List Item} (h : M.Items j l) (e : (l.drop k).take l'.length = l') : M.Items (j + k) l' := by
  intro i it hi
  have hl := (List.getElem?_eq_some_iff.mp hi).1
  have := h (k + i) it (by rw [← hi, ← e, List.getElem?_take_of_lt hl, List.getElem?_drop])
  rwa [← Nat.add_assoc] at this

theorem bytes_at {o : Nat} {bs : Bytes} (h : o + bs.length ≤ len) (hb : bytesK (N >>> (8 * o)) bs.length = bs) : ∃ rest, (bytesOf N len).drop o = bs ++ rest := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨bytesOf (N >>> (8 * o) >>> (8 * bs.length)) a, ?_⟩
  rw [Nat.add_assoc, bytesOf_add N o, List.drop_append_of_le_length (Nat.le_of_eq (length_bytesOf N o).symm),
    List.drop_eq_nil_of_le (Nat.le_of_eq (length_bytesOf N o)), List.nil_append, bytesOf_add, ← bytesK_eq _ bs.length, hb]

theorem region_start {e : Elf} {F : Nat → Option Fetched} {T : Blocks} {entries : List Nat} {stop : Int64} (h : isolated F T entries = true) {o : Nat} (ho : T.at o 0 = true) :
    (region e F T entries stop).V (e.addr o) 0 := by
  unfold Blocks.at at ho
  split at ho
  · next d' n hf => obtain rfl := Nat.eq_of_beq_eq_true ho; exact ⟨o, n, rfl, Blocks.all_find h hf⟩
  · cases ho

end Soulgem.C
