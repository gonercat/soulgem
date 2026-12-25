import Soulgem.Machine.CpuInstr

set_option autoImplicit true

/-! Registers, memory and instructions of `Soulgem/Machine/Cpu.lean` in the words of the proofs. -/

namespace Soulgem.X86

def own (s : MachineState) : Cpu.State := abs s.data s.pc.toBitVec

theorem reg_cases : ∀ r : Cpu.Reg, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13
    ∨ r = 14 ∨ r = 15 := by decide

theorem reg_onto (f : Cpu.Reg → Cpu.Word) : ∃ s : Reg64s, f = fun r : Cpu.Reg => s.get64 (reg64 r) := by
  refine ⟨{
    rax := .ofBitVec (f 0), rcx := .ofBitVec (f 1), rdx := .ofBitVec (f 2), rbx := .ofBitVec (f 3), rsp := .ofBitVec (f 4),
    rbp := .ofBitVec (f 5), rsi := .ofBitVec (f 6), rdi := .ofBitVec (f 7), r8 := .ofBitVec (f 8), r9 := .ofBitVec (f 9),
    r10 := .ofBitVec (f 10), r11 := .ofBitVec (f 11), r12 := .ofBitVec (f 12), r13 := .ofBitVec (f 13), r14 := .ofBitVec (f 14),
    r15 := .ofBitVec (f 15) }, funext fun r => ?_⟩
  rcases reg_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fill_eq (m : DataMem) (a : Addr) (bs : Bytes) (h : bs.length ≤ 2 ^ 64) :
    Cpu.fill (fun b => m[b]?) a bs = fun b => (m.storeBytes a bs)[b]? := by
  funext b
  rw [Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, get?_At _ _ _ h, Cpu.fill]
  split
  · next hb => rw [List.getElem?_eq_getElem hb]; rfl
  · next hb => rw [List.getElem?_eq_none (by omega)]; rfl

theorem bytes_known {m : DataMem} {a : Addr} {n : Nat} (h : Known m a n) :
    ∃ l, m.loadBytes a n = some l ∧ l.length = n ∧ ∀ i < n, m[a.plus i]? = l[i]? := by
  refine ⟨(List.range n).map fun i => (m[a.plus i]?).getD 0, ?_, by simp, fun i hi => ?_⟩
  · rw [Mem.loadBytes, everySome_eq, List.map_map]
    · rfl
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact h i (List.mem_range.1 hi)
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h i hi)
    simp [hi, hv]

theorem has_prefix {m : DataMem} {a : Addr} {n : Nat} {l bs : Bytes} (hl : l.length = n) (hm : ∀ i < n, m[a.plus i]? = l[i]?)
    (h : Cpu.Has (fun b => m[b]?) a bs) (hn : bs.length ≤ n) : bs = l.take bs.length := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < bs.length
  · rw [List.getElem?_take_of_lt hi, ← hm i (by omega)]; exact (h i hi).symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem has_load {m : DataMem} {a : Addr} {n : Nat} {bs : Bytes} (hk : Known m a n) (h : Cpu.Has (fun b => m[b]?) a bs) (hn : bs.length ≤ n) :
    m.loadBytes a bs.length = some bs := by
  obtain ⟨l, h1, h2, h3⟩ := bytes_known (n := bs.length) (fun i hi => hk i (by omega))
  rw [h1, has_prefix h2 h3 h (Nat.le_refl _), ← h2, List.take_length]

theorem toBytes_le (bs : Bytes) : Int.toBytes bs.length (Cpu.le bs) = bs := by
  rw [← ofBytes_eq]; exact Int.toBytes_ofBytes_all bs

theorem torn_has (a : Addr) : ¬ torn.Has a := fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)

theorem _root_.Soulgem.Cpu.Returns.trans_mem {s s' : Cpu.State} {a : Cpu.Word} {m m' : Cpu.Mem} (h : Cpu.Returns s s' a m) (hm : m = m') :
    Cpu.Returns s s' a m' := hm ▸ h

theorem resumes_ok {s : MachineState} {s' : Cpu.State} {a : Cpu.Word} {m : DataMem} (h : Cpu.Returns (own s) s' a fun b => m[b]?) (g : List Range) (rs : List ReadEv) (o : Bytes) :
    ∃ t, own t = s' ∧ Resumes ⟨s.data, s.pc, g, rs, o⟩ ⟨t.data, t.pc, g, rs, o⟩ a m := by
  obtain ⟨rcx, r11, f, rfl⟩ := h
  refine ⟨⟨{ regs := { s.data.regs with rax := .ofBitVec a, rcx := .ofBitVec rcx, r11 := .ofBitVec r11 }, zmms := s.data.zmms, status := status f, dmem := m },
    s.pc + 2⟩, ?_, _, _, _, _, rfl⟩
  simp only [own, abs, status, Cpu.State.mk.injEq, and_true, true_and]
  refine ⟨funext fun r => ?_, rfl, rfl⟩
  rcases reg_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem word_eq {x : UInt64} {w : BitVec 64} : (x.toBitVec = w) = (x = .ofBitVec w) :=
  propext ⟨fun h => UInt64.toBitVec_inj.1 h, fun h => h ▸ rfl⟩

theorem fits_64 {got rest : Bytes} {x : UInt64} (h : got.length + rest.length ≤ x.toNat) : (got ++ rest).length ≤ 2 ^ 64 := by
  rw [List.length_append]; exact Nat.le_trans h (Nat.le_of_lt x.toNat_lt)

section
variable {img : Bytes} {e : Elf}

theorem fetch_eq (s : MachineState) : fetch img e s.pc = match Cpu.fetch img e (own s).pc with
    | none => none | some .syscall => some .syscall | some (.op x n) => (back x n).map .op := by
  unfold fetch Cpu.fetch decode
  rw [show (own s).pc = s.pc.toBitVec from rfl]
  dsimp only
  split
  · split <;> next h => rw [h]
  · rfl

theorem fetch_syscall (s : MachineState) : fetch img e s.pc = some .syscall ↔ Cpu.fetch img e (own s).pc = some .syscall := by
  rw [fetch_eq]
  split
  · next h => rw [h]; simp
  · next h => rw [h]; simp
  · next h => rw [h]; cases back _ _ <;> simp

theorem loads_ok {c : Cpu.State} (he : elf? img = some e) (h : Cpu.Loads img e c) : ∃ p, Loads img e p ∧ own ⟨p.data, p.pc⟩ = c := by
  obtain ⟨reg, f, mem, pc⟩ := c
  obtain ⟨hm, hp⟩ := h
  dsimp only at hm hp
  subst hm hp
  obtain ⟨r, rfl⟩ := reg_onto reg
  refine ⟨⟨⟨r, {}, status f, img.At e.base⟩, .ofBitVec e.entry, [], [], []⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  simp only [own, abs, Cpu.State.mk.injEq, true_and]
  refine ⟨rfl, funext fun b => ?_, rfl⟩
  have hl : img.length ≤ 2 ^ 64 := by
    unfold elf? at he
    dsimp only at he
    split at he
    · next h => omega
    · cases he
  rw [get?_At _ _ _ hl, Cpu.fill]
  split
  · rfl
  · next h => exact List.getElem?_eq_none (by omega)

end

end Soulgem.X86
