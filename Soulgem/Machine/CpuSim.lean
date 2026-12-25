import Soulgem.Machine.Linux
import Kraken.X64.Registers

set_option autoImplicit true

/-! The states of `Soulgem/Machine/Cpu.lean` and Kraken's: Kraken allows what an operation here does. -/

namespace Soulgem.X86
open Std

def toFlags (s : StatusFlags) : Cpu.Flags := ⟨s.cf, s.zf, s.sf, s.of⟩

def abs (m : MachineData) (pc : Cpu.Word) : Cpu.State where
  reg r := m.regs.get64 (reg64 r)
  flags := toFlags m.status
  mem a := m.dmem[a]?
  pc := pc

section
variable (e : Elf) (g : List Range)

def Fits (W : Cpu.World) : Prop := ∀ write a, W.deny write a = true ↔ (∃ r ∈ g, r.Has a) ∨ write = true ∧ e.text.Has a

def Sim (W : Cpu.World) (m : MachineData) (pc : Cpu.Word) {α : Type} (x : Cpu.M α) (E : (α → MachineData → Effects) → Effects) : Prop :=
  match x W (abs m pc) with
  | none => ∀ ret, May e g (E ret) .fault
  | some (v, s) => ∃ m', s = abs m' pc ∧ ∀ ret o, May e g (ret v m') o → May e g (E ret) o

def Reads (W : Cpu.World) (m : MachineData) (pc : Cpu.Word) {α : Type} (x : Cpu.M α) (E : (α → MachineData → Effects) → Effects) : Prop :=
  match x W (abs m pc) with
  | none => ∀ ret, May e g (E ret) .fault
  | some (v, s) => s = abs m pc ∧ ∀ ret o, May e g (ret v m) o → May e g (E ret) o

def Follows (W : Cpu.World) (m : MachineData) (pc : Cpu.Word) (x : Cpu.M Unit) (E : Effects) : Prop :=
  match x W (abs m pc) with
  | none => May e g E .fault
  | some (_, s) => ∃ m' pc', s = abs m' pc'.toBitVec ∧ May e g E (.next ⟨m', pc'⟩)
end

variable {e : Elf} {g : List Range} {W : Cpu.World} {m : MachineData} {pc : Cpu.Word}

theorem Sim.of_eq {α} {x : Cpu.M α} {v : α} {m' : MachineData} (h : x W (abs m pc) = some (v, abs m' pc)) :
    Sim e g W m pc x (fun ret => ret v m') := by
  unfold Sim; rw [h]; exact ⟨m', rfl, fun _ _ h => h⟩

theorem Sim.congr {α} {x y : Cpu.M α} {E E' : (α → MachineData → Effects) → Effects}
    (h : Sim e g W m pc y E) (hx : x W (abs m pc) = y W (abs m pc)) (hE : E' = E) : Sim e g W m pc x E' := by
  subst hE; unfold Sim at h ⊢; rw [hx]; exact h

theorem Follows.congr {x y : Cpu.M Unit} {E : Effects} (h : Follows e g W m pc y E) (hx : x W (abs m pc) = y W (abs m pc)) : Follows e g W m pc x E := by
  unfold Follows at h ⊢; rw [hx]; exact h

theorem bind_eq {α β} (x : Cpu.M α) (f : α → Cpu.M β) (s : Cpu.State) : (x >>= f) W s = (x W s).bind fun r => f r.1 W r.2 := rfl

theorem Reads.of_eq {α} {x : Cpu.M α} {v : α} (h : x W (abs m pc) = some (v, abs m pc)) : Reads e g W m pc x (fun ret => ret v m) := by
  unfold Reads; rw [h]; exact ⟨rfl, fun _ _ h => h⟩

theorem Reads.congr {α} {x y : Cpu.M α} {E E' : (α → MachineData → Effects) → Effects}
    (h : Reads e g W m pc y E) (hx : x W (abs m pc) = y W (abs m pc)) (hE : E' = E) : Reads e g W m pc x E' := by
  subst hE; unfold Reads at h ⊢; rw [hx]; exact h

theorem Reads.keeps {α} {x : Cpu.M α} {E} (h : Reads e g W m pc x E) :
    x W (abs m pc) = none ∨ ∃ v, x W (abs m pc) = some (v, abs m pc) := by
  unfold Reads at h
  cases hx : x W (abs m pc) with
  | none => exact .inl rfl
  | some r => rw [hx] at h; exact .inr ⟨r.1, by rw [← h.1]⟩

theorem Reads.ends {α} {x : Cpu.M α} {f : α → Cpu.M Unit} {E} {F : α → MachineData → Effects}
    (hx : Reads e g W m pc x E) (hf : ∀ v, Follows e g W m pc (f v) (F v m)) : Follows e g W m pc (x >>= f) (E F) := by
  unfold Reads at hx
  unfold Follows
  rw [bind_eq]
  cases h : x W (abs m pc) with
  | none => rw [h] at hx; exact hx _
  | some r =>
    obtain ⟨v, s⟩ := r
    rw [h] at hx
    obtain ⟨rfl, hm⟩ := hx
    have hf := hf v
    unfold Follows at hf
    simp only [Option.bind]
    split
    · next h' => rw [h'] at hf; exact hm _ _ hf
    · next h' => rw [h'] at hf; obtain ⟨m'', pc', h1, h2⟩ := hf; exact ⟨m'', pc', h1, hm _ _ h2⟩

theorem swap {α β γ : Type} {x : Cpu.M α} {y : Cpu.M β} {E F} (hx : Reads e g W m pc x E) (hy : Reads e g W m pc y F) (f : α → β → Cpu.M γ) :
    (y >>= fun b => x >>= fun a => f a b) W (abs m pc) = (x >>= fun a => y >>= fun b => f a b) W (abs m pc) := by
  simp only [bind_eq]
  rcases hx.keeps with h | ⟨a, h⟩ <;> rcases hy.keeps with h' | ⟨b, h'⟩ <;> simp only [h, h', Option.bind]

theorem Follows.step {α} {x : Cpu.M α} {f : α → Cpu.M Unit} {v : α} {m' : MachineData} {E : Effects} (h : x W (abs m pc) = some (v, abs m' pc))
    (hf : Follows e g W m' pc (f v) E) : Follows e g W m pc (x >>= f) E := by
  unfold Follows at hf ⊢
  rw [bind_eq, h]; exact hf

theorem Follows.done {x : Cpu.M Unit} {m' : MachineData} {pc : Int64} (h : x W (abs m pc.toBitVec) = some ((), abs m' pc.toBitVec)) :
    Follows e g W m pc.toBitVec x (.done ⟨m', pc⟩) := by
  unfold Follows; rw [h]; exact ⟨m', pc, rfl, rfl⟩

theorem Follows.jump {a : Int64} : Follows e g W m pc (Cpu.jumpTo a.toBitVec) (.done ⟨m, a⟩) := ⟨m, a, rfl, rfl⟩

theorem Sim.ends {α} {x : Cpu.M α} {f : α → Cpu.M Unit} {E} {F : α → MachineData → Effects}
    (hx : Sim e g W m pc x E) (hf : ∀ v m', Follows e g W m' pc (f v) (F v m')) : Follows e g W m pc (x >>= f) (E F) := by
  unfold Sim at hx
  unfold Follows
  rw [bind_eq]
  cases h : x W (abs m pc) with
  | none => rw [h] at hx; exact hx _
  | some r =>
    obtain ⟨v, s⟩ := r
    rw [h] at hx
    obtain ⟨m', rfl, hm⟩ := hx
    have hf := hf v m'
    unfold Follows at hf
    simp only [Option.bind]
    split
    · next h' => rw [h'] at hf; exact hm _ _ hf
    · next h' => rw [h'] at hf; obtain ⟨m'', pc', h1, h2⟩ := hf; exact ⟨m'', pc', h1, hm _ _ h2⟩

theorem Sim.last {x : Cpu.M Unit} {E} {pc : Int64} (hx : Sim e g W m pc.toBitVec x E) :
    Follows e g W m pc.toBitVec x (E fun _ s => .done ⟨s, pc⟩) := by
  unfold Sim at hx
  unfold Follows
  split
  · next h => rw [h] at hx; exact hx _
  · next h => rw [h] at hx; obtain ⟨m', h1, h2⟩ := hx; exact ⟨m', pc, h1, h2 _ _ rfl⟩

theorem Follows.undefined {α : Type} [NondetSupportingType α] {x : Cpu.M Unit} {ret : α → Effects} (v : α) (h : Follows e g W m pc x (ret v)) :
    Follows e g W m pc x (.undefined ret) := by
  unfold Follows at h ⊢
  split
  · next h' => rw [h'] at h; exact ⟨v, h⟩
  · next h' => rw [h'] at h; obtain ⟨m', pc', h1, h2⟩ := h; exact ⟨m', pc', h1, v, h2⟩

theorem Follows.opt {α : Type} [NondetSupportingType α] {x : Cpu.M Unit} {ret : α → Effects} {c : Prop} [Decidable c] {v u : α}
    (h : Follows e g W m pc x (ret (if c then v else u))) : Follows e g W m pc x (if c then ret v else .undefined ret) := by
  split
  · next hc => rwa [ite_eq_left hc] at h
  · next hc => rw [ite_eq_right hc] at h; exact .undefined _ h

theorem Follows.fault {x : Cpu.M Unit} {a n} (h : x W (abs m pc) = none) : Follows e g W m pc x (.gp_unaligned a n) := by
  unfold Follows; rw [h]; rfl

theorem plus_sub (a b : Addr) : a.plus (b - a).toNat = b := by
  rw [BitVec.plus, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem sub_plus (a : Addr) {i : Nat} (h : i < 2 ^ 64) : (a.plus i - a).toNat = i := by
  rw [BitVec.plus, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem in_range (a b : Addr) (n : Nat) (hn : n ≤ 2 ^ 64) : (∃ i < n, b = a.plus i) ↔ (b - a).toNat < n := by
  constructor
  · rintro ⟨i, hi, rfl⟩; rwa [sub_plus a (by omega)]
  · intro h; exact ⟨_, h, (plus_sub a b).symm⟩

theorem ofBytes_eq (l : List UInt8) : Int.ofBytes l = (Cpu.le l : Int) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [Int.ofBytes_cons, ih, Cpu.le]; omega

theorem everySome_eq {l : List (Option UInt8)} (h : ∀ x ∈ l, x.isSome) : l.everySome = some (l.map (·.getD 0)) := by
  have : l = (l.map (·.getD 0)).map some := by
    rw [List.map_map]
    refine (List.map_id' l).symm.trans (List.map_congr_left fun x hx => ?_)
    obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 (h x hx); rfl
  exact (congrArg _ this).trans (List.everySome_map_some _)

theorem everySome_none {l : List (Option UInt8)} (h : none ∈ l) : l.everySome = none := by
  rw [List.everySome]
  induction l with
  | nil => cases h
  | cons x l ih =>
    cases x with
    | none => rfl
    | some v =>
      have : none ∈ l := by simpa using h
      simp only [List.mapM_cons, id]
      rw [show List.mapM id l = none from ih this]; rfl

theorem toBytes_get (n : Nat) (v : Int) (i : Nat) (h : i < n) :
    (Int.toBytes n v)[i]? = some (UInt8.ofNat (v / 256 ^ i % 256).toNat) := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Int.toBytes, Int.take]
    | succ i =>
      simp only [Int.toBytes, List.getElem?_cons_succ]
      rw [ih _ _ (by omega), Int.ediv_ediv_of_nonneg (by omega), Int.pow_succ, Int.mul_comm 256]

theorem byte_of {w : Nat} (v : BitVec w) (i : Nat) (h : 8 * i + 8 ≤ w) :
    UInt8.ofNat (v.toInt / 256 ^ i % 256).toNat = ⟨(v >>> (8 * i)).setWidth 8⟩ := by
  apply UInt8.toBitVec_inj.1
  apply BitVec.eq_of_toNat_eq
  have hp : (256 : Int) ^ i = 2 ^ (8 * i) := by rw [Int.pow_mul]; rfl
  have key : (v.toInt / 256 ^ i % 256).toNat = v.toNat / 2 ^ (8 * i) % 256 := by
    have pos : (0 : Int) < 2 ^ (8 * i) := Int.pow_pos (by decide)
    have e : v.toInt / 2 ^ (8 * i) % 256 = (v.toNat : Int) / 2 ^ (8 * i) % 256 := by
      rw [BitVec.toInt_eq_toNat_cond]
      split
      · rfl
      · have h2 : ((2 ^ w : Nat) : Int) = 2 ^ (8 * i) * (256 * 2 ^ (w - 8 * i - 8)) := by
          rw [Int.natCast_pow, show (256 : Int) = 2 ^ 8 from rfl, ← Int.pow_add, ← Int.pow_add,
            show 8 * i + (8 + (w - 8 * i - 8)) = w from by omega]; rfl
        rw [h2, show (v.toNat : Int) - 2 ^ (8 * i) * (256 * 2 ^ (w - 8 * i - 8))
            = v.toNat + 2 ^ (8 * i) * (-(256 * 2 ^ (w - 8 * i - 8))) from by rw [Int.mul_neg]; rfl,
          Int.add_mul_ediv_left _ _ (Int.ne_of_gt pos), ← Int.mul_neg, Int.add_mul_emod_self_left]
    rw [hp, e, show (2 : Int) ^ (8 * i) = ((2 ^ (8 * i) : Nat) : Int) from (Int.natCast_pow 2 _).symm]
    exact Int.toNat_natCast (v.toNat / 2 ^ (8 * i) % 256)
  simp [key, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]

theorem storeInt_get {w : Width} (m : DataMem) (a b : Addr) (v : w.type) :
    (m.storeInt a w.bytes v.toInt)[b]? =
      if (b - a).toNat < w.bytes then some ⟨(v >>> (8 * (b - a).toNat)).setWidth 8⟩ else m[b]? := by
  have hw : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
  have h8 : 8 * w.bytes = w.bits := by cases w <;> rfl
  rw [Mem.storeInt, Mem.storeBytes, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
    get?_At _ _ _ (by rw [Int.toBytes_length]; exact hw)]
  split
  · next h => rw [toBytes_get _ _ _ h, byte_of _ _ (by omega)]; rfl
  · next h => rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)]; rfl

theorem fits_faults (hW : Fits e g W) (write : Bool) (a : Addr) (n : Nat) :
    (∃ i < n, W.deny write (a + .ofNat 64 i) = true) ↔ Faults e g write a n :=
  exists_congr fun i => and_congr_right fun _ => hW write _

theorem access_eq (hW : Fits e g W) (write : Bool) (a : Addr) (n : Nat) (s : Cpu.State) :
    (Faults e g write a n ∧ Cpu.access write a n W s = none) ∨
    (¬ Faults e g write a n ∧ (∃ i < n, s.mem (a + .ofNat 64 i) = none) ∧ Cpu.access write a n W s = none) ∨
    (¬ Faults e g write a n ∧ Cpu.access write a n W s = some ((), s)) := by
  rw [← fits_faults hW]
  by_cases h : ((List.range n).any fun i =>
      let b := a + .ofNat 64 i
      W.deny write b || (s.mem b).isNone && W.fault) = true
  · have hn : Cpu.access write a n W s = none := by
      simp only [Cpu.access, Bind.bind, ReaderT.bind, StateT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, get, getThe,
        MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, Pure.pure, StateT.pure, Option.bind]
      rw [ite_eq_left h]; rfl
    by_cases hd : ∃ i < n, W.deny write (a + .ofNat 64 i) = true
    · exact .inl ⟨hd, hn⟩
    · refine .inr (.inl ⟨hd, ?_, hn⟩)
      obtain ⟨i, hi, hb⟩ := List.any_eq_true.1 h
      rw [List.mem_range] at hi
      simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hb
      exact ⟨i, hi, hb.elim (fun h => absurd ⟨i, hi, h⟩ hd) (·.1)⟩
  · refine .inr (.inr ⟨?_, ?_⟩)
    · rintro ⟨i, hi, hd⟩
      exact h (List.any_eq_true.2 ⟨i, List.mem_range.2 hi, by simp [hd]⟩)
    · simp only [Cpu.access, Bind.bind, ReaderT.bind, StateT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, get, getThe,
        MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, Pure.pure, StateT.pure, Option.bind]
      rw [ite_eq_right h]; rfl

theorem loadInt_none {n : Nat} {a : Addr} (h : ∃ i < n, m.dmem[a + .ofNat 64 i]? = none) : m.dmem.loadInt a n = none := by
  obtain ⟨i, hi, hn⟩ := h
  rw [Mem.loadInt, Mem.loadBytes, everySome_none (List.mem_map.2 ⟨i, List.mem_range.2 hi, by simpa using hn⟩)]; rfl

theorem loadInt_some {n : Nat} {a : Addr} (h : ¬ ∃ i < n, m.dmem[a + .ofNat 64 i]? = none) (d : Addr → UInt8) :
    m.dmem.loadInt a n = some (Cpu.le ((List.range n).map fun i => (m.dmem[a + .ofNat 64 i]?).getD (d (a + .ofNat 64 i))) : Int) := by
  have hs : ∀ i < n, (m.dmem[a + .ofNat 64 i]?).isSome := fun i hi => Option.isSome_iff_ne_none.2 fun hn => h ⟨i, hi, hn⟩
  rw [Mem.loadInt, Mem.loadBytes, everySome_eq (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    simpa using hs i (List.mem_range.1 hi)), Option.map_some, ofBytes_eq, List.map_map]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs i (List.mem_range.1 hi))
  simp [hv]

theorem bits_div (w : Width) : w.bits / 8 = w.bytes := by cases w <;> rfl

theorem sim_load (hW : Fits e g W) (w : Width) (a : Addr) :
    Reads e g W m pc (Cpu.load w.bits a) (fun ret => m.load a w ret) := by
  unfold Reads
  have he : Cpu.load w.bits a W (abs m pc) = (Cpu.access false a w.bytes W (abs m pc)).map fun r =>
      (.ofNat w.bits (Cpu.le ((List.range w.bytes).map fun i => (m.dmem[a + .ofNat 64 i]?).getD (W.byte (a + .ofNat 64 i)))), r.2) := by
    simp only [Cpu.load, bits_div, Bind.bind, ReaderT.bind, StateT.bind, Option.bind]
    rcases access_eq hW false a w.bytes (abs m pc) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
  rw [he]
  rcases access_eq hW false a w.bytes (abs m pc) with ⟨hf, h⟩ | ⟨hf, hu, h⟩ | ⟨hf, h⟩ <;> rw [h] <;> simp only [Option.map]
  · exact fun ret => .inl ⟨hf, rfl⟩
  · intro ret
    refine .inr ⟨hf, ?_⟩
    rw [loadInt_none hu]; exact .inl rfl
  · refine ⟨trivial, fun ret o ho => .inr ⟨hf, ?_⟩⟩
    by_cases hu : ∃ i < w.bytes, m.dmem[a + .ofNat 64 i]? = none
    · rw [loadInt_none hu]; exact .inr ⟨_, ho⟩
    · rw [loadInt_some hu W.byte]
      simpa [BitVec.ofInt_natCast] using ho

theorem abs_mem {m : MachineData} {mem : Addr → Option UInt8} {d : DataMem} (h : ∀ b, mem b = d[b]?) :
    { abs m pc with mem } = abs { m with dmem := d } pc := by
  simp only [abs, Cpu.State.mk.injEq, true_and, and_true]; exact funext h

theorem filter_get (d m : DataMem) (b : Addr) :
    (d.filter fun k _ => m.contains k)[b]? = if m[b]?.isSome then d[b]? else none := by
  simp only [ExtHashMap.getElem?_filter, ExtHashMap.isSome_getElem?_eq_contains, ExtHashMap.getKey_eq]
  cases hd : d[b]? <;> cases h : m.contains b <;> simp [hd]

theorem sim_store (hW : Fits e g W) {w : Width} (a : Addr) (v : w.type) :
    Sim e g W m pc (Cpu.store a v) (fun ret => m.store a v (ret ())) := by
  unfold Sim
  have h8 : w.bits / 8 = w.bytes := bits_div w
  have hw : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
  let mem (b : Addr) : Option UInt8 :=
    if (b - a).toNat < w.bytes then (m.dmem[b]?).map fun _ => ⟨(v >>> (8 * (b - a).toNat)).setWidth 8⟩ else m.dmem[b]?
  have he : Cpu.store a v W (abs m pc) = (Cpu.access true a w.bytes W (abs m pc)).map fun r => ((), { r.2 with mem }) := by
    simp only [Cpu.store, h8, Bind.bind, ReaderT.bind, StateT.bind, Option.bind]
    rcases access_eq hW true a w.bytes (abs m pc) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
  rw [he]
  rcases access_eq hW true a w.bytes (abs m pc) with ⟨hf, h⟩ | ⟨hf, hu, h⟩ | ⟨hf, h⟩ <;> rw [h] <;> simp only [Option.map]
  · exact fun ret => .inl ⟨hf, rfl⟩
  · intro ret
    refine .inr ⟨hf, ?_⟩
    rw [loadInt_none hu]; exact .inl rfl
  · by_cases hu : ∃ i < w.bytes, m.dmem[a + .ofNat 64 i]? = none
    · refine ⟨{ m with dmem := (m.dmem.storeInt a w.bytes v.toInt).filter fun k _ => m.dmem.contains k }, abs_mem fun b => ?_,
        fun ret o ho => .inr ⟨hf, ?_⟩⟩
      · rw [filter_get, storeInt_get]
        show mem b = _
        simp only [mem]
        cases hm : m.dmem[b]? <;> simp [hm]
      · rw [loadInt_none hu]
        refine .inr ⟨_, fun b => ?_, ho⟩
        rw [filter_get]
        simp only [in_range a b _ hw]
        cases hm : m.dmem[b]? with
        | none => simp
        | some x =>
          simp only [Option.isSome_some, and_true, ite_true]
          split
          · rfl
          · next hb => rw [storeInt_get, ite_eq_right hb, hm]
    · refine ⟨{ m with dmem := m.dmem.storeInt a w.bytes v.toInt }, abs_mem fun b => ?_, fun ret o ho => .inr ⟨hf, ?_⟩⟩
      · rw [storeInt_get]
        show mem b = _
        simp only [mem]
        split
        · next hb =>
          have : (m.dmem[b]?).isSome := Option.isSome_iff_ne_none.2 fun hn => hu ⟨_, hb, by
            rw [show a + BitVec.ofNat 64 (b - a).toNat = b from plus_sub a b]; exact hn⟩
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
          rw [hx]; rfl
        · rfl
      · rw [loadInt_some hu W.byte]; exact ho

end Soulgem.X86
