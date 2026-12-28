import Soulgem.Machine.Wp

/-! The page of the program at `AREA`, and memory outside it. -/

set_option autoImplicit true

namespace Soulgem.X86

open Cpu (Mem Word)

theorem Elf.length {img : Bytes} {e : Elf} (h : elf? img = some e) : e.size = img.length ∧ e.base.toNat + img.length ≤ 2 ^ 46 := by
  unfold elf? at h
  dsimp only at h
  split at h
  · next hc =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc⟩ := hc
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    rw [BitVec.toNat_ofNat]
    omega
  · cases h

namespace Crew

/-- Beyond every file (`Elf.length`) and beyond 4 GiB. -/
abbrev AREA : Word := 0x400000000000#64

variable {m m' : Mem} {c d n v : Nat} {a : Word}

theorem area_nat (h : c < 4096) : (AREA.plus c).toNat = 2 ^ 46 + c := toNat_plus (a := AREA) (Nat.lt_trans (Nat.add_lt_add_left h _) (by decide))

def Out (a : Word) : Prop := 4096 ≤ (a - AREA).toNat

def SameOut (m m' : Mem) : Prop := ∀ a, Out a → m' a = m a

def SameIn (m m' : Mem) : Prop := ∀ c < 4096, m' (AREA.plus c) = m (AREA.plus c)

def Page (m : Mem) : Prop := ∀ c < 4096, (m (AREA.plus c)).isSome

theorem low_out (h : a.toNat < 2 ^ 46) : Out a := by
  unfold Out; rw [BitVec.toNat_sub]; show 4096 ≤ (2 ^ 64 - 2 ^ 46 + a.toNat) % 2 ^ 64; omega

theorem SameOut.poke (hd : d + n ≤ 4096) : SameOut m (poke m (AREA.plus d) n v) := fun a ha => if_neg fun h => by
  have e : a = AREA.plus (d + (a - AREA.plus d).toNat) := by rw [← plus_plus, plus_sub]
  unfold Out at ha
  rw [e, sub_plus _ (by omega)] at ha
  omega

theorem SameOut.fill {bs : Bytes} (h : bs.length ≤ 4096) : SameOut m (Cpu.fill m AREA bs) := fun _ ha => if_neg fun h' => Nat.not_lt.mpr (Nat.le_trans h ha) h'

end Soulgem.X86.Crew
