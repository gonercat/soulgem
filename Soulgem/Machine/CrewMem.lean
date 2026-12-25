import Soulgem.Machine.Wp

/-! The page of the program at `AREA`, and memory outside it. -/

namespace Soulgem.X86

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

abbrev Any : Int64 → Prop := fun _ => True

end Soulgem.X86

namespace Soulgem.X86.Crew

/-- Beyond every file (`Elf.length`) and beyond 4 GiB. -/
abbrev AREA : Addr := 0x400000000000#64

variable {m m' : DataMem} {c d : Nat} {w : Width} {v : w.type} {bs : Bytes} {e : Elf} {a : Addr}

theorem plus_plus (a : Addr) (i j : Nat) : (a.plus i).plus j = a.plus (i + j) := by
  simp only [BitVec.plus, BitVec.add_assoc, BitVec.ofNat_add]

def Cell (m : DataMem) (a : Addr) {w : Width} (v : w.type) : Prop := ∀ i < w.bytes, m[a.plus i]? = (Int.toBytes w.bytes v.toInt)[i]?

def Holds (m : DataMem) (a : Addr) (bs : Bytes) : Prop := ∀ i < bs.length, m[a.plus i]? = bs[i]?

theorem Cell.load (h : Cell m a v) : Mem.loadInt m a w.bytes = some (Int.ofBytes (Int.toBytes w.bytes v.toInt)) := by
  have hl : (Int.toBytes w.bytes v.toInt).length = w.bytes := Int.toBytes_length ..
  have := loadBytes_eq (m := m) (a := a) (bs := Int.toBytes w.bytes v.toInt) fun i hi => h i (hl ▸ hi)
  rw [hl] at this
  simp [Mem.loadInt, this]

theorem Cell.value (v : w.type) : BitVec.ofInt w.bits (Int.ofBytes (Int.toBytes w.bytes v.toInt)) = v :=
  BitVec.ofInt_ofBytes_toBytes w.bits w.bytes (by cases w <;> rfl) v

theorem wp_cell {g Q} {s : MachineData} {ret : w.type → MachineData → Effects} (h : Cell s.dmem a v) (hf : Q .fault)
    (hr : wp e g Q (ret v s)) : wp e g Q (s.load a w ret) :=
  wp_load h.load (fun _ => hf) (by rw [show BitVec.ofInt _ _ = v from Cell.value v]; exact hr)

theorem get_same {a : Addr} {bs : Bytes} {i : Nat} (hi : i < 2 ^ 64) (h : bs.length < 2 ^ 64) :
    (m.storeBytes a bs)[a.plus i]? = if i < bs.length then bs[i]? else m[a.plus i]? := by
  have : (a.plus i - a).toNat = i := by
    simp only [BitVec.plus, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [getElem?_storeBytes _ _ _ _ h, this]

theorem get_area (hc : c < 4096) (hd : d + bs.length ≤ 4096) :
    (m.storeBytes (AREA.plus d) bs)[AREA.plus c]? = if d ≤ c ∧ c < d + bs.length then bs[c - d]? else m[AREA.plus c]? := by
  rw [getElem?_storeBytes _ _ _ _ (by omega)]
  have : (AREA.plus c - AREA.plus d).toNat = if d ≤ c then c - d else 2 ^ 64 + c - d := by
    simp only [BitVec.plus, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; split <;> omega
  rw [this]
  by_cases h : d ≤ c
  · rw [ite_eq_left h]
    by_cases h' : c < d + bs.length
    · rw [ite_eq_left (by omega), ite_eq_left ⟨h, h'⟩]
    · rw [ite_eq_right (by omega), ite_eq_right fun x => h' x.2]
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right fun x => h x.1]

theorem Cell.off (h : Cell m (AREA.plus c) v) (hc : c + w.bytes ≤ 4096) (hd : d + bs.length ≤ 4096)
    (hcd : c + w.bytes ≤ d ∨ d + bs.length ≤ c) : Cell (m.storeBytes (AREA.plus d) bs) (AREA.plus c) v := fun i hi => by
  rw [← h i hi, plus_plus, get_area (by omega) hd, ite_eq_right (by omega)]

theorem Cell.same {x : Int} (hx : x = v.toInt) : Cell (m.storeBytes a (Int.toBytes w.bytes x)) a v := fun i hi => by
  have hl : (Int.toBytes w.bytes x).length = w.bytes := Int.toBytes_length ..
  have : w.bytes ≤ 8 := by cases w <;> decide
  rw [get_same (by omega) (by omega), ite_eq_left (by omega), hx]

def Out (a : Addr) : Prop := 4096 ≤ (a - AREA).toNat

def SameOut (m m' : DataMem) : Prop := ∀ a, Out a → m'[a]? = m[a]?

def SameIn (m m' : DataMem) : Prop := ∀ c < 4096, m'[AREA.plus c]? = m[AREA.plus c]?

theorem SameOut.store (hd : d + bs.length ≤ 4096) : SameOut m (m.storeBytes (AREA.plus d) bs) := fun a ha => by
  rw [getElem?_storeBytes _ _ _ _ (by omega), ite_eq_right]
  unfold Out at ha
  have h1 : (a - AREA.plus d).toNat = (2 ^ 64 + (a - AREA).toNat - d) % 2 ^ 64 := by
    simp only [BitVec.plus, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha ⊢
    omega
  have := (a - AREA).isLt
  rw [h1]
  omega

theorem SameOut.trans {m'' : DataMem} (h : SameOut m m') (h' : SameOut m' m'') : SameOut m m'' := fun a ha => (h' a ha).trans (h a ha)

theorem low_out {x i : Nat} (h : x + i < 2 ^ 46) : Out ((BitVec.ofNat 64 x).plus i) := by
  unfold Out
  simp only [BitVec.plus, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Cell.frame (h : Cell m (AREA.plus c) v) (hc : c + w.bytes ≤ 4096) (hs : SameIn m m') : Cell m' (AREA.plus c) v := fun i hi => by
  rw [← h i hi, plus_plus]; exact hs _ (by omega)

theorem inOut (h : c < 4096) : ¬ Out (AREA.plus c) := by
  unfold Out
  simp only [BitVec.plus, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def Page (m : DataMem) : Prop := ∀ c < 4096, m[AREA.plus c]?.isSome

theorem Page.store (h : Page m) (a : Addr) (bs : Bytes) : Page (m.storeBytes a bs) := fun c hc => isSome_storeBytes _ _ (h c hc)

theorem Page.frame (h : Page m) (hs : SameIn m m') : Page m' := fun c hc => by rw [hs c hc]; exact h c hc

theorem Page.known (h : Page m) {l : Nat} (hc : c + l ≤ 4096) : Known m (AREA.plus c) l := fun i hi => by
  rw [plus_plus]; exact h _ (by omega)

theorem Page.writable {img : Bytes} (h : Page m) (he : elf? img = some e) {l : Nat} (hc : c + l ≤ 4096) : Writable e m (AREA.plus c) l := by
  refine ⟨h.known hc, fun i hi ⟨j, hj, h⟩ => ?_⟩
  have ⟨h1, h2⟩ := Elf.length he
  have hj : j < e.size := hj
  rw [plus_plus] at h
  have h := congrArg BitVec.toNat h
  have h3 : (e.text.start.plus j).toNat = e.base.toNat + j := by
    show (e.base + BitVec.ofNat 64 j).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [h3] at h
  simp only [BitVec.plus, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

theorem wp_page {g Q} {s : MachineData} {v : w.type} {ret : MachineData → Effects} (h : Page s.dmem) (ha : a = AREA.plus c) (hc : c + w.bytes ≤ 4096)
    (hf : Q .fault) (hr : wp e g Q (ret { s with dmem := s.dmem.storeBytes (AREA.plus c) (Int.toBytes w.bytes v.toInt) })) : wp e g Q (s.store a v ret) := by
  subst ha
  exact wp_store (loadInt_isSome (h.known hc)) (fun _ => hf) hr

theorem wp_mono {g} {Q Q' : Outcome → Prop} {E : Effects} (h : wp e g Q E) (hq : ∀ o, Q o → Q' o) : wp e g Q' E :=
  wp_iff.mpr fun o ho => hq o (wp_iff.mp h o ho)

end Soulgem.X86.Crew

namespace Soulgem.X86
theorem area_nat {x : Nat} (hx : x < 4096) : (Crew.AREA.plus x).toNat = 2 ^ 46 + x := by
  simp only [Crew.AREA, BitVec.plus, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

end Soulgem.X86
