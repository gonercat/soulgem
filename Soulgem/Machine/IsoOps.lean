import Soulgem.Machine.Wp

set_option autoImplicit true

/-! Each store of unproved code is below 4 GiB (32-bit prefix) or in the current stack frame. -/

namespace Soulgem.X86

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

/-- Keeps `rsp` and known memory; writes only low memory and `[r, r + d)`. -/
structure Kept (r : BitVec 64) (d : Nat) (s s' : MachineData) : Prop where
  rsp : s'.regs.get64 .rsp = s.regs.get64 .rsp
  known : ∀ a : Addr, s.dmem[a]?.isSome → s'.dmem[a]?.isSome
  mem : ∀ a : Addr, lowEnd ≤ a.toNat → ¬ (r.toNat ≤ a.toNat ∧ a.toNat < r.toNat + d) → s'.dmem[a]? = s.dmem[a]?

theorem Kept.trans {r d s s' s''} (h : Kept r d s s') (h' : Kept r d s' s'') : Kept r d s s'' :=
  ⟨h'.rsp.trans h.rsp, fun a x => h'.known a (h.known a x), fun a x y => (h'.mem a x y).trans (h.mem a x y)⟩

theorem Kept.same {r d s s' s''} (h : Kept r d s s') (hr : s''.regs.get64 .rsp = s'.regs.get64 .rsp)
    (hm : s''.dmem = s'.dmem) : Kept r d s s'' :=
  ⟨hr.trans h.rsp, fun a x => hm ▸ h.known a x, fun a x y => hm ▸ h.mem a x y⟩

def notRsp {w : Width} (r : Reg w) : Bool := decide (r.base ≠ .rsp)

def okDst (asz : Width) (d : Nat) {w : Width} : RegOrMem w → Bool
  | .reg r => notRsp r
  | .mem a => decide (asz = .W32) || (decide (asz = .W64) && match a with
    | ⟨some (.reg .rsp), none, .int64 c⟩ => decide (0 ≤ c.toInt ∧ c.toInt + w.bytes ≤ d)
    | _ => false)

def okOp (asz : Width) (d : Nat) {w : Width} : Operation w → Bool
  | .mov a _ | .movsx a _ | .movzx a _ | .setcc _ a | .add a _ | .adc a _ | .inc a | .dec a | .neg a
  | .sub a _ | .sbb a _ | .and a _ | .not a | .or a _ | .xor a _ | .shl a _ | .shr a _ | .sar a _
  | .shld a _ _ | .shrd a _ _ | .rol a _ | .ror a _ | .rcl a _ | .rcr a _ | .imul (some a) _ _
  | .imul none a _ => okDst asz d a
  | .cmovcc _ r _ | .lea r _ | .adcx r _ | .adox r _ | .bswap r => notRsp r
  | .mulx a b _ => notRsp a && notRsp b
  | .cmp _ _ | .test _ _ | .mul _ | .imul1 _ | .nop _ | .nopalign _ _ => true
  | _ => false

theorem get64_set {w : Width} {r : Reg w} (h : notRsp r = true) (g : Reg64s) (v : w.type) :
    (g.set r v).get64 .rsp = g.get64 .rsp := by
  cases r with
  | low b w => cases b <;> first | (exact absurd rfl (of_decide_eq_true h)) | (cases w <;> rfl)
  | _ => rfl

theorem get64_set64_rsp (g : Reg64s) (v : BitVec 64) : (g.set64 .rsp v).get64 .rsp = v := by
  simp [Reg64s.set64, Reg64s.get64]

theorem toNat_plus {a : Addr} {i : Nat} (h : a.toNat + i < 2 ^ 64) : (a.plus i).toNat = a.toNat + i := by
  simp only [BitVec.plus, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

section
variable {e : Elf} {g : List Range} {Q : Outcome → Prop} {p : Std.Rco Int64} [Labels] [A : AddressSize]
variable (hf : Q .fault)
include hf

omit [Labels] A in
theorem wp_loadAny {s : MachineData} {a : Addr} {w : Width} {ret : w.type → MachineData → Effects}
    (h : ∀ v, wp e g Q (ret v s)) : wp e g Q (s.load a w ret) := by
  unfold MachineData.load
  refine ⟨fun _ => hf, fun _ => ?_⟩
  split
  · exact h _
  · exact ⟨hf, fun v => h v⟩

theorem wp_src {s : MachineData} {w : Width} {o : RegOrMem w} {ret : w.type → MachineData → Effects}
    (h : ∀ v, wp e g Q (ret v s)) : wp e g Q (o.interp s p ret) := by
  cases o with
  | reg r => exact h _
  | mem a => exact wp_loadAny hf h

theorem wp_opnd {s : MachineData} {w : Width} {o : Operand w} {ret : w.type → MachineData → Effects}
    (h : ∀ v, wp e g Q (ret v s)) : wp e g Q (o.interp s p ret) := by
  cases o with
  | regOrMem o => exact wp_src hf h
  | imm v => exact h _

omit [Labels] A in
theorem wp_storeAny {s : MachineData} {a : Addr} {w : Width} {v : w.type} {ret : MachineData → Effects}
    (h : ∀ m : DataMem, (∀ b : Addr, s.dmem[b]?.isSome → m[b]?.isSome) →
      (∀ b : Addr, (∀ i < w.bytes, b ≠ a.plus i) → m[b]? = s.dmem[b]?) → wp e g Q (ret { s with dmem := m })) :
    wp e g Q (s.store a v ret) := by
  unfold MachineData.store
  refine ⟨fun _ => hf, fun _ => ?_⟩
  have key : ∀ b : Addr, (∀ i < w.bytes, b ≠ a.plus i) →
      (s.dmem.storeInt a w.bytes v.toInt)[b]? = s.dmem[b]? := fun b hb => by
    simpa [Std.ExtHashMap.get?_eq_getElem?] using Mem.get?_storeInt_of_ne s.dmem a b w.bytes v.toInt hb
  have kn : ∀ b : Addr, s.dmem[b]?.isSome → (s.dmem.storeInt a w.bytes v.toInt)[b]?.isSome :=
    fun b hb => isSome_storeBytes _ _ hb
  split
  · exact h _ kn key
  · refine ⟨hf, fun m' hm => h m' (fun b hb => ?_) fun b hb => ?_⟩
    · rw [hm b]; split
      · exact kn b hb
      · exact hb
    · rw [hm b, ite_eq_right]
      rintro ⟨⟨i, hi, rfl⟩, _⟩
      exact hb i hi rfl

theorem wp_set {r : BitVec 64} {d : Nat} {s₀ s : MachineData} {w : Width} {o : RegOrMem w} {v : w.type}
    {ret : MachineData → Effects} (hr : r.toNat + d < 2 ^ 63) (h₀ : s₀.regs.get64 .rsp = r)
    (ho : okDst A.address_size d o = true) (hk : Kept r d s₀ s)
    (h : ∀ s', Kept r d s₀ s' → wp e g Q (ret s')) : wp e g Q (s.set o v p ret) := by
  cases o with
  | reg x => exact h _ (hk.same (get64_set ho _ _) rfl)
  | mem a =>
    refine wp_storeAny hf fun m kn hm => h _ (hk.trans ⟨rfl, kn, fun b lo out => hm b fun i hi => ?_⟩)
    rintro rfl
    have wb : w.bytes ≤ 8 := by cases w <;> decide
    simp only [okDst, Bool.or_eq_true, Bool.and_eq_true] at ho
    rcases ho with ho | ⟨ho, hc⟩
    · rcases A with ⟨asz⟩
      obtain rfl : asz = .W32 := of_decide_eq_true ho
      have lt := (AddrExpr.interp (address_size := ⟨.W32⟩) a s.regs p).isLt
      have : (BitVec.zeroExtend 64 (AddrExpr.interp (address_size := ⟨.W32⟩) a s.regs p)).toNat < 2 ^ 32 := by
        rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) lt
      rw [toNat_plus (by omega)] at lo
      simp only [lowEnd] at lo
      omega
    · rcases A with ⟨asz⟩
      obtain rfl : asz = .W64 := of_decide_eq_true ho
      split at hc
      · next c =>
        have hc := of_decide_eq_true hc
        rw [AddrExpr.interp_base, hk.rsp, h₀] at lo out
        have ht : (r + c.toBitVec).toNat = r.toNat + c.toInt.toNat := by
          have hz : c.toBitVec.toInt = c.toInt := rfl
          have := BitVec.toInt_eq_toNat_cond c.toBitVec
          rw [BitVec.toNat_add]
          have := c.toBitVec.isLt
          split at * <;> omega
        rw [toNat_plus (by omega), ht] at out
        omega
      · cases hc

omit [Labels] A hf in
theorem wp_undef {α : Type} [NondetSupportingType α] {ret : α → Effects} (h : ∀ v, wp e g Q (ret v)) :
    wp e g Q (Effects.undefined ret) := h

set_option hygiene false in
macro "go_ok" : tactic => `(tactic|
  repeat' first
    | exact h _ h0
    | exact h _ (h0.same rfl rfl)
    | exact h _ (h0.same (get64_set ho _ _) rfl)
    | exact h _ (h0.same ((get64_set ho.1 _ _).trans (get64_set ho.2 _ _)) rfl)
    | exact h _ (h0.same ((get64_set rfl _ _).trans (get64_set rfl _ _)) rfl)
    | exact h _ (h0.same (get64_set rfl _ _) rfl)
    | refine wp_src hf fun _ => ?_
    | refine wp_opnd hf fun _ => ?_
    | refine wp_set hf hr h₀ ho (h0.same rfl rfl) fun _ _ => ?_
    | refine wp_undef fun _ => ?_
    | (rename_i k _ _ _ _; exact h _ (Kept.same k rfl rfl))
    | exact h _ (Kept.same (by assumption) rfl rfl)
    | dsimp only [Reg.interp]
    | split)

set_option maxHeartbeats 1000000 in
theorem wp_ok {r : BitVec 64} {d : Nat} {s : MachineData} {w : Width} {o : Operation w}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hr : r.toNat + d < 2 ^ 63) (h₀ : s.regs.get64 .rsp = r) (ho : okOp A.address_size d o = true)
    (h : ∀ s', Kept r d s s' → wp e g Q (next s')) : wp e g Q (o.interp p s next jmp) := by
  have h0 : Kept r d s s := ⟨rfl, fun _ h => h, fun _ _ _ => rfl⟩
  cases o with
  | imul x a b =>
    cases x <;>
    (simp only [okOp] at ho
     unfold Operation.interp
     go_ok)
  | _ =>
    simp only [okOp, Bool.and_eq_true] at ho <;>
    first
    | (cases ho; done)
    | (unfold Operation.interp
       go_ok)
end

def okExtra : Extra → Bool
  | .bt .. | .ud2 => true
  | .andn d .. | .bzhi d .. | .shiftx _ d .. | .popcnt d _ => notRsp d
  | .tzcnt d _ => match d with | .low r w => notRsp (.low r w) | _ => false
  | _ => false

theorem wp_extra {e : Elf} {g : List Range} {Q : Outcome → Prop} {p : Std.Rco Int64} [Labels] (hf : Q .fault)
    {asz : Width} {x : Extra} {s : MachineData} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (ho : okExtra x = true)
    (h : ∀ s', s'.regs.get64 .rsp = s.regs.get64 .rsp → s'.dmem = s.dmem → wp e g Q (next s')) :
    wp e g Q ((Op.extra asz x).interp s p next jmp) := by
  let _ : AddressSize := ⟨asz⟩
  cases x with
  | ud2 => exact hf
  | bt a b =>
    simp only [Op.interp, Extra.interp, undefinedFlags, wp]
    refine wp_src hf fun _ => ?_
    refine wp_opnd hf fun _ => ?_
    exact fun _ => h _ rfl rfl
  | andn d a b =>
    simp only [Op.interp, Extra.interp, undefinedFlags, wp]
    refine wp_src hf fun _ => ?_
    exact fun _ => h _ (get64_set ho _ _) rfl
  | bzhi d a n =>
    simp only [Op.interp, Extra.interp, undefinedFlags, wp]
    refine wp_src hf fun _ => ?_
    exact fun _ => h _ (get64_set ho _ _) rfl
  | shiftx k d a n =>
    simp only [Op.interp, Extra.interp, wp]
    refine wp_src hf fun _ => ?_
    exact h _ (get64_set ho _ _) rfl
  | popcnt d a =>
    simp only [Op.interp, Extra.interp, undefinedFlags, wp]
    refine wp_src hf fun _ => ?_
    exact fun _ => h _ (get64_set ho _ _) rfl
  | tzcnt d a =>
    simp only [Op.interp, Extra.interp, undefinedFlags, undefinedValue, wp]
    refine wp_src hf fun _ => ?_
    intro f
    cases d with
    | low r w =>
      dsimp only
      split
      · exact fun _ => h _ (get64_set (w := .W64) (r := .low r .W64) ho _ _) rfl
      · exact h _ (get64_set (r := .low r _) ho _ _) rfl
    | _ => cases ho
  | _ => cases ho

end Soulgem.X86
