import Soulgem.Machine.CpuSimExtra

set_option autoImplicit true

/-! Each instruction does only what Kraken allows for its translation. -/

namespace Soulgem.X86

variable {e : Elf} {g : List Range} {W : Cpu.World} {m : MachineData}
set_option linter.constructorNameAsVariable false

variable [labels : Labels] {p : Std.Rco Int64}

theorem extra_ok (hW : Fits e g W) {i : Cpu.Instr} {x : Extra} (hx : Back.extra i = some x) :
    Follows e g W m p.upper.toBitVec i.run (OpX p m x) := by
  revert hx
  unfold Back.extra
  split <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, false_implies]
  · rintro ⟨w, hw, b, hb, rfl⟩; cases width_eq hw; exact bt_ok hW hb
  · rintro ⟨w, hw, b, hb, h⟩
    obtain ⟨rfl, hv⟩ := wide_eq hw
    split at h <;> cases h
    · exact shiftx_ok hW _ _ (.inl ⟨rfl, rfl⟩) hv hb
    · exact shiftx_ok hW _ _ (.inr ⟨rfl, rfl⟩) hv hb
  · rintro ⟨w, hw, b, hb, rfl⟩; cases width_eq hw; exact tzcnt_ok hW hb
  · rintro ⟨w, hw, b, hb, rfl⟩; cases width_eq hw; exact popcnt_ok hW hb
  · rintro rfl; exact ud2_ok

omit labels in
theorem bits_inj : ∀ {w v : Width}, w.bits = v.bits → w = v := by intro w v; cases w <;> cases v <;> simp [Width.bits]

theorem operation_ok (hW : Fits e g W) {i : Cpu.Instr} {w : Width} {sh : Bool} {o : Operation w} (hw : Back.size i = w.bits)
    (hs : Back.short i = sh) (hl : ∀ c d, i = .jcc c d → ∀ l, labels.label l = p.upper + .ofBitVec d) (ho : Back.operation sh w i = some o) :
    Follows e g W m p.upper.toBitVec i.run (Op1 sh p m o) := by
  revert ho
  unfold Back.operation
  split <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, false_implies] <;>
    (try simp only [Back.size] at hw) <;> (try subst hw)
  · rintro ⟨a, ha, b, hb, rfl⟩; exact mov_ok hW ha hb
  · rintro ⟨f, hf, b, hb, rfl⟩; cases width_eq hf; exact extend_ok hW _ hb
  · rintro ⟨a, ha, b, hb, rfl⟩; exact alu_ok hW _ ha hb
  · rintro ⟨a, ha, rfl⟩; exact unary_ok hW _ ha
  · rintro ⟨a, ha, b, hb, rfl⟩; exact shift_ok hW _ ha hb
  · rintro ⟨a, ha, rfl⟩; exact mul_ok hW _ ha
  · next d r s =>
    intro h
    split at h
    · next hr =>
      subst hr
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨b, hb, rfl⟩ := h
      exact imul_ok hW (short := sh) (s := .reg r) rfl (Option.map_eq_some_iff.2 ⟨_, hb, rfl⟩) (.inr ⟨rfl, rfl⟩)
    · cases h
  · rintro ⟨a, ha, b, hb, rfl⟩; exact imul_ok hW ha hb (.inl rfl)
  · rintro ⟨a, ha, rfl⟩; exact lea_ok ha
  · rintro ⟨c, hc, rfl⟩; exact cmov_ok hc
  · rintro ⟨c, hc, b, hb, rfl⟩; cases bits_inj (w := .W8) hw; exact set_ok hW hc hb
  · rintro ⟨b, hb, rfl⟩; cases bits_inj (w := .W64) hw; exact push_ok hW hb
  · rintro rfl; cases bits_inj (w := .W64) hw; exact pop_ok hW
  · rintro ⟨c, hc, rfl⟩; cases bits_inj (w := .W64) hw; cases hs; exact jcc_ok hc (hl _ _ rfl _)
  · rintro ⟨b, hb, rfl⟩; cases bits_inj (w := .W64) hw; cases hs; exact jmp_ok hW hb
  · rintro ⟨b, hb, rfl⟩; cases bits_inj (w := .W64) hw; cases hs; exact call_ok hW hb
  · rintro rfl; cases bits_inj (w := .W64) hw; cases hs; exact ret_ok hW
  · rintro rfl; cases bits_inj (w := .W64) hw; cases hs; exact nop_ok

omit labels in
theorem Follows.exec {x : Cpu.M Unit} {pc : Cpu.Word} {q ok} (h : Follows e g W m pc x (ok ())) : Follows e g W m pc x (.require_exec_access q ok) := h

omit labels in
theorem back_ok (hW : Fits e g W) {i : Cpu.Instr} {n : Nat} {d : Dec} (h : back i n = some d) (m : MachineData) (pc : Int64) :
    Follows e g W m (pc + .ofNat n).toBitVec i.run (d.run m pc) := by
  unfold back at h
  split at h
  · next x hx =>
    cases h
    dsimp only [Dec.run, Op.interp]
    refine Follows.exec ?_
    have k := extra_ok (m := m) (labels := ⟨fun _ => pc + .ofNat n + 0⟩) (p := ⟨pc, pc + .ofNat n⟩) hW hx
    dsimp only [OpX] at k
    with_reducible exact k
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, o, ho, rfl⟩ := h
    dsimp only [Dec.run, Op.interp, Instr.interp]
    refine Follows.exec ?_
    have k := operation_ok (m := m) (labels := ⟨fun _ => pc + .ofNat n + Back.distance i⟩) (p := ⟨pc, pc + .ofNat n⟩) hW (width_eq hw) rfl
      (by rintro c d rfl l; rfl) ho
    dsimp only [Op1] at k
    with_reducible exact k

end Soulgem.X86
