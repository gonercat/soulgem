import Soulgem.Machine.CpuDecode

/-! Decoding reads no further than the instruction. -/

set_option autoImplicit false

namespace Soulgem.Cpu

def Local {α : Type} (x : Read α) : Prop := ∀ c a r t, x c = some (a, r) → x (c ++ t) = some (a, r ++ t)

namespace Local
variable {α β : Type}

theorem pure (a : α) : Local (Pure.pure a) := fun _ _ _ _ h => by cases h; rfl

theorem fail : Local (failure : Read α) := fun _ _ _ _ h => by cases h

theorem bind {x : Read α} {f : α → Read β} (hx : Local x) (hf : ∀ a, Local (f a)) : Local (x >>= f) := by
  intro c b r t h
  obtain ⟨⟨a, r'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp (show (x c).bind (fun y => f y.1 y.2) = some (b, r) from h)
  show (x (c ++ t)).bind (fun y => f y.1 y.2) = _
  rw [hx _ _ _ _ h1]; exact hf a _ _ _ _ h2

theorem byte : Local Cpu.byte := by
  intro c a r t h
  cases c with
  | nil => cases h
  | cons => cases h; rfl

theorem imm (n : Nat) : Local (Cpu.imm n) := by
  intro c a r t h
  unfold Cpu.imm at h ⊢
  split at h
  · next hn =>
    cases h
    rw [ite_eq_left (by rw [List.length_append]; omega), List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
  · cases h

theorem ite {p : Prop} [Decidable p] {x y : Read α} (hx : Local x) (hy : Local y) : Local (if p then x else y) := by
  split <;> assumption

end Local

macro "reads" : tactic => `(tactic|
  repeat' first
    | with_reducible exact Local.fail
    | with_reducible exact Local.pure _
    | with_reducible exact Local.byte
    | with_reducible exact Local.imm _
    | with_reducible assumption
    | with_reducible refine Local.map ?_
    | with_reducible refine Local.ite ?_ ?_
    | with_reducible refine Local.bind ?_ fun _ => ?_
    | dsimp only
    | split)

theorem modrm_local (p : Prefix) : Local p.modrm := by unfold Prefix.modrm; reads
theorem shift_local (n : Nat) : Local (shiftOf n) := by unfold shiftOf; reads
theorem condition_local (o : Nat) : Local (condition o) := by unfold condition; reads
theorem plain_local (b : Bool) (o : Nat) : Local (plain b o) := by have := condition_local o; unfold plain; reads

theorem one_local (p : Prefix) (o : Nat) : Local (p.oneByte o) := by
  have := modrm_local p; have := shift_local; have := plain_local p.b o
  unfold Prefix.oneByte
  reads
  all_goals solve_by_elim

theorem two_local (p : Prefix) (o : Nat) : Local (p.twoByte o) := by
  have := modrm_local p; have := condition_local o
  unfold Prefix.twoByte; reads

theorem vex_local (short : Bool) : Local (vex short) := by
  have := modrm_local
  unfold vex; reads
  all_goals solve_by_elim

theorem opcode_local (p : Prefix) (b : UInt8) : Local (opcode p b) := by
  have := two_local p; have := one_local p b.toNat
  unfold opcode; reads
  all_goals solve_by_elim

theorem rex_local (short : Bool) (kind : Kind) (b : UInt8) : Local (rex short kind b) := by
  have := opcode_local
  unfold rex; reads
  all_goals solve_by_elim

theorem instr_local (short : Bool) (b : UInt8) : Local (instr short b) := by
  have := rex_local short; have := vex_local short; have := two_local
  unfold instr; reads
  all_goals solve_by_elim

theorem decode_append {c t : Code} {f : Fetched} (h : decode c = some f) : decode (c ++ t) = some f := by
  let start : Read Instr := do
    let b ← byte
    if b = 0x67 then instr true (← byte) else instr false b
  have hl : Local start := by
    have := instr_local
    unfold start; reads
    all_goals solve_by_elim
  have other : ∀ c : Code, (∀ r, c ≠ 0x0F :: 0x05 :: r) →
      decode c = (start (c.take 15)).map fun (i, rest) => .op i ((c.take 15).length - rest.length) := by
    intro c hc
    unfold decode
    split
    · next r => exact absurd rfl (hc r)
    · rfl
  by_cases h1 : ∃ r, c = 0x0F :: 0x05 :: r
  · obtain ⟨r, rfl⟩ := h1; exact h
  have h1 := not_exists.mp h1
  rw [other c h1] at h
  obtain ⟨⟨i, rest⟩, hs, hd⟩ := Option.map_eq_some_iff.mp h
  rw [other, List.take_append, hl _ _ _ _ hs]
  · simpa only [Option.map_some, List.length_append, Nat.add_sub_add_right, Option.some.injEq] using hd
  · intro r hr
    match c, hs, h1, hr with
    | [], hs, _, _ => cases hs
    | [a], hs, _, hr => cases hr; cases hs
    | a :: b :: c, _, h1, hr => cases hr; exact h1 _ rfl

end Soulgem.Cpu
