import Accepts.Exec
import Soulgem.Machine.CpuLinux

/-! Blocks of instructions, for one process. -/

namespace Soulgem.Accepts
open X86 (Elf)
open Cpu

variable {img : Bytes} {e : Elf}

theorem plus_nat {a i : Nat} (h : a + i < 2 ^ 64) : ((BitVec.ofNat 64 a).plus i).toNat = a + i := ofNat_plus h

theorem Mem.writes_known {m : Mem} {a : Nat} (h : m.writes a = true) : (m.byte a).isSome := by
  by_cases hA : ∃ wr lo len t, m.At a wr lo len t
  · obtain ⟨wr, lo, len, t, hA⟩ := hA
    rw [writes_at hA, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [byte_at hA, ite_eq_left h.2]; rfl
  · unfold writes at h; rw [find_no hA] at h; cases h

def Block.Good (P : Nat → Nat → Instr → Prop) : Nat → Block → Prop
  | _, .nil => True
  | a, .cons n i r => P a n i ∧ r.Good P n
def Code.Good (P : Nat → Nat → Instr → Prop) : Code → Prop
  | .none => True
  | .at a b => b.Good P a
  | .split _ l r => l.Good P ∧ r.Good P

theorem Code.find_ok {α : Type} {P : Nat → Nat → Instr → Prop} {a : Nat} {go : Block → Option α} {r : α} :
    ∀ {c : Code}, c.Good P → c.find a go Option.none = some r → ∃ b, b.Good P a ∧ go b = some r
  | .none, _, h => by cases h
  | .at p b, hc, h => by
    have h : yes (Nat.beq p a) (go b) Option.none = some r := h
    rw [yes_eq] at h
    split at h
    · next e => exact ⟨b, Nat.eq_of_beq_eq_true e ▸ hc, h⟩
    · cases h
  | .split s x y, ⟨hx, hy⟩, h => by
    have h : yes (Nat.ble s a) (y.find a go Option.none) (x.find a go Option.none) = some r := h
    rw [yes_eq] at h
    split at h
    · exact find_ok hy h
    · exact find_ok hx h

def Fact (img : Bytes) (e : Elf) (a n : Nat) (i : Instr) : Prop := ∃ len, fetch img e (.ofNat 64 a) = some (.op i len) ∧ a + len = n ∧ fits i = true

/-- `P` stays true while the process carries out instructions of the image in the world `W`. -/
def Steps (img : Bytes) (e : Elf) (W : World) (P : State → Prop) : Prop :=
  ∀ {s s' : State} {x : Instr} {n : Nat}, fetch img e s.pc = some (.op x n) → x.run W { s with pc := s.pc + .ofNat 64 n } = some ((), s') → P s → P s'

theorem Mem.head_eq {α : Type} {m : Mem} {k : Mem → α} : m.head k = k m := by cases m <;> rfl

theorem block_ok {P : State → Prop} {W : World} {s' : St} {go : St → Option St} (hS : Steps img e W P)
    (hF : W.flags = none4 ∧ W.word = 64)
    (hg : ∀ s, Fine W s.M → go s = some s' → P (s.view) → s.M.Like s'.M ∧ P (s'.view)) :
    ∀ {b : Block} {s : St}, b.Good (Fact img e) s.pc → Fine W s.M → b.run go s = some s' → P (s.view) →
      s.M.Like s'.M ∧ P (s'.view)
  | .nil, s, _, hf, h, hl => hg s hf h hl
  | .cons n x b, s, ⟨⟨len, h1, h0, h2⟩, hb⟩, hf, h, hl => by
    subst h0
    have h : (s.M.head fun M => exec x ⟨s.R, s.F, s.pc + len, M⟩ fun s₁ => yes (Nat.beq s₁.pc (s.pc + len)) (b.run go s₁) (go s₁)) = some s' := h
    rw [Mem.head_eq] at h
    obtain ⟨s₁, h4, h5, h6⟩ := exec_ok (s := ⟨s.R, s.F, s.pc + len, s.M⟩) hf hF h2 h
    have a3 := hS h1 (by
      have e1 : { s.view with pc := s.view.pc + .ofNat 64 len } = St.view ⟨s.R, s.F, s.pc + len, s.M⟩ := by
        unfold St.view; dsimp only; rw [BitVec.ofNat_add]; rfl
      rw [e1]; exact h6) hl
    replace h4 := (yes_eq _ _ _).symm.trans h4
    split at h4
    · next hp =>
      obtain ⟨b1, b2⟩ := block_ok hS hF hg (Nat.eq_of_beq_eq_true hp ▸ hb) (hf.like h5) h4 a3
      exact ⟨h5.trans b1, b2⟩
    · obtain ⟨b1, b2⟩ := hg s₁ (hf.like h5) h4 a3
      exact ⟨h5.trans b1, b2⟩

theorem run_ok {c : Code} {P : State → Prop} {W : World} {s' : St} (hS : Steps img e W P) (hc : c.Good (Fact img e))
    (hF : W.flags = none4 ∧ W.word = 64) :
    ∀ n s, Fine W s.M → run c n s = some s' → P (s.view) → s.M.Like s'.M ∧ P (s'.view)
  | 0, s, _, h, hl => by cases h; exact ⟨.refl _, hl⟩
  | n + 1, s, hf, h, hl => by
    have h : c.find s.pc (fun b => b.run (run c n) s) none = some s' := h
    obtain ⟨b, hb, h⟩ := Code.find_ok hc h
    exact block_ok hS hF (run_ok hS hc hF n) hb hf h hl

end Soulgem.Accepts
