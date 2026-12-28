module

public import Soulgem.Rules.TBrid

/-! From typed equality to the rules, within the same budget. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory

variable {E : Env} {n : Nat}

theorem shift_inst_var {C : Term} : (C.shift 1 1).inst (.var 0) = C := by
  rw [shift_eq_subst, inst_eq, subst_subst]
  exact (subst_congr fun i => by cases i <;> rfl).trans subst_var

/-- A family at equal arguments. -/
theorem famD {Γ : Ctx} {A C T a a' : Term} {l : Level} (hA : HasType E n Γ A (.sort l)) (hC : HasType E n (A :: Γ) C T) (h : HasType E n Γ a A) (h' : HasType E n Γ a' A)
    (hq : DefEq E n Γ a a') : DefEq E n Γ (C.inst a) (C.inst a') :=
  have l1 := HasType.lam hA hC
  (DefEq.beta hC h).symm.trans ((DefEq.app l1 l1 (.refl l1) h h' hq).trans (.beta hC h'))

/-- Typed equality is typing and conversion in the rules. -/
theorem _root_.Inj.J.back {H : Name → Nat} {m : Nat} (hE : Inj.ClosedEnv (sg H m E)) {Γ : Ctx} {e e' A : Term} (h : J (sg H m E) n Γ e e' A) :
    HasType E n Γ e A ∧ HasType E n Γ e' A ∧ DefEq E n Γ e e' := by
  have hc : Inj.ClosedEnv (sg (fun _ => 0) 0 E) := ⟨hE.1, hE.2, hE.3, hE.4⟩
  induction h with
  | var h _ _ => exact ⟨.var h, .var h, .refl (.var h)⟩
  | @sort Γ l l' h h' hq hd =>
    have hq' : LevelsEquiv [Level.succ l'] [.succ l] := eqv_succ hq.symm
    exact ⟨.sort h, .conv (.sort h') (.sort (l := .succ _) (l' := .succ _) h' h hq'), .sort h h' hq⟩
  | @const Γ c ls ls' l hc hl h h' hq hf _ i =>
    have h2 : HasType E n Γ (.const c.name ls') _ := .const hc (hq.len.symm.trans hl) h'
    exact ⟨.const hc hl h, .conv h2 i.2.2.symm, .const (.const hc hl h) h2 hq⟩
  | app hA hC' _ _ i1 i2 i3 i4 =>
    exact ⟨.app i3.1 i4.1, .conv (.app i3.2.1 i4.2.1) (famD i1.1 i2.1 i4.2.1 i4.1 i4.2.2.symm), .app i3.1 i3.2.1 i3.2.2 i4.1 i4.2.1 i4.2.2⟩
  | lam hA _ _ _ i0 i1 i2 i3 =>
    exact ⟨.lam i0.1 i3.1, .conv (.lam i1.2.1 (retype_ctx hc i1.2.2.symm i3.2.1)) (.symm (.pi i0.1 i1.2.2 i2.1 (.refl i2.1))), .lam i0.1 i1.2.2 i3.2.2⟩
  | pi hA _ hC' i0 i1 i2 =>
    exact ⟨.pi i0.1 i2.1, .pi i1.2.1 (retype_ctx hc i1.2.2.symm i2.2.1), .pi i0.1 i1.2.2 i2.1 i2.2.2⟩
  | @proj Γ p s s' us Ps l l' hp hl hf h1 _ _ i1 i2 i3 =>
    have b := famD i1.1 i3.1 i2.2.1 i2.1 i2.2.2.symm
    rw [over_inst hE hp, over_inst hE hp] at b
    have p1 := HasType.proj hp i2.1; have p2 := HasType.proj hp i2.2.1
    exact ⟨p1, .conv p2 b, .proj p1 p2 i2.2.2⟩
  | @projP Γ p s s' us Ps hp _ h1 _ _ i0 i1 i2 i3 =>
    have b := famD i1.1 i3.1 i2.2.1 i2.1 i2.2.2.symm
    rw [over_instP (hE.prf _ hp.mem), over_instP (hE.prf _ hp.mem)] at b
    have p1 := HasType.proofProj hp.mem hp.zero i0.1 i2.1; have p2 := HasType.proofProj hp.mem hp.zero i0.1 i2.2.1
    exact ⟨p1, .conv p2 b, .proj p1 p2 i2.2.2⟩
  | symm _ _ _ i | symmS _ i => exact ⟨i.2.1, i.1, i.2.2.symm⟩
  | trans _ _ i1 i2 => exact ⟨i1.1, i2.2.1, i1.2.2.trans i2.2.2⟩
  | conv _ _ i1 i2 => exact ⟨.conv i1.1 i2.2.2, .conv i1.2.1 i2.2.2, i1.2.2⟩
  | @sortc Γ _ _ _ _ h h1 hq i1 => have s : DefEq E n Γ _ _ := .sort h.levels.2.2 h1 hq; exact ⟨.conv i1.1 s, .conv i1.2.1 s, i1.2.2⟩
  | beta hA _ _ _ i1 _ i3 i4 => exact ⟨.app (.lam i1.1 i3.1) i4.1, hasType_inst hc i3.1 i4.1, .beta i3.1 i4.1⟩
  | @eta Γ e A C l l' hA _ _ i1 _ i3 =>
    have h1 := HasType.app (B := C.shift 1 1) (hasType_shift hc (B := A) i3.1) (.var (i := 0) (A := A) rfl)
    grind [shift_inst_var, HasType.lam, DefEq.eta]
  | proofIrrel _ _ _ i1 i2 i3 => exact ⟨i2.1, i3.1, .proofIrrel i1.1 i2.1 i3.1⟩
  | zeta _ _ _ i0 i1 i2 => exact ⟨.letE i0.1 i1.1 i2.1, i2.1, .zeta i0.1 i1.1 i2.1⟩
  | lit _ i => exact ⟨.lit i.1, i.1, .lit i.1⟩
  | @eqn Γ q ls A hq hl hs hf _ _ i1 i2 =>
    exact ⟨i1.1, i2.1, .eqn hq hl hs⟩
end TE
