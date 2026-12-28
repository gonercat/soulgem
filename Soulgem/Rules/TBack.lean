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
open OwnTheory (HTb DEb key Within Fits eval_of equiv_of)

section
variable {H : Name → Nat} {m : Nat} {E : Env} {n : Nat}

section
variable (hE : ClosedEnv (sg H m E))
include hE

theorem instT {Γ : Ctx} {A a e T : Term} (h : HTb H m E n (A :: Γ) e T) (ha : HTb H m E n Γ a A) : HTb H m E n Γ (e.inst a) (T.inst a) := by
  rw [inst_push, inst_push]
  refine subT hE h fun i C hC => ?_
  have e : (C.shift (i + 1) 0).subst (push a .var) = C.shift i 0 := by rw [shift0_subst, shift_eq_subst]; exact subst_congr fun j => by simp [push]
  rw [e]
  cases i with
  | zero => cases hC; rw [shift_zero]; exact ha
  | succ i => exact .var hC

theorem ctxT {Γ : Ctx} {A A' e T : Term} (h : HTb H m E n (A :: Γ) e T) (hA : DEb H m E n Γ A' A) : HTb H m E n (A' :: Γ) e T := by
  have := subT hE (Γ := A' :: Γ) (σ := .var) h fun i C hC => by
    rw [subst_var]
    cases i with
    | zero =>
      cases hC
      exact .conv (.var (i := 0) (A := A') rfl) (weakenD hE hA)
    | succ i => exact .var (Γ := A' :: Γ) (i := i + 1) hC
  rwa [subst_var, subst_var] at this

omit hE in
theorem shift_inst_var {C : Term} : (C.shift 1 1).inst (.var 0) = C := by
  rw [shift_eq_subst, inst_eq, subst_subst]
  exact (subst_congr fun i => by cases i <;> rfl).trans subst_var

omit hE in
/-- A family at equal arguments. -/
theorem famD {Γ : Ctx} {A C T a a' : Term} {l : Level} (hA : HTb H m E n Γ A (.sort l)) (hl : Within l (m + 1)) (hC : HTb H m E n (A :: Γ) C T) (h : HTb H m E n Γ a A) (h' : HTb H m E n Γ a' A)
    (hq : DEb H m E n Γ a a') : DEb H m E n Γ (C.inst a) (C.inst a') :=
  have l1 := HTb.lam hA hl hC
  (DEb.beta hC h).symm.trans ((DEb.app l1 l1 (.refl l1) h h' hq).trans (.beta hC h'))

/-- Typed equality within `m` is typing and conversion within `m`, also at heights that are larger by up to two. -/
theorem _root_.Inj.J.backTo {H₀ : Name → Nat} (hH : ∀ c, H c ≤ H₀ c + 2) (hK : Keys H₀ E) {Γ : Ctx} {e e' A : Term} (h : J (sg H₀ m E) n Γ e e' A) :
    HTb H m E n Γ e A ∧ HTb H m E n Γ e' A ∧ DEb H m E n Γ e e' := by
  have dn {c : Name} {ls : List Level} (h : Fits (H₀ c + 2) m ls) : Fits (H c) m ls := h.down (hH c)
  induction h with
  | var h _ _ => exact ⟨.var h, .var h, .refl (.var h)⟩
  | @sort Γ l l' h h' hq hd =>
    have hq' : LevelsEquiv [Level.succ l'] [.succ l] := eqv_succ hq.symm
    exact ⟨.sort h (hd.mono (Nat.le_succ _)), .conv (.sort h' ((hd.equiv hq).mono (Nat.le_succ _))) (.sort (l := .succ _) (l' := .succ _) h' h hq'), .sort h h' hq⟩
  | @const Γ c ls ls' l hc hl h h' hq hf _ i =>
    have f := dn hf
    have h2 : HTb H m E n Γ (.const c.name ls') _ := .const hc (hq.len.symm.trans hl) h' (f.equiv hq)
    exact ⟨.const hc hl h f, .conv h2 i.2.2.symm, .const (.const hc hl h f) h2 hq⟩
  | app hA hC' _ _ i1 i2 i3 i4 =>
    exact ⟨.app i3.1 i4.1, .conv (.app i3.2.1 i4.2.1) (famD i1.1 hA.bounds.2.2.2 i2.1 i4.2.1 i4.1 i4.2.2.symm), .app i3.1 i3.2.1 i3.2.2 i4.1 i4.2.1 i4.2.2⟩
  | lam hA _ _ _ i0 i1 i2 i3 =>
    have s := hA.bounds.2.2.2
    exact ⟨.lam i0.1 s i3.1, .conv (.lam i1.2.1 s (ctxT hE i3.2.1 i1.2.2.symm)) (.symm (.pi i0.1 s i1.2.2 i2.1 (.refl i2.1))), .lam i0.1 s i1.2.2 i3.2.2⟩
  | pi hA _ hC' i0 i1 i2 =>
    have s := hA.bounds.2.2.2; have s' := hC'.bounds.2.2.2
    exact ⟨.pi i0.1 s i2.1 s', .pi i1.2.1 s (ctxT hE i2.2.1 i1.2.2.symm) s', .pi i0.1 s i1.2.2 i2.1 i2.2.2⟩
  | @proj Γ p s s' us Ps l l' hp hl hf h1 _ _ i1 i2 i3 =>
    obtain ⟨d, hd, hpd⟩ := List.mem_flatMap.1 hp
    obtain ⟨_, rfl, hf⟩ := hf
    have hf : Fits (H (key d)) m _ := dn (hK.proj d hd p hpd ▸ hf)
    have b := famD i1.1 h1.bounds.2.2.2 i3.1 i2.2.1 i2.1 i2.2.2.symm
    rw [over_inst hE hp, over_inst hE hp] at b
    have p1 := HTb.proj hd hpd hf i2.1; have p2 := HTb.proj hd hpd hf i2.2.1
    exact ⟨p1, .conv p2 b, .proj p1 p2 i2.2.2⟩
  | @projP Γ p s s' us Ps hp _ h1 _ _ i0 i1 i2 i3 =>
    have hc := hE.prf _ hp.mem
    obtain ⟨d, hd, hpd⟩ := List.mem_flatMap.1 hp.mem
    obtain ⟨_, rfl, hf⟩ := hp.fits
    have hf : Fits (H (key d)) m _ := dn (hK.prf d hd p hpd ▸ hf)
    have b := famD i1.1 h1.bounds.2.2.2 i3.1 i2.2.1 i2.1 i2.2.2.symm
    rw [over_instP hc, over_instP hc] at b
    have p1 := HTb.proofProj hd hpd hp.zero hf i0.1 i2.1; have p2 := HTb.proofProj hd hpd hp.zero hf i0.1 i2.2.1
    exact ⟨p1, .conv p2 b, .proj p1 p2 i2.2.2⟩
  | symm _ _ _ i | symmS _ i => exact ⟨i.2.1, i.1, i.2.2.symm⟩
  | trans _ _ i1 i2 => exact ⟨i1.1, i2.2.1, i1.2.2.trans i2.2.2⟩
  | conv _ _ i1 i2 => exact ⟨.conv i1.1 i2.2.2, .conv i1.2.1 i2.2.2, i1.2.2⟩
  | @sortc Γ _ _ _ _ h h1 hq i1 => have s : DEb H m E n Γ _ _ := .sort h.levels.2.2 h1 hq; exact ⟨.conv i1.1 s, .conv i1.2.1 s, i1.2.2⟩
  | beta hA _ _ _ i1 _ i3 i4 => exact ⟨.app (.lam i1.1 hA.bounds.2.2.2 i3.1) i4.1, instT hE i3.1 i4.1, .beta i3.1 i4.1⟩
  | @eta Γ e A C l l' hA _ _ i1 _ i3 =>
    have h1 := HTb.app (B := C.shift 1 1) (weakenT hE i3.1 (B := A)) (.var (i := 0) (A := A) rfl)
    rw [shift_inst_var] at h1
    exact ⟨.lam i1.1 hA.bounds.2.2.2 h1, i3.1, .eta i3.1⟩
  | proofIrrel _ _ _ i1 i2 i3 => exact ⟨i2.1, i3.1, .proofIrrel i1.1 i2.1 i3.1⟩
  | zeta _ _ _ i0 i1 i2 => exact ⟨.letE i0.1 i1.1 i2.1, i2.1, .zeta i0.1 i1.1 i2.1⟩
  | lit _ i => exact ⟨.lit i.1, i.1, .lit i.1⟩
  | @eqn Γ q ls A hq hl hs hf _ _ i1 i2 =>
    obtain ⟨d, hd, hqd⟩ := List.mem_flatMap.1 hq
    obtain ⟨_, rfl, hf⟩ := hf
    exact ⟨i1.1, i2.1, .eqn hd hqd hl hs (dn (hK.eqn d hd q hqd ▸ hf))⟩

theorem _root_.Inj.J.back (hK : Keys H E) {Γ : Ctx} {e e' A : Term} (h : J (sg H m E) n Γ e e' A) : HTb H m E n Γ e A ∧ HTb H m E n Γ e' A ∧ DEb H m E n Γ e e' :=
  h.backTo hE (fun _ => Nat.le_add_right _ _) hK
end
end
end TE
