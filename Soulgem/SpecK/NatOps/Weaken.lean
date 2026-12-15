import Lean4Lean.Theory.Typing.Lemmas
/-!
# Weakening under closedness

lean4lean states weakening (`IsDefEq.weakN`, `weakR`, `weak0`) under `Ordered env`, but its proof
reads only two facts from it: every constant type is closed and every defeq rule is closed. Those
are `Closed env` below, which is the first conjunct of `Good` (`Main.lean`), the invariant
`Admits.model` returns. The checker uses `weak0` to cite a closed equation, certified once in the
empty context, inside a binder (condition (ii)); `Ordered` is never available there.
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

/-- Closed constant types and closed defeq rules: what weakening needs from the environment. -/
abbrev Closed (env : VEnv) : Prop := env.OnTypes fun _ e A => e.ClosedN ∧ A.ClosedN

variable {env : VEnv} (hc : Closed env)
include hc

theorem IsDefEq.weakNC (W : Ctx.LiftN n k Γ Γ') (H : env.IsDefEq U Γ e1 e2 A) :
    env.IsDefEq U Γ' (e1.liftN n k) (e2.liftN n k) (A.liftN n k) := by
  induction H generalizing k Γ' with
  | bvar h => exact .bvar (h.weakN W)
  | symm _ ih => exact .symm (ih W)
  | trans _ _ ih1 ih2 => exact .trans (ih1 W) (ih2 W)
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 =>
    have ⟨_, hT, _⟩ := hc.1 h1
    rw [hT.instL.liftN_eq (Nat.zero_le _)]
    exact .constDF h1 h2 h3 h4 h5
  | appDF _ _ ih1 ih2 => exact liftN_inst_hi .. ▸ .appDF (ih1 W) (ih2 W)
  | lamDF _ _ ih1 ih2 => exact .lamDF (ih1 W) (ih2 W.succ)
  | forallEDF _ _ ih1 ih2 => exact .forallEDF (ih1 W) (ih2 W.succ)
  | defeqDF _ _ ih1 ih2 => exact .defeqDF (ih1 W) (ih2 W)
  | beta _ _ ih1 ih2 =>
    exact VExpr.liftN_inst_hi .. ▸ VExpr.liftN_instN_hi .. ▸ .beta (ih1 W.succ) (ih2 W)
  | eta _ ih =>
    have := VEnv.IsDefEq.eta (ih W)
    simp [liftN]; rwa [← lift_liftN']
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel (ih1 W) (ih2 W) (ih3 W)
  | extra h1 h2 h3 =>
    have ⟨⟨hA1, _⟩, hA2, hA3⟩ := hc.2 h1
    rw [hA1.instL.liftN_eq (Nat.zero_le _), hA2.instL.liftN_eq (Nat.zero_le _),
      hA3.instL.liftN_eq (Nat.zero_le _)]
    exact .extra h1 h2 h3

theorem IsDefEq.weakRC (hΓ : CtxClosed Γ) (H : env.IsDefEq U Γ e1 e2 A) (Γ') :
    env.IsDefEq U (Γ ++ Γ') e1 e2 A := by
  have ⟨h1, h2, h3⟩ := H.closedN' hc hΓ
  simpa [h1.liftN_eq, h2.liftN_eq, h3.liftN_eq] using IsDefEq.weakNC hc (.right hΓ Γ') H

/-- A derivation in the empty context holds in every context. -/
theorem IsDefEq.weak0C (H : env.IsDefEq U [] e1 e2 A) : env.IsDefEq U Γ e1 e2 A :=
  IsDefEq.weakRC hc (Γ := []) ⟨⟩ H _

theorem HasType.weak0C (H : env.HasType U [] e A) : env.HasType U Γ e A :=
  IsDefEq.weak0C hc H

/-- Substitution under closedness: lean4lean's `IsDefEq.instN`, whose proof reads from `Ordered`
only weakening and the two closedness facts. -/
theorem IsDefEq.instNC (h₀ : env.HasType U Γ₀ e₀ A₀) (W : Ctx.InstN Γ₀ e₀ A₀ k Γ₁ Γ)
    (H : env.IsDefEq U Γ₁ e1 e2 A) : env.IsDefEq U Γ (e1.inst e₀ k) (e2.inst e₀ k) (A.inst e₀ k) := by
  induction H generalizing Γ k with
  | @bvar _ i ty h =>
    dsimp [inst]
    induction W generalizing i ty with
    | zero =>
      cases h with simp [inst_lift]
      | zero => exact h₀
      | succ h => exact .bvar h
    | succ _ ih =>
      cases h with (simp; rw [Nat.add_comm, ← VExpr.liftN_instN_lo (hj := Nat.zero_le _)])
      | zero => exact .bvar .zero
      | succ h => exact IsDefEq.weakNC hc .one (ih h)
  | symm _ ih => exact .symm (ih W)
  | trans _ _ ih1 ih2 => exact .trans (ih1 W) (ih2 W)
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 =>
    have ⟨_, hT, _⟩ := hc.1 h1
    rw [hT.instL.instN_eq (Nat.zero_le _)]
    exact .constDF h1 h2 h3 h4 h5
  | appDF _ _ ih1 ih2 => exact VExpr.inst_inst_hi .. ▸ .appDF (ih1 W) (ih2 W)
  | lamDF _ _ ih1 ih2 => exact .lamDF (ih1 W) (ih2 W.succ)
  | forallEDF _ _ ih1 ih2 => exact .forallEDF (ih1 W) (ih2 W.succ)
  | defeqDF _ _ ih1 ih2 => exact .defeqDF (ih1 W) (ih2 W)
  | beta _ _ ih1 ih2 =>
    exact VExpr.inst_inst_hi .. ▸ VExpr.inst_inst_hi .. ▸ .beta (ih1 W.succ) (ih2 W)
  | eta _ ih =>
    have := VEnv.IsDefEq.eta (ih W)
    rw [lift, VExpr.liftN_instN_lo (hj := Nat.zero_le _), Nat.add_comm] at this
    simpa [inst]
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel (ih1 W) (ih2 W) (ih3 W)
  | extra h1 h2 h3 =>
    have ⟨⟨hA1, _⟩, hA2, hA3⟩ := hc.2 h1
    rw [hA1.instL.instN_eq (Nat.zero_le _), hA2.instL.instN_eq (Nat.zero_le _),
      hA3.instL.instN_eq (Nat.zero_le _)]
    exact .extra h1 h2 h3

theorem HasType.instNC (h₀ : env.HasType U Γ₀ e₀ A₀) (W : Ctx.InstN Γ₀ e₀ A₀ k Γ₁ Γ)
    (H : env.HasType U Γ₁ e A) : env.HasType U Γ (e.inst e₀ k) (A.inst e₀ k) :=
  IsDefEq.instNC hc h₀ W H

end Soulgem.SpecK.NatOps
