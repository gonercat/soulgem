import Soulgem.SpecK.NatOps.OpMul
import Soulgem.SpecK.NatOps.NumShift
import Soulgem.SpecK.NatOps.ShlCertData
import Soulgem.SpecK.NatOps.ShlPinData
import Soulgem.SpecK.NatOps.OpClosed
/-!
# `Nat.shiftLeft`'s native step from its own closure's pins

closure(`Nat.shiftLeft`) holds `Nat.mul`'s (so `add`'s). `shiftLeft`'s first two equations (`shiftEqns`) are not in
the `Nat` table: the recorded search for them is `shlCertTable` (a recorded run on the fuel
environment), so the check here is `OpCommon`'s with that table cut to the shl pins' rules: a certificate citing a
rule outside the closure fails its link (ShlLinks*.lean). No holes, no seeds: only the table's own certificates.
`shl_step` holds in every environment holding the pins and a `Nat` block.
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

noncomputable section
set_option maxRecDepth 100000

def shlEqns : Eqns := shiftEqns.take 2

theorem shlEqns_length : shlEqns.length = 2 := by decide

def shlConv (D : Defs) : Conv := shlCertTable.convX (fun n => D.lookup n) 100000

theorem shlConv_sound (C : Consts) (D : Defs) : (shlConv D).Sound (pinEnv C D) :=
  shlCertTable.convX_sound _ fun c df h => ⟨(c, df), lookup_mem h, rfl⟩

def shlLinkCount (D : Defs) (E : Eqns) (i : Nat) : Nat :=
  match E[i]? with
  | some (l, r, _) => (chainLeaves (shlConv D) Γ2 l r).length
  | none => 0

def shlLinkAt (C : Consts) (D : Defs) (E : Eqns) (i k : Nat) : Bool :=
  match E[i]? with
  | some (l, r, T) => linkOk (pinEnv C D) (shlConv D) Γ2 l r T k
  | none => false

def shlEqnOk (C : Consts) (D : Defs) (E : Eqns) (i : Nat) : Bool :=
  atOk E (fun (l, r, T) => chainOk (pinEnv C D) (shlConv D) Γ2 l r T) i

theorem shlEqnOk_of_links {C D E i N} (hi : i < E.length) (hN : shlLinkCount D E i = N)
    (h : ∀ k, k < N → shlLinkAt C D E i k = true) : shlEqnOk C D E i = true := by
  have hs : E[i]? = some (E[i]'hi) := List.getElem?_eq_getElem hi
  simp only [shlEqnOk, atOk, hs]
  simp only [shlLinkCount, hs] at hN
  simp only [shlLinkAt, hs] at h
  exact chainOk_of_links hN h

theorem shlEqn_isDefEq {C D E i l r T} (hE : E[i]? = some (l, r, T)) (h : shlEqnOk C D E i = true) :
    (pinEnv C D).IsDefEq 0 Γ2 l r T := by
  simp only [shlEqnOk, atOk, hE] at h
  have hcv : ({ shlConv D with fams := [] } : Conv).Sound (pinEnv C D) :=
    ⟨(shlConv_sound C D).1, (fun _ h => nomatch h), (shlConv_sound C D).2.2⟩
  exact chainOk_sound hcv h

theorem shlPins_ok : shlConsts.all (fun p => (shlConsts.lookup p.1).any (constEqB p.2)) = true := by
  decide +kernel

/-- The pins are closed (a decided check, as `fuelClosedB`): weakening and substitution apply. The pins are not
among `natCore`'s, which holds the structural operations only. -/
def shlClosedB : Bool :=
  shlConsts.all (fun p => exprClosedB p.2.type 0) &&
    shlDefs.all fun p => exprClosedB p.2.lhs 0 && exprClosedB p.2.rhs 0 && exprClosedB p.2.type 0

theorem shlClosedB_true : shlClosedB = true := by decide +kernel

theorem shlEnv_closed : Closed (pinEnv shlConsts shlDefs) := by
  have h := shlClosedB_true
  simp only [shlClosedB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun {n ci} hn => ?_, ?_⟩
  · exact ⟨.zero, exprClosedB_sound (h.1 _ (lookup_mem hn)), trivial⟩
  · rintro df ⟨p, hp, rfl⟩
    have := h.2 p hp
    exact ⟨⟨exprClosedB_sound this.1.1, exprClosedB_sound this.2⟩,
      ⟨exprClosedB_sound this.1.2, exprClosedB_sound this.2⟩⟩

theorem shlPins_mul_consts : mulConsts.all (fun p => (shlConsts.lookup p.1).any (constEqB p.2)) = true := by
  decide +kernel

theorem shlPins_mul_defs : mulDefs.all (fun p => shlDefs.any (fun q => defEqB q.2 p.2)) = true := by
  decide +kernel

/-- Closure(`Nat.shiftLeft`)'s pins hold closure(`Nat.mul`)'s. -/
theorem PinCore.of_shl {env : VEnv} (h : PinCore shlConsts shlDefs env) : PinCore mulConsts mulDefs env :=
  h.mono shlPins_mul_consts shlPins_mul_defs

/-- What a native `Nat.shiftLeft` step needs beyond `mul`'s facts. -/
structure ShlFacts (env : VEnv) : Prop where
  shl : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.shiftLeft []) natFn2
  shlU : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 ``Nat.shiftLeft (unary a) (unary b)) (unary (a <<< b)) natTy

theorem ShlFacts.mono {env env' : VEnv} (F : ShlFacts env) (le : env ≤ env') : ShlFacts env' :=
  ⟨F.shl.mono le, fun a b => (F.shlU a b).mono le⟩

/-- The facts at the pins' environment, from the two certified equations and `mul`'s facts there. -/
theorem shlFacts_pinEnv (F : NatFacts (pinEnv shlConsts shlDefs))
    (h : ∀ i, i < 2 → shlEqnOk shlConsts shlDefs shlEqns i = true) : ShlFacts (pinEnv shlConsts shlDefs) := by
  have hc := shlEnv_closed
  have hl : constIs (pinEnv shlConsts shlDefs) ``Nat.shiftLeft natFn2 = true := by decide +kernel
  have hl' : ∀ {U Γ}, (pinEnv shlConsts shlDefs).HasType U Γ (.const ``Nat.shiftLeft []) natFn2 :=
    constIs_sound hl rfl
  have tU : ∀ {U Γ} n, (pinEnv shlConsts shlDefs).HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  have e1 := shlEqn_isDefEq (i := 0) rfl (h 0 (by decide))
  have e2 := shlEqn_isDefEq (i := 1) rfl (h 1 (by decide))
  refine ⟨hl', fun {U Γ} a b => ?_⟩
  induction b generalizing a with
  | zero => simpa [app2, natMul, natSucc, natZero, natTy, unary, VExpr.inst, VExpr.instL, instVar, unary_liftN,
      unary_inst1, Γ2] using citeO hc tU e1 a 0
  | succ b ih =>
    have E : (pinEnv shlConsts shlDefs).IsDefEq U Γ (app2 ``Nat.shiftLeft (unary a) (unary (b + 1)))
        (app2 ``Nat.shiftLeft (natMul (unary 2) (unary a)) (unary b)) natTy := by
      simpa [app2, natMul, natSucc, natZero, natTy, unary, VExpr.inst, VExpr.instL, instVar, unary_liftN,
        unary_inst1, Γ2] using citeO hc tU e2 a b
    have C : (pinEnv shlConsts shlDefs).IsDefEq U Γ (app2 ``Nat.shiftLeft (natMul (unary 2) (unary a)) (unary b))
        (app2 ``Nat.shiftLeft (unary (2 * a)) (unary b)) natTy := NatFacts.app2 hl' (F.mulU 2 a) (tU b)
    simpa [Nat.shiftLeft_succ_inside] using E.trans (C.trans (ih (2 * a)))

/-- The native step at `Nat.shiftLeft` holds, from closure(`Nat.shiftLeft`)'s pins and the `Nat`
  block (`NatIn`) only. -/
theorem shl_step_of {env : VEnv} {U : Nat} {Γ : List VExpr}
    (hA : ∀ i, i < 2 → eqnOk addConsts addDefs addEqns i = true)
    (hM : ∀ i, i < 2 → eqnOk mulConsts mulDefs mulEqns i = true)
    (hS : ∀ i, i < 2 → shlEqnOk shlConsts shlDefs shlEqns i = true) (hB : PinCore shlConsts shlDefs env)
    (hN : Soulgem.SpecK.NatIn env) (a b : Nat) :
    env.IsDefEq U Γ (NatStep.shl a b).lhsB (NatStep.shl a b).rhsB (NatStep.shl a b).ty :=
  have F : NatFacts (pinEnv shlConsts shlDefs) :=
    mul_natFacts hA hM (pinCore_pinEnv shlPins_ok).of_shl
  have H := (shlFacts_pinEnv F hS).mono (pinEnv_le hB)
  (NatFacts.app2 H.shl (natB_unary hN a) (natB_unary hN b)).trans
    ((H.shlU a b).trans (natB_unary hN _).symm)

end
end Soulgem.SpecK.NatOps.Op
